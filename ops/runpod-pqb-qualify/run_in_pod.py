"""Run the existing PQB native qualification inside one RunPod pod. One-shot; never resumes.

    python3 -I FETCHED/tools/run_in_pod.py --fetch-receipt FETCHED/fetch-receipt.json \
        --plan-sha256 HEX --source-commit HEX40 --inputs FETCHED/inputs \
        --baseline FILE --baseline-sha256 HEX --deadline EPOCH \
        --image-ref REGISTRY/NAME@sha256:HEX [--cuda-arch 86|89] [--collect-margin SECONDS] OUTDIR

FETCHED is the tree fetch_inputs.py wrote from the committed fetch plan. Before anything else the
runner binds itself to it: the receipt and plan.json must be for --source-commit and hash to
--plan-sha256, this very file must be FETCHED/tools/run_in_pod.py with the planned SHA-256, --inputs
must be FETCHED/inputs, and every file under FETCHED must equal the plan (none missing, extra or
changed). An edited or relocated controller therefore cannot attribute its result to the commit.

A pod is itself a container, so the Docker-based ops/aws-gpu-execution/host-pqb-*.sh wrappers
cannot run there. This runner executes the same committed programs directly, in order, and stops
at the first failure:

  1. environment  bind the controller and inputs to the fetched plan (above); record nvidia-smi, the installed image binding/receipt, every worker file hash,
                  and the baseline hash; refuse a short deadline
  2. gate         run_measure.py --correctness-only on the 14 committed cases
  3. units        qualify_all.py: three production units, each re-running the gate first
  4. comparison   compare_ranked.py: three interleaved pairs per stage against the baseline
  5. reverify     the fetched tree, worker files and baseline again (also after a failure)

Then it writes result.json, exit-code.txt and SHA256SUMS over the whole output directory. It exits
0 only if every step passed. OUTDIR must not exist: it is the one-shot marker. Every exit after the
marker leaves the receipts. Nothing here launches, stops or pays for a pod.
"""
import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

FORMAT = 'qsb-pqb-runpod-qualification-v1'
STEPS = ('environment', 'gate', 'units', 'comparison', 'reverify')
WORKER = Path('/opt/qsb-pqb')               # qualify_image.py and compare_ranked.py import from here
GATE_CASES = 14                              # research/pqb-ranked/measure/expected.json, incl. round0-gap21
ARCHITECTURE_GUARD_SECONDS = 60
# Imports the installed worker's pqb_handler (argv[1] is the worker directory) and calls its guard on
# the installed binding.json, exactly as the worker does before any work.
ARCHITECTURE_GUARD = (
    'import json, sys\n'
    'sys.path.insert(0, sys.argv[1])\n'
    'import pqb_handler\n'
    'with open(sys.argv[1] + "/binding.json") as f:\n'
    '    print(pqb_handler.require_architecture(json.load(f)))\n')
NATIVE_DEVICES = {'86': 'A10G', '89': 'RTX 4090'}   # mirrors run_full_unit.NATIVE_DEVICES

# Margins from the AWS host wrappers. All are measured against the fixed deadline minus the
# collection margin; none is ever extended.
GATE_OUTER_SECONDS = 180                     # host-pqb-measure.sh, correctness profile
GATE_RUNNER_DEADLINE = 120
UNITS_OUTER_SECONDS = 3100                   # host-pqb-final-image.sh, stage "all"
UNITS_MIN_REMAINING = 3200
COMPARE_SAFETY_SECONDS = 90                  # host-pqb-ranked-comparison.sh
COMPARE_MIN_REMAINING = 270                  # its 180 s minimum plus the 90 s safety
NVIDIA_SMI_SECONDS = 60
# The environment step's own worst case after its start check: two nvidia-smi queries, the worker
# architecture guard, and 30 s for hashing the worker and inputs. Reserved up front so a run that
# passes the start check is never refused at the gate for time the environment step used.
ENVIRONMENT_MAX_SECONDS = 2 * NVIDIA_SMI_SECONDS + ARCHITECTURE_GUARD_SECONDS + 30
START_MIN_REMAINING = ENVIRONMENT_MAX_SECONDS + GATE_OUTER_SECONDS + UNITS_MIN_REMAINING + COMPARE_MIN_REMAINING
DEFAULT_COLLECT_MARGIN = 600                 # chunked export and pod deletion after the runner exits
KILL_GRACE_SECONDS = 10

COMPARISON_PAIRS = 3
COMPARISON_STAGES = ('pin', 'round0', 'round1')
CREDENTIAL_NAME = re.compile(r'KEY|TOKEN|SECRET|PASSWORD|PASSWD|CREDENTIAL|AUTH', re.I)
RECORDED_ENV = ('RUNPOD_POD_ID', 'RUNPOD_DC_ID', 'RUNPOD_GPU_COUNT', 'RUNPOD_CPU_COUNT',
                'CUDA_VERSION', 'NVIDIA_VISIBLE_DEVICES')
# Ambient runtime settings that change GPU or process behaviour reach every child, so their values
# are recorded (credential-like names excluded); those that skew timing or inject code are refused.
RUNTIME_ENV_PREFIXES = ('CUDA_', 'NVIDIA_', '__NV', '__GL', 'LD_', 'OMP_', 'MALLOC_')
REFUSED_RUNTIME_ENV = ('CUDA_LAUNCH_BLOCKING', 'CUDA_INJECTION64_PATH', 'CUDA_DEVICE_WAITS_ON_EXCEPTION',
                       'CUDA_ENABLE_COREDUMP_ON_EXCEPTION', 'LD_PRELOAD', 'LD_AUDIT', 'LD_LIBRARY_PATH_FORCE')
HEX64 = re.compile(r'[0-9a-f]{64}')
REPOSITORY = 'starknet-innovation/qsb-solver'          # fetch_inputs.REPOSITORY
PLAN_FORMAT = 'qsb-pqb-runpod-fetch-plan-v1'           # stage_inputs.PLAN_FORMAT
RECEIPT_FORMAT = 'qsb-pqb-runpod-fetch-receipt-v1'     # fetch_inputs.RECEIPT_FORMAT
FETCH_RESERVED = ('plan.json', 'fetch-receipt.json')   # written by fetch_inputs.py, not listed in the plan
CONTROLLER = 'tools/run_in_pod.py'

DEVIATIONS = [
    dict(aws='--network none during compute', runpod='The pod has network access throughout',
         mitigation='Network used only to fetch the committed public inputs and tools by commit and SHA-256 '
                    '(fetch_inputs.py); credential-like environment names are '
                    'recorded and removed from child processes'),
    dict(aws='Read-only root, dropped capabilities, no-new-privileges', runpod='Writable container root',
         mitigation='Fetched inputs and tools (against the committed plan), every worker file and the baseline '
                    'are hash-verified before and after'),
    dict(aws='Committed controller run from a clean checkout of the reviewed commit',
         runpod='No Git in the image; controller and inputs fetched over HTTPS from the public repository',
         mitigation='The runner refuses unless its own file is the fetched tools/run_in_pod.py with the SHA-256 '
                    'the committed plan lists for --source-commit; the fetch receipt is recorded'),
    dict(aws='Image loaded from an attested OCI archive copied to the host',
         runpod='Image pulled by the pod from a registry by digest',
         mitigation='Pod created by digest; the controller records the image RunPod reports and fails attach '
                    'unless it equals the reserved digest. In the pod: --image-ref must equal the gate '
                    'oci-identity.json digest, and binding.json hashes are verified against the installed '
                    'files. The pulled bytes themselves are not observable from inside the pod'),
    dict(aws='Results collected through the committed AWS controller',
         runpod='Results exported as hashed chunks over exec-pod', mitigation='export_chunks.py/reassemble.py '
                'verify every chunk, the archive and SHA256SUMS'),
    dict(aws='Dedicated EC2 instance', runpod='Shared provider host',
         mitigation='GPU UUID, driver, VBIOS, clocks and power limit recorded from nvidia-smi'),
    dict(aws='Separate docker run per program with an outer timeout',
         runpod='Separate python3 process per program in its own session with an outer timeout',
         mitigation='Process group terminated on timeout; PYTHONDONTWRITEBYTECODE=1; QG_/QSB_MEASURE_ '
                    'overrides removed'),
]


class StepFailed(Exception):
    pass


class Interrupted(BaseException):
    pass


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def write_json(path, value):
    """Replace a receipt whole and durably."""
    path = Path(path)
    temporary = path.with_name(path.name + '.partial')
    with open(temporary, 'w') as stream:
        stream.write(json.dumps(value, indent=1, sort_keys=True) + '\n')
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def write_text(path, text):
    with open(path, 'x') as stream:
        stream.write(text)
        stream.flush()
        os.fsync(stream.fileno())


def tree_hashes(root):
    """Every regular file under root; symlinks and other types are refused."""
    root = Path(root)
    out = {}
    for path in sorted(root.rglob('*')):
        rel = path.relative_to(root).as_posix()
        if path.is_symlink():
            raise StepFailed('symlink under %s: %s' % (root, rel))
        if path.is_file():
            out[rel] = sha256(path)
        elif not path.is_dir():
            raise StepFailed('unexpected file type under %s: %s' % (root, rel))
    return out


def inside(path, root):
    path, root = Path(path).resolve(), Path(root).resolve()
    return path == root or root in path.parents


def comparison_compatibility(source, baseline_sha, cuda_arch):
    """Problems that would make compare_ranked.py fail late, after the paid units. Fail them early.

    The runner passes the baseline SHA-256 and the architecture explicitly, so the script must
    accept them (its ARGUMENTS tuple names both)."""
    if not re.search(r"^ARGUMENTS\s*=.*'baseline_sha256'.*'cuda_arch'", source, re.M):
        return ['compare_ranked.py does not accept an explicit baseline SHA-256 and CUDA architecture']
    return []


class Runner:
    def __init__(self, *, inputs, fetch_receipt, plan_sha256, baseline, baseline_sha256, deadline, image_ref,
                 source_commit, out, cuda_arch='86', collect_margin=DEFAULT_COLLECT_MARGIN, controller=None,
                 worker=WORKER, nvidia_smi='nvidia-smi', python=sys.executable, now=time.time,
                 test_gate_env=None, allow_emulated_gate=False):
        self.inputs = Path(inputs).resolve()
        self.fetch_receipt = Path(fetch_receipt).absolute()
        self.fetched = self.fetch_receipt.parent.resolve()
        self.plan_sha256, self.baseline_sha256 = plan_sha256, baseline_sha256
        # The file this process is running. Tests inject a path; the CLI never does.
        self.controller = Path(controller if controller is not None else __file__).absolute()
        self.baseline = Path(baseline).resolve()
        self.deadline, self.image_ref, self.source_commit = int(deadline), image_ref, source_commit
        self.out = Path(out).absolute()
        self.cuda_arch, self.collect_margin = cuda_arch, int(collect_margin)
        self.worker, self.nvidia_smi, self.python, self.now = Path(worker), nvidia_smi, python, now
        # Test-only: the CLI never sets these, and the result records them whenever they are set.
        self.test_gate_env = dict(test_gate_env or {})
        self.allow_emulated_gate = allow_emulated_gate
        self.gate = self.inputs / 'gate'
        self.child = None
        self.recorded = {}
        self.planned = None
        self.source_record = {}

    # ----- helpers -----
    def remaining(self):
        return self.deadline - self.collect_margin - self.now()

    def require_time(self, seconds, what):
        left = self.remaining()
        if left < seconds:
            raise StepFailed('Insufficient time before the fixed deadline for %s: %d s left after the %d s '
                             'collection margin, %d s required' % (what, left, self.collect_margin, seconds))

    def child_env(self, extra=None):
        env = {k: v for k, v in os.environ.items()
               if not k.startswith(('QG_', 'QSB_MEASURE_', 'PYTHON')) and not CREDENTIAL_NAME.search(k)}
        env['PYTHONDONTWRITEBYTECODE'] = '1'
        env.update(extra or {})
        return env

    def execute(self, name, argv, *, timeout, env=None, cwd=None):
        """One program in its own session; stdout/stderr retained; process group killed on timeout."""
        logs = self.out / 'logs'
        logs.mkdir(exist_ok=True)
        record = dict(argv=[str(a) for a in argv], timeoutSeconds=timeout, startedAt=self.now())
        with open(logs / (name + '.stdout.log'), 'xb') as out, open(logs / (name + '.stderr.log'), 'xb') as err:
            self.child = subprocess.Popen([str(a) for a in argv], stdout=out, stderr=err, stdin=subprocess.DEVNULL,
                                          env=env, cwd=cwd, start_new_session=True)
            try:
                record['exitCode'] = self.child.wait(timeout=max(1, timeout))
            except subprocess.TimeoutExpired:
                record['exitCode'] = None
                record['timedOut'] = True
            finally:
                self.stop_child()
        record['endedAt'] = self.now()
        write_json(logs / (name + '.invocation.json'), record)
        return record

    def stop_child(self):
        child, self.child = self.child, None
        if child is None or child.poll() is not None:
            return
        for sig, wait in ((signal.SIGTERM, KILL_GRACE_SECONDS), (signal.SIGKILL, 5)):
            try:
                os.killpg(child.pid, sig)
            except ProcessLookupError:
                return
            try:
                child.wait(timeout=wait)
                return
            except subprocess.TimeoutExpired:
                continue

    def architecture_guard(self):
        """Run the installed worker's own architecture guard (pqb_handler.require_architecture) in a
        child process, as the worker would before any work. It must print exactly --cuda-arch."""
        smi = Path(self.nvidia_smi)
        extra = {}
        if smi.is_absolute():               # tests: put the stand-in first, where the worker looks
            extra['PATH'] = str(smi.parent) + os.pathsep + os.environ.get('PATH', os.defpath)
        record = self.execute('architecture-guard', [self.python, '-I', '-B', '-c', ARCHITECTURE_GUARD, self.worker],
                              timeout=ARCHITECTURE_GUARD_SECONDS, env=self.child_env(extra))
        logs = self.out / 'logs'
        stdout = (logs / 'architecture-guard.stdout.log').read_text(errors='replace').strip()
        stderr = (logs / 'architecture-guard.stderr.log').read_text(errors='replace').strip()
        if record['exitCode'] != 0 or stdout != self.cuda_arch:
            raise StepFailed('the worker architecture guard refused (exit %s): %s'
                             % (record['exitCode'], (stderr.splitlines() or [stdout])[-1][:300]))
        return stdout

    def query(self, args):
        try:
            done = subprocess.run([self.nvidia_smi] + args, capture_output=True, text=True,
                                  timeout=NVIDIA_SMI_SECONDS)
        except (OSError, subprocess.SubprocessError) as error:
            raise StepFailed('nvidia-smi %s failed: %s' % (' '.join(args), type(error).__name__))
        return done

    def bind_source(self, env):
        """Refuse unless this controller, its inputs and --source-commit are the fetched, committed plan.

        Runs first in the environment step, before nvidia-smi or any child process. The trust root is
        the operator's --plan-sha256 and --source-commit, not the pod-written receipt: the receipt
        must agree with the hashed plan.json, and the files are then checked against the plan."""
        if not self.fetch_receipt.is_file():
            raise StepFailed('fetch receipt %s is missing: fetch the inputs with fetch_inputs.py' % self.fetch_receipt)
        receipt_raw = self.fetch_receipt.read_bytes()
        plan_path = self.fetched / 'plan.json'
        plan_raw = plan_path.read_bytes() if plan_path.is_file() else b''
        shutil.copyfile(self.fetch_receipt, env / 'fetch-receipt.json')
        if plan_raw:
            shutil.copyfile(plan_path, env / 'fetch-plan.json')
        receipt, plan = json.loads(receipt_raw), json.loads(plan_raw or b'{}')
        self.source_record = dict(fetched=str(self.fetched), fetchReceipt=receipt,
                                  fetchReceiptSha256=hashlib.sha256(receipt_raw).hexdigest(),
                                  planSha256=hashlib.sha256(plan_raw).hexdigest(), controller=str(self.controller))
        if receipt.get('format') != RECEIPT_FORMAT or receipt.get('repository') != REPOSITORY:
            raise StepFailed('not a %s fetch receipt for %s' % (RECEIPT_FORMAT, REPOSITORY))
        if receipt.get('sourceCommit') != self.source_commit:
            raise StepFailed('fetch receipt is for commit %r, not --source-commit %s'
                             % (receipt.get('sourceCommit'), self.source_commit))
        if self.source_record['planSha256'] != self.plan_sha256 or receipt.get('planSha256') != self.plan_sha256:
            raise StepFailed('fetched plan.json or its receipt differs from --plan-sha256')
        if (plan.get('format') != PLAN_FORMAT or plan.get('repository') != REPOSITORY
                or plan.get('sourceCommit') != self.source_commit):
            raise StepFailed('fetched plan is not a %s plan for %s at %s' % (PLAN_FORMAT, REPOSITORY, self.source_commit))
        planned = {f['path']: f['sha256'] for f in plan.get('files') or []}
        if {f.get('path'): f.get('sha256') for f in receipt.get('files') or []} != planned:
            raise StepFailed('fetch receipt files differ from the plan')
        if CONTROLLER not in planned:
            raise StepFailed('the plan does not list ' + CONTROLLER)
        if self.controller.resolve() != (self.fetched / CONTROLLER).resolve() or self.controller.is_symlink():
            raise StepFailed('this controller %s is not the fetched %s' % (self.controller, self.fetched / CONTROLLER))
        running = sha256(self.controller)
        self.source_record['controllerSha256'] = running
        if running != planned[CONTROLLER]:
            raise StepFailed('this controller (SHA-256 %s) differs from %s at %s (%s)'
                             % (running, CONTROLLER, self.source_commit, planned[CONTROLLER]))
        if self.inputs != (self.fetched / 'inputs').resolve():
            raise StepFailed('--inputs %s is not the fetched %s' % (self.inputs, self.fetched / 'inputs'))
        self.planned = planned
        self.verify_fetched('before')

    def verify_fetched(self, label):
        """Every file under the fetched tree (inputs and tools) equals the plan: none missing, extra or changed."""
        actual = {k: v for k, v in tree_hashes(self.fetched).items() if k not in FETCH_RESERVED}
        want = self.planned
        missing = sorted(set(want) - set(actual))
        extra = sorted(set(actual) - set(want))
        changed = sorted(n for n in set(want) & set(actual) if want[n] != actual[n])
        report = dict(planSha256=self.plan_sha256, sourceCommit=self.source_commit, files=len(want), missing=missing,
                      unlisted=extra, changed=changed,
                      status='passed' if not (missing or extra or changed) else 'failed')
        write_json(self.out / ('fetched-%s.json' % label), report)
        if report['status'] != 'passed':
            raise StepFailed('fetched inputs and tools differ from the plan (%s): missing %s, unlisted %s, '
                             'changed %s' % (label, missing[:5], extra[:5], changed[:5]))

    # ----- steps -----
    def step_environment(self):
        for path, what in ((self.fetched, 'fetched tree'), (self.inputs, 'inputs'), (self.worker, 'worker'),
                           (self.baseline, 'baseline')):
            if inside(self.out, path):
                raise StepFailed('output directory lies inside the %s' % what)
        env = self.out / 'environment'
        env.mkdir()
        self.bind_source(env)
        runtime = {k: v for k, v in sorted(os.environ.items())
                   if k.startswith(RUNTIME_ENV_PREFIXES) and not CREDENTIAL_NAME.search(k)}
        write_json(env / 'runtime-environment.json', runtime)
        refused = sorted(k for k in REFUSED_RUNTIME_ENV if os.environ.get(k, '') not in ('', '0'))
        if refused:
            raise StepFailed('ambient runtime overrides would skew or instrument the run: %s'
                             % ', '.join('%s=%s' % (k, os.environ[k]) for k in refused))
        self.require_time(START_MIN_REMAINING, 'the whole sequence')
        identity = dict(cudaArchitecture=self.cuda_arch, expectedDevice=NATIVE_DEVICES[self.cuda_arch],
                        imageRef=self.image_ref, sourceCommit=self.source_commit, python=sys.version,
                        platform=platform.uname()._asdict(), deadline=self.deadline,
                        recordedEnvironment={k: os.environ[k] for k in RECORDED_ENV if k in os.environ},
                        credentialLikeEnvironmentNames=sorted(k for k in os.environ if CREDENTIAL_NAME.search(k)))
        write_json(env / 'identity.json', identity)
        # GPU identity first: it is retained even when a later check refuses.
        full = self.query(['-q'])
        (env / 'nvidia-smi-q.txt').write_text(full.stdout + ('\n--- stderr ---\n' + full.stderr if full.stderr else ''))
        fields = 'name,uuid,driver_version,compute_cap,clocks.max.sm,power.limit'
        csv = self.query(['--query-gpu=' + fields, '--format=csv'])
        (env / 'gpu.csv').write_text(csv.stdout + ('\n--- stderr ---\n' + csv.stderr if csv.stderr else ''))
        if full.returncode or csv.returncode:
            raise StepFailed('nvidia-smi exited %s/%s' % (full.returncode, csv.returncode))
        rows = [ln for ln in csv.stdout.splitlines()[1:] if ln.strip()]
        if len(rows) != 1:
            raise StepFailed('expected exactly one visible GPU, nvidia-smi lists %d' % len(rows))
        gpu = [c.strip() for c in rows[0].split(',')]
        if len(gpu) != 6 or gpu[3].replace('.', '') != self.cuda_arch or NATIVE_DEVICES[self.cuda_arch] not in gpu[0]:
            raise StepFailed('GPU %r (compute capability %s) is not the expected %s, sm_%s'
                             % (gpu[0], gpu[3] if len(gpu) > 3 else '?', NATIVE_DEVICES[self.cuda_arch], self.cuda_arch))
        # Worker and baseline identities (the fetched inputs were verified by bind_source).
        worker_files = tree_hashes(self.worker)
        write_json(env / 'worker-files.json', worker_files)
        self.recorded['worker'] = worker_files
        binding = json.loads((self.worker / 'binding.json').read_text())
        receipt = json.loads((self.worker / 'build-receipt.json').read_text())
        shutil.copyfile(self.worker / 'binding.json', env / 'binding.json')
        shutil.copyfile(self.worker / 'build-receipt.json', env / 'build-receipt.json')
        grind = worker_files.get('grind')
        if (not grind or binding.get('files', {}).get('grind') != grind or receipt.get('binarySha256') != grind
                or receipt.get('cudaArchitecture') != self.cuda_arch
                or binding.get('cudaArchitecture', self.cuda_arch) != self.cuda_arch):
            raise StepFailed('installed binary, binding and build receipt do not agree on sm_%s' % self.cuda_arch)
        for name, digest in binding.get('files', {}).items():
            if worker_files.get(name) != digest:
                raise StepFailed('installed file differs from binding.json: ' + name)
        if json.loads((self.gate / 'binding.json').read_text()) != binding:
            raise StepFailed('installed binding differs from the gate binding.json')
        baseline = sha256(self.baseline)
        self.recorded['baseline'] = baseline
        if baseline != self.baseline_sha256:
            raise StepFailed('baseline binary SHA-256 %s differs from the expected %s' % (baseline, self.baseline_sha256))
        if baseline == grind:
            raise StepFailed('baseline and candidate are the same binary')
        oci = json.loads((self.gate / 'oci-identity.json').read_text())
        digest = self.image_ref.rsplit('@', 1)[1]
        image = dict(imageRef=self.image_ref, gateImageDigest=oci.get('imageDigest'),
                     imageDigestMatchesGateIdentity=oci.get('imageDigest') == digest,
                     candidateSha256=grind, baselineSha256=baseline)
        write_json(env / 'binaries.json', image)
        if not image['imageDigestMatchesGateIdentity']:
            raise StepFailed('--image-ref digest %s differs from the gate oci-identity.json %s'
                             % (digest, oci.get('imageDigest')))
        guard = self.architecture_guard()
        expected = json.loads((self.gate / 'expected.json').read_text())
        labels = [c['label'] for c in expected['cases']]
        if len(labels) != GATE_CASES or len(set(labels)) != GATE_CASES or 'round0-gap21' not in labels:
            raise StepFailed('expected.json is not the %d-case native gate' % GATE_CASES)
        problems = comparison_compatibility((self.inputs / 'comparison/compare_ranked.py').read_text(),
                                            self.baseline_sha256, self.cuda_arch)
        if problems:
            raise StepFailed('; '.join(problems))
        return dict(gpu=dict(zip(fields.split(','), gpu)), candidateSha256=grind, baselineSha256=baseline,
                    imageDigestMatchesGateIdentity=image['imageDigestMatchesGateIdentity'],
                    workerArchitectureGuard=guard)

    def step_gate(self):
        self.require_time(GATE_OUTER_SECONDS + UNITS_MIN_REMAINING + COMPARE_MIN_REMAINING, 'the gate')
        result_dir = self.out / 'gate'
        result_dir.mkdir()
        bundle = Path(tempfile.mkdtemp(prefix='qsb-pqb-gate-'))
        try:
            # run_measure.py's bundle layout. grind-upstream is required to exist and is hashed, but the
            # correctness-only profile never executes it: it points at the candidate, not at a second binary.
            for name, target in (('grind-ranked', self.worker / 'grind'), ('grind-upstream', self.worker / 'grind'),
                                 ('fixtures', self.gate / 'fixtures'), ('expected.json', self.gate / 'expected.json')):
                (bundle / name).symlink_to(target)
            env = self.child_env(dict(QSB_MEASURE_DEADLINE=str(GATE_RUNNER_DEADLINE), **self.test_gate_env))
            run = self.execute('gate', [self.python, self.gate / 'run_measure.py', bundle, result_dir / 'result.json',
                                        '--correctness-only'], timeout=GATE_OUTER_SECONDS, env=env, cwd=bundle)
        finally:
            shutil.rmtree(bundle, ignore_errors=True)
        result = self.read_json(result_dir / 'result.json')
        rows = result.get('correctness') or []
        device = (result.get('device') or {}).get('device') if isinstance(result.get('device'), dict) else None
        native = (result.get('nativeDevice') is True and isinstance(device, str)
                  and NATIVE_DEVICES[self.cuda_arch] in device) or self.allow_emulated_gate
        summary = dict(exitCode=run['exitCode'], status=result.get('status'), cases=len(rows),
                       passedCases=sum(1 for r in rows if r.get('pass')), device=result.get('device'))
        if (run['exitCode'] != 0 or result.get('status') != 'passed' or result.get('correctnessPassed') is not True
                or len(rows) != GATE_CASES or not all(r.get('pass') for r in rows) or not native):
            raise StepFailed('native correctness gate failed: %s' % json.dumps(summary)[:600])
        return summary

    def step_units(self):
        self.require_time(UNITS_MIN_REMAINING + COMPARE_MIN_REMAINING, 'three units and the comparison')
        # qualify_all refuses each unit with < 1100 s left; hand it a deadline that keeps the
        # comparison and collection reservations.
        deadline = self.deadline - self.collect_margin - COMPARE_MIN_REMAINING
        run = self.execute('units', self.units_argv(deadline), timeout=UNITS_OUTER_SECONDS, env=self.child_env(),
                           cwd=self.out / 'logs')
        result = self.read_json(self.out / 'units' / 'result.json')
        stages = result.get('stages') or []
        summary = dict(exitCode=run['exitCode'], status=result.get('status'), error=result.get('error'),
                       stages=[dict(stage=s.get('stage'), status=s.get('status')) for s in stages], unitsDeadline=deadline)
        if (run['exitCode'] != 0 or result.get('status') != 'passed' or len(stages) != 3
                or not all(s.get('status') == 'passed' for s in stages)):
            raise StepFailed('production units failed: %s' % json.dumps(summary)[:600])
        return summary

    def units_argv(self, deadline):
        return [self.python, self.gate / 'qualify_all.py', self.gate, self.out / 'units', deadline, self.cuda_arch]

    def step_comparison(self):
        self.require_time(COMPARE_MIN_REMAINING, 'the matched comparison')
        (self.out / 'comparison').mkdir()
        deadline = self.deadline - self.collect_margin
        timeout = deadline - self.now() - COMPARE_SAFETY_SECONDS
        env = self.child_env(dict(PYTHONPATH=str(self.gate)))
        run = self.execute('comparison', [self.python, self.inputs / 'comparison' / 'compare_ranked.py', self.gate,
                                          self.baseline, self.out / 'comparison' / 'samples', deadline,
                                          self.baseline_sha256, self.cuda_arch],
                           timeout=timeout, env=env, cwd=self.out / 'logs')
        samples = self.out / 'comparison' / 'samples'
        completion = self.read_json(samples / 'completion.json')
        want = {'%s-%d-%s' % (stage, pair, label) for stage in COMPARISON_STAGES
                for pair in range(COMPARISON_PAIRS) for label in ('baseline', 'candidate')}
        found = {p.parent.name for p in samples.glob('*/sample.json')} if samples.is_dir() else set()
        summary = dict(exitCode=run['exitCode'], status=completion.get('status'), samples=len(found),
                       expectedSamples=len(want), comparisonDeadline=deadline)
        if run['exitCode'] != 0 or completion.get('status') != 'passed' or found != want:
            raise StepFailed('matched comparison failed: %s' % json.dumps(summary)[:600])
        return summary

    def step_reverify(self):
        self.verify_fetched('after')
        worker = tree_hashes(self.worker)
        baseline = sha256(self.baseline)
        report = dict(workerUnchanged=worker == self.recorded.get('worker'),
                      baselineUnchanged=baseline == self.recorded.get('baseline'),
                      changedWorkerFiles=sorted(n for n in set(worker) | set(self.recorded.get('worker', {}))
                                                if worker.get(n) != self.recorded.get('worker', {}).get(n)))
        write_json(self.out / 'reverify.json', report)
        if not (report['workerUnchanged'] and report['baselineUnchanged']):
            raise StepFailed('worker or baseline changed during the run: %s' % json.dumps(report)[:600])
        return report

    @staticmethod
    def read_json(path):
        try:
            value = json.loads(Path(path).read_text())
            return value if isinstance(value, dict) else {}
        except (OSError, ValueError):
            return {}

    # ----- sequence -----
    def run(self):
        """Create the marker, run the sequence, write the receipts. Returns the exit status."""
        self.out.mkdir()                     # one-shot marker: FileExistsError on any reuse, nothing written
        started = self.now()
        result = dict(format=FORMAT, status='incomplete', deadline=self.deadline, collectMarginSeconds=self.collect_margin,
                      cudaArchitecture=self.cuda_arch, imageRef=self.image_ref, sourceCommit=self.source_commit,
                      source=dict(fetchReceipt=str(self.fetch_receipt), expectedPlanSha256=self.plan_sha256),
                      baseline=dict(path=str(self.baseline), expectedSha256=self.baseline_sha256),
                      startedAt=started, deviations=DEVIATIONS,
                      evidenceKind='Native qualification on one RunPod pod; component and unit evidence only. '
                                   'Not a deployment, release, enrollment or on-chain fee result.',
                      steps=[dict(name=name, status='not-run') for name in STEPS])
        if self.test_gate_env or self.allow_emulated_gate:
            result['testOverrides'] = dict(gateEnv=self.test_gate_env, allowEmulatedGate=self.allow_emulated_gate)
        write_json(self.out / 'result.json', result)
        status = 1
        previous = {sig: signal.getsignal(sig) for sig in (signal.SIGTERM, signal.SIGHUP)}

        def interrupt(signum, _frame):
            raise Interrupted('signal %d' % signum)
        try:
            for sig in previous:
                signal.signal(sig, interrupt)
            failed = False
            for index, name in enumerate(STEPS):
                row = result['steps'][index]
                if failed and name != 'reverify':
                    continue
                if name == 'reverify' and 'worker' not in self.recorded:
                    continue             # nothing recorded to compare against
                row.update(status='running', startedAt=self.now())
                write_json(self.out / 'result.json', result)
                try:
                    row['details'] = getattr(self, 'step_' + name)()
                    row['status'] = 'passed'
                except Interrupted as error:
                    row.update(status='failed', error='Interrupted: %s' % error)
                    failed = True
                    break
                except Exception as error:   # noqa: BLE001  every failure is retained, never retried
                    row.update(status='failed', error='%s: %s' % (type(error).__name__, str(error)[:800]))
                    failed = True
                finally:
                    row['endedAt'] = self.now()
                    write_json(self.out / 'result.json', result)
            status = 1 if failed or any(r['status'] != 'passed' for r in result['steps']) else 0
        except Interrupted as error:
            result['error'] = 'Interrupted: %s' % error
        finally:
            self.stop_child()
            for sig, handler in previous.items():
                signal.signal(sig, handler)
            result['status'] = 'passed' if status == 0 else 'failed'
            result['notRun'] = [r['name'] for r in result['steps'] if r['status'] == 'not-run']
            result['failedSteps'] = [r['name'] for r in result['steps'] if r['status'] not in ('passed', 'not-run')]
            result['source'].update(self.source_record)
            result['endedAt'] = self.now()
            result['elapsedSeconds'] = result['endedAt'] - started
            self.finalize(result, status)
        return status

    def finalize(self, result, status):
        write_json(self.out / 'result.json', result)
        write_text(self.out / 'exit-code.txt', '%d\n' % status)
        rows = []
        for path in sorted(self.out.rglob('*')):
            rel = path.relative_to(self.out).as_posix()
            if path.is_file() and not path.is_symlink() and rel != 'SHA256SUMS':
                rows.append('%s  %s\n' % (sha256(path), rel))
        write_text(self.out / 'SHA256SUMS', ''.join(rows))


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--fetch-receipt', type=Path, required=True, help='FETCHED/fetch-receipt.json (fetch_inputs.py)')
    parser.add_argument('--plan-sha256', required=True, help='SHA-256 of the committed fetch plan')
    parser.add_argument('--inputs', type=Path, required=True, help='FETCHED/inputs: gate/ and comparison/')
    parser.add_argument('--baseline', type=Path, required=True, help='previous release grind binary')
    parser.add_argument('--baseline-sha256', required=True)
    parser.add_argument('--deadline', required=True, help='fixed absolute deadline, epoch seconds')
    parser.add_argument('--image-ref', required=True, help='the pod image, by digest')
    parser.add_argument('--source-commit', required=True, help='commit the plan fetched every file at')
    parser.add_argument('--cuda-arch', default='86', choices=sorted(NATIVE_DEVICES))
    parser.add_argument('--collect-margin', type=int, default=DEFAULT_COLLECT_MARGIN)
    parser.add_argument('out', type=Path)
    args = parser.parse_args(argv)
    for value, pattern, what in ((args.plan_sha256, HEX64, 'plan SHA-256'),
                                 (args.baseline_sha256, HEX64, 'baseline SHA-256'),
                                 (args.deadline, re.compile(r'[0-9]{10}'), 'deadline'),
                                 (args.source_commit, re.compile(r'[0-9a-f]{40}'), 'source commit'),
                                 (args.image_ref, re.compile(r'[^@\s]+@sha256:[0-9a-f]{64}'), 'image reference')):
        if not pattern.fullmatch(value):
            parser.error('invalid ' + what)
    if args.collect_margin < 300:
        parser.error('collection margin must be at least 300 seconds')
    return args


def main(argv=None, **overrides):
    args = parse_args(argv)
    runner = Runner(inputs=args.inputs, fetch_receipt=args.fetch_receipt, plan_sha256=args.plan_sha256,
                    baseline=args.baseline, baseline_sha256=args.baseline_sha256, deadline=args.deadline,
                    image_ref=args.image_ref, source_commit=args.source_commit, out=args.out,
                    cuda_arch=args.cuda_arch,
                    collect_margin=args.collect_margin, **overrides)
    try:
        status = runner.run()
    except FileExistsError:
        print('output directory exists: this run is one-shot; reconcile it, never reuse it', file=sys.stderr)
        return 2
    print(json.dumps(dict(status='passed' if status == 0 else 'failed', out=str(runner.out))))
    return status


if __name__ == '__main__':
    sys.exit(main())
