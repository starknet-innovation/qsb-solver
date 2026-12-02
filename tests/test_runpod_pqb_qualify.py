"""The RunPod in-pod qualification runner and chunked export, dry-run without a GPU or RunPod.

The gate step runs the real run_measure.py --correctness-only on the CPU-emulated grinder; the
unit step runs the real qualify_all.py with a stand-in per-unit runner (qualify_image.py needs an
installed /opt/qsb-pqb and a native device); the comparison step is a stand-in script, because
compare_ranked.py needs /opt/qsb-pqb and production-sized ranges. nvidia-smi is a stand-in.
Nothing here is GPU evidence.
"""
import hashlib
import importlib.util
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tests'))
import pqb_emulation as emu  # noqa: E402

OPS = ROOT / 'ops/runpod-pqb-qualify'


def load(name):
    spec = importlib.util.spec_from_file_location('runpod_' + name, OPS / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


pod = load('run_in_pod')
staging = load('stage_inputs')
fetching = load('fetch_inputs')
export = load('export_chunks')
reassembly = load('reassemble')
BINARY = emu.build()
COMMIT = 'ab' * 20                     # commit A: inputs and tools
PLAN_COMMIT = 'ef' * 20                # commit B: the plan
RUN_DIR = 'ops/runpod-pqb-qualify/runs/test'
PLAN_PATH = RUN_DIR + '/fetch-plan.json'
IMAGE = 'ghcr.io/example/qsb-solver@sha256:' + 'cd' * 32

NVIDIA_SMI = r'''
import os,sys
row=os.environ.get('FAKE_GPU_ROW','NVIDIA GeForce RTX 4090, GPU-0000, 570.86.15, 8.9, 3120 MHz, 450.00 W')
if sys.argv[1]=='--query-gpu=compute_cap':          # the worker's own architecture guard
    print(os.environ.get('FAKE_GUARD_CAP', row.split(',')[3].strip()))
elif sys.argv[1]=='-q':
    print('==============NVSMI LOG==============\nProduct Name : NVIDIA GeForce RTX 4090\nVBIOS Version : 95.02.3C.00.01')
else:
    print('name, uuid, driver_version, compute_cap, clocks.max.sm [MHz], power.limit [W]')
    print(os.environ.get('FAKE_GPU_ROW','NVIDIA GeForce RTX 4090, GPU-0000, 570.86.15, 8.9, 3120 MHz, 450.00 W'))
'''

# Calls the real qualify_all.run with a stand-in unit runner that writes a per-unit result.
UNITS = r'''
import json,sys
from pathlib import Path
gate,result,deadline,arch,mode=sys.argv[1:6]
sys.path.insert(0,gate)
import qualify_all
def unit(gate,out,stage,cuda_arch):
    assert cuda_arch==arch
    out.mkdir()
    status='failed' if mode=='fail-round0' and stage=='round0' else 'passed'
    (out/'result.json').write_text(json.dumps(dict(status=status,stage=stage,emulated=True)))
    return dict(status=status)
out=qualify_all.run(gate,result,int(deadline),arch,runner=unit)
if mode=='tamper':
    with open(Path(gate)/'expected.json','a') as f: f.write(' ')
print(json.dumps(out))
sys.exit(0 if out['status']=='passed' else 1)
'''

COMPARE = r'''
import hashlib,json,os,sys
from pathlib import Path
ARGUMENTS = ('gate', 'baseline', 'result', 'deadline', 'baseline_sha256', 'cuda_arch')
gate,baseline,samples,deadline,baseline_sha,arch=sys.argv[1:7]
assert hashlib.sha256(Path(baseline).read_bytes()).hexdigest()==baseline_sha and arch in ('86','89')
assert os.environ['PYTHONPATH']==gate and os.environ['PYTHONDONTWRITEBYTECODE']=='1'
assert not [k for k in os.environ if k.startswith(('QG_','QSB_MEASURE_')) or 'TOKEN' in k]
samples=Path(samples);samples.mkdir()
for stage in ('pin','round0','round1'):
    for pair in range(3):
        for label in ('baseline','candidate'):
            d=samples/('%s-%d-%s'%(stage,pair,label));d.mkdir()
            (d/'sample.json').write_text(json.dumps(dict(stage=stage,pair=pair,label=label,emulated=True)))
(samples/'completion.json').write_text(json.dumps(dict(status='passed',pairsPerStage=3)))
'''


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def script(path, text):
    path.write_text('#!' + sys.executable + '\n' + text)
    path.chmod(0o755)
    return path


def reader(overrides):
    """read(repo_path) at commit A: the working tree, with per-test files layered on top."""
    def read(path):
        staging.safe_path(path)
        return overrides[path] if path in overrides else (ROOT / path).read_bytes()
    return read


def fake_fetcher(plan_text, read, served=None):
    """Serves raw.githubusercontent.com URLs from memory: the plan at B, any file at A."""
    prefix = 'https://raw.githubusercontent.com/%s/' % fetching.REPOSITORY
    served = served if served is not None else []

    def fetch(url):
        served.append(url)
        assert url.startswith(prefix), url
        commit, _, path = url[len(prefix):].partition('/')
        if commit == PLAN_COMMIT and path == PLAN_PATH:
            return plan_text.encode()
        if commit == COMMIT:
            try:
                return read(path)
            except OSError:
                raise fetching.FetchError('%s: HTTP 404' % url)
        raise fetching.FetchError('%s: HTTP 404' % url)
    return fetch


class Fixture:
    """An installed worker, a committed-style fetch plan, a fetched tree (plan -> fake fetch) and stand-ins."""

    def __init__(self, root, arch='89', binary=None, overrides=None):
        root.mkdir(exist_ok=True)
        self.root = root
        self.worker = root / 'opt-qsb-pqb'
        self.worker.mkdir()
        shutil.copy(binary or BINARY, self.worker / 'grind')
        for name in ('pqb_handler.py', 'pqb_ranges.py'):
            shutil.copy(ROOT / 'worker/pqb' / name, self.worker / name)
        files = {n: sha256(self.worker / n) for n in ('grind', 'pqb_handler.py', 'pqb_ranges.py')}
        binding = dict(format='qsb-pqb-candidate-v1', status='HOLD', solverCommit=COMMIT, cudaArchitecture=arch,
                       files=files)
        (self.worker / 'binding.json').write_text(json.dumps(binding, indent=1))
        (self.worker / 'build-receipt.json').write_text(json.dumps(dict(binarySha256=files['grind'],
                                                                        cudaArchitecture=arch)))
        self.baseline = root / 'baseline-grind'
        self.baseline.write_bytes(b'previous release grinder (stand-in, never executed here)\n')
        self.bin = root / 'bin'
        self.bin.mkdir()
        self.nvidia_smi = script(self.bin / 'nvidia-smi', NVIDIA_SMI)
        self.units = script(self.bin / 'fake_units.py', UNITS)
        self.compare = script(self.bin / 'fake_compare.py', COMPARE)
        oci = json.dumps(dict(format='qsb-pqb-oci-identity-v1', imageDigest=IMAGE.split('@')[1]))
        # What commit A would contain: the CI binding and identity, and the stand-in comparison.
        self.repo = {RUN_DIR + '/binding.json': (self.worker / 'binding.json').read_bytes(),
                     RUN_DIR + '/oci-identity.json': oci.encode(),
                     staging.COMPARISON: self.compare.read_bytes()}
        self.repo.update(overrides or {})
        self.read = reader(self.repo)
        self.repo[RUN_DIR + '/gate-SHA256SUMS'] = staging.gate_sums(
            self.read, RUN_DIR + '/binding.json', RUN_DIR + '/oci-identity.json').encode()
        self.plan = staging.build_plan(COMMIT, RUN_DIR + '/binding.json', RUN_DIR + '/oci-identity.json',
                                       RUN_DIR + '/gate-SHA256SUMS', self.read)
        self.plan_sha = hashlib.sha256(self.plan.encode()).hexdigest()
        self.fetched = root / 'fetched'
        fetching.fetch(COMMIT, PLAN_PATH, PLAN_COMMIT, self.plan_sha, self.fetched,
                       fetcher=fake_fetcher(self.plan, self.read))
        self.inputs = self.fetched / 'inputs'
        self.receipt = self.fetched / 'fetch-receipt.json'
        self.controller = self.fetched / 'tools/run_in_pod.py'
        self.arch = arch

    def runner(self, out, *, units_mode='pass', **overrides):
        units, fixture = self.units, self

        class Stand(pod.Runner):
            def units_argv(self, deadline):
                return [sys.executable, units, self.gate, self.out / 'units', deadline, self.cuda_arch, units_mode]
        args = dict(inputs=self.inputs, fetch_receipt=self.receipt, plan_sha256=self.plan_sha,
                    baseline=self.baseline, baseline_sha256=sha256(self.baseline), controller=self.controller,
                    deadline=int(time.time()) + 10000, image_ref=IMAGE, source_commit=COMMIT, out=out,
                    cuda_arch=fixture.arch, worker=self.worker, nvidia_smi=str(self.nvidia_smi),
                    test_gate_env={'QSB_MEASURE_ALLOW_EMULATION': '1'}, allow_emulated_gate=True)
        args.update(overrides)
        return Stand(**args)


def check_sums(out):
    listed = dict(reversed(line.split('  ', 1)) for line in (out / 'SHA256SUMS').read_text().splitlines())
    actual = {p.relative_to(out).as_posix(): sha256(p) for p in out.rglob('*') if p.is_file()}
    actual.pop('SHA256SUMS')
    return listed == actual


@unittest.skipUnless(BINARY, 'no C++ compiler')
class RunnerTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.fx = Fixture(self.root / 'fx')
        self.out = self.root / 'result'

    def tearDown(self):
        self.temp.cleanup()

    def receipt(self, status):
        """Every exit after the marker: result.json, exit-code.txt and a complete SHA256SUMS."""
        result = json.loads((self.out / 'result.json').read_text())
        self.assertEqual((self.out / 'exit-code.txt').read_text(), '%d\n' % status)
        self.assertTrue(check_sums(self.out))
        self.assertEqual(result['status'], 'passed' if status == 0 else 'failed')
        self.assertEqual([s['name'] for s in result['steps']], list(pod.STEPS))
        return result, {s['name']: s for s in result['steps']}

    def test_pass_end_to_end_then_export_and_reassemble(self):
        status = self.fx.runner(self.out).run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 0, json.dumps(result, indent=1)[:3000])
        self.assertEqual({s['status'] for s in steps.values()}, {'passed'})
        self.assertEqual((result['notRun'], result['failedSteps']), ([], []))
        self.assertTrue(result['deviations'])
        self.assertEqual(result['testOverrides']['allowEmulatedGate'], True)   # never silent
        gate = json.loads((self.out / 'gate/result.json').read_text())
        self.assertEqual((gate['mode'], gate['status'], len(gate['correctness'])), ('correctness-only', 'passed', 14))
        self.assertEqual(steps['gate']['details']['passedCases'], 14)
        units = json.loads((self.out / 'units/result.json').read_text())
        self.assertEqual([s['stage'] for s in units['stages']], ['pinning', 'round0', 'round1'])
        self.assertEqual(steps['comparison']['details']['samples'], 18)
        env = steps['environment']['details']
        self.assertEqual((env['gpu']['compute_cap'], env['imageDigestMatchesGateIdentity']), ('8.9', True))
        self.assertEqual(env['workerArchitectureGuard'], '89')
        self.assertFalse((self.fx.worker / '__pycache__').exists())   # the guard writes no bytecode
        self.assertIn('VBIOS', (self.out / 'environment/nvidia-smi-q.txt').read_text())
        for name in ('gate', 'units', 'comparison'):
            self.assertTrue((self.out / 'logs' / (name + '.invocation.json')).is_file())
        # The units argv carries the expected architecture through to qualify_all.
        argv = json.loads((self.out / 'logs/units.invocation.json').read_text())['argv']
        self.assertEqual(argv[5], '89')
        # Nothing executed wrote into the staged inputs (no bytecode, no stray files).
        self.assertEqual(json.loads((self.out / 'fetched-after.json').read_text())['status'], 'passed')
        # The fetch receipt and the running controller's hash are recorded.
        source = result['source']
        self.assertEqual((source['fetchReceipt']['sourceCommit'], source['planSha256']), (COMMIT, self.fx.plan_sha))
        self.assertEqual(source['controllerSha256'], sha256(OPS / 'run_in_pod.py'))
        self.assertTrue((self.out / 'environment/fetch-receipt.json').is_file())
        # Export in chunks as exec-pod would, then reassemble and verify locally.
        first = export.chunk(self.out, 0, 4096)
        total = json.loads(first.splitlines()[0].split(' ', 1)[1])['total']
        self.assertGreater(total, 1)
        captures = [first] + [export.chunk(self.out, i, 4096) for i in range(1, total)]
        archive_sha = (self.root / 'result.tar.gz.sha256').read_text().split()[0]
        summary = reassembly.reassemble(['noise\n' + ''.join(reversed(captures))], self.root / 'local', archive_sha)
        self.assertEqual((summary['resultStatus'], summary['archiveSha256']), ('passed', archive_sha))
        self.assertEqual((self.root / 'local/result.json').read_bytes(), (self.out / 'result.json').read_bytes())

    def test_wrong_answer_in_the_gate_stops_before_units(self):
        expected = json.loads((self.fx.inputs / 'gate/expected.json').read_text())
        case = next(c for c in expected['cases'] if c['hits'])
        case['hits'] = case['hits'][1:]                            # the grinder finds one more
        self.fx = Fixture(self.root / 'fx2', overrides={staging.GATE_SOURCES['expected.json']:
                                                        json.dumps(expected).encode()})
        status = self.fx.runner(self.out).run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertEqual(steps['gate']['status'], 'failed')
        self.assertIn('native correctness gate failed', steps['gate']['error'])
        self.assertEqual(result['notRun'], ['units', 'comparison'])
        self.assertEqual(steps['reverify']['status'], 'passed')    # hashes re-checked after a failure too
        self.assertFalse((self.out / 'units').exists())
        self.assertTrue((self.out / 'gate/failed-invocations/00/invocation.json').is_file())

    def test_lost_batch_in_the_gate_stops_before_units(self):
        # The kernel's own lost-hits path: with a one-hit buffer, any batch with more hits loses
        # them, and a ranged run must exit 6 ("the range is not complete") instead of reporting it.
        source = Path(self.temp.name) / 'grind-hitcap1.cu'
        text = (ROOT / 'research/pqb-ranked/grind.cu').read_text()
        self.assertEqual(text.count('static const uint HIT_CAP = 1u << 20;'), 1)
        source.write_text(text.replace('static const uint HIT_CAP = 1u << 20;', 'static const uint HIT_CAP = 1u;'))
        self.fx = Fixture(self.root / 'fx2', binary=emu.build(source))
        status = self.fx.runner(self.out).run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertEqual(steps['gate']['status'], 'failed')
        self.assertIn('native correctness gate failed', steps['gate']['error'])
        self.assertEqual(result['notRun'], ['units', 'comparison'])
        self.assertFalse((self.out / 'units').exists())
        lost = [p for p in (self.out / 'gate').rglob('stderr*') if 'range is not complete' in p.read_text()]
        self.assertTrue(lost)                                      # the lost hits are retained as evidence

    def test_failed_unit_stops_the_comparison(self):
        status = self.fx.runner(self.out, units_mode='fail-round0').run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertEqual(steps['units']['status'], 'failed')
        units = json.loads((self.out / 'units/result.json').read_text())
        self.assertEqual([(s['stage'], s['status']) for s in units['stages']],
                         [('pinning', 'passed'), ('round0', 'failed')])           # round1 never started
        self.assertIn('production units failed', steps['units']['error'])
        self.assertEqual(result['notRun'], ['comparison'])
        self.assertFalse((self.out / 'comparison').exists())

    def test_deadline_too_close_runs_nothing(self):
        status = self.fx.runner(self.out, deadline=int(time.time()) + pod.START_MIN_REMAINING).run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertIn('Insufficient time', steps['environment']['error'])
        self.assertEqual(result['notRun'], ['gate', 'units', 'comparison', 'reverify'])
        self.assertFalse((self.out / 'logs').exists())

    def test_existing_output_directory_is_never_reused(self):
        self.out.mkdir()
        (self.out / 'earlier.txt').write_text('earlier run\n')
        with self.assertRaises(FileExistsError):
            self.fx.runner(self.out).run()
        argv = ['--inputs', str(self.fx.inputs), '--fetch-receipt', str(self.fx.receipt),
                '--plan-sha256', self.fx.plan_sha, '--baseline', str(self.fx.baseline),
                '--baseline-sha256', sha256(self.fx.baseline), '--deadline', str(int(time.time()) + 10000),
                '--image-ref', IMAGE, '--source-commit', COMMIT, '--cuda-arch', '89', str(self.out)]
        with redirect_stderr(io.StringIO()) as err:
            self.assertEqual(pod.main(argv, worker=self.fx.worker, nvidia_smi=str(self.fx.nvidia_smi),
                                      controller=self.fx.controller), 2)
        self.assertIn('one-shot', err.getvalue())
        self.assertEqual([p.name for p in self.out.iterdir()], ['earlier.txt'])   # untouched

    def test_tampered_input_before_the_run(self):
        with open(self.fx.inputs / 'gate/fixtures/pin.txt', 'ab') as stream:
            stream.write(b'\n')
        status = self.fx.runner(self.out).run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertIn('differ from the plan', steps['environment']['error'])
        self.assertEqual(json.loads((self.out / 'fetched-before.json').read_text())['changed'],
                         ['inputs/gate/fixtures/pin.txt'])
        self.assertEqual(result['notRun'], ['gate', 'units', 'comparison', 'reverify'])
        self.assertFalse((self.out / 'environment/nvidia-smi-q.txt').exists())   # refused before nvidia-smi

    def test_tampered_input_during_the_run(self):
        status = self.fx.runner(self.out, units_mode='tamper').run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertEqual(steps['units']['status'], 'passed')
        self.assertEqual(steps['comparison']['status'], 'passed')
        self.assertEqual(steps['reverify']['status'], 'failed')
        self.assertEqual(json.loads((self.out / 'fetched-after.json').read_text())['changed'],
                         ['inputs/gate/expected.json'])

    def test_wrong_baseline_hash(self):
        status = self.fx.runner(self.out, baseline_sha256='0' * 64).run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertIn('baseline binary SHA-256', steps['environment']['error'])
        self.assertEqual(result['notRun'], ['gate', 'units', 'comparison'])
        self.assertEqual(steps['reverify']['status'], 'passed')

    def test_wrong_gpu_architecture_is_refused_before_compute(self):
        os.environ['FAKE_GPU_ROW'] = 'NVIDIA A10G, GPU-1111, 570.86.15, 8.6, 1710 MHz, 300.00 W'
        try:
            status = self.fx.runner(self.out).run()
        finally:
            del os.environ['FAKE_GPU_ROW']
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertIn('not the expected RTX 4090, sm_89', steps['environment']['error'])
        self.assertIn('A10G', (self.out / 'environment/gpu.csv').read_text())   # GPU identity retained

    def test_the_start_check_reserves_the_environment_steps_own_time(self):
        # After the environment step uses its worst case, the gate's own check must still pass.
        gate_needs = pod.GATE_OUTER_SECONDS + pod.UNITS_MIN_REMAINING + pod.COMPARE_MIN_REMAINING
        self.assertEqual(pod.START_MIN_REMAINING - pod.ENVIRONMENT_MAX_SECONDS, gate_needs)
        self.assertGreaterEqual(pod.ENVIRONMENT_MAX_SECONDS,
                                2 * pod.NVIDIA_SMI_SECONDS + pod.ARCHITECTURE_GUARD_SECONDS)

    def test_the_worker_architecture_guard_must_agree(self):
        # nvidia-smi's identity row says 8.9, but the worker's own guard query sees an 8.6 device.
        os.environ['FAKE_GUARD_CAP'] = '8.6'
        try:
            status = self.fx.runner(self.out).run()
        finally:
            del os.environ['FAKE_GUARD_CAP']
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertIn('worker architecture guard refused', steps['environment']['error'])
        self.assertIn('binary is sm_89', steps['environment']['error'])
        self.assertIn('gate', result['notRun'])

    def test_an_image_ref_that_is_not_the_gate_identity_is_refused(self):
        other = IMAGE.split('@')[0] + '@sha256:' + 'ee' * 32
        status = self.fx.runner(self.out, image_ref=other).run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertIn('differs from the gate oci-identity.json', steps['environment']['error'])
        self.assertFalse((self.out / 'logs/architecture-guard.invocation.json').exists())

    def test_the_comparison_script_must_take_the_baseline_and_architecture_explicitly(self):
        # The committed compare_ranked.py takes both from the caller, so it passes the preflight.
        source = (ROOT / 'research/pqb-ranked/measure/compare_ranked.py').read_text()
        self.assertEqual(pod.comparison_compatibility(source, sha256(self.fx.baseline), '89'), [])
        # A script that binds its own baseline and device (as before 2 December) is refused before compute.
        old = 'BASELINE_SHA = "%s"\nassert "A10G"\n' % ('0' * 64)
        self.assertTrue(pod.comparison_compatibility(old, 'a' * 64, '89'))
        self.fx = Fixture(self.root / 'fx2', overrides={staging.COMPARISON: old.encode()})
        status = self.fx.runner(self.out).run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertIn('compare_ranked.py', steps['environment']['error'])
        self.assertFalse((self.out / 'gate').exists())             # refused before any paid compute

    def test_credentials_are_not_passed_to_children(self):
        os.environ['RUNPOD_API_KEY'] = 'not-a-real-key'
        os.environ['QSB_MEASURE_SAMPLES'] = '1'
        try:
            status = self.fx.runner(self.out).run()
        finally:
            del os.environ['RUNPOD_API_KEY'], os.environ['QSB_MEASURE_SAMPLES']
        self.assertEqual(status, 0)                                 # the stand-in comparison asserts the scrub
        identity = json.loads((self.out / 'environment/identity.json').read_text())
        self.assertIn('RUNPOD_API_KEY', identity['credentialLikeEnvironmentNames'])
        self.assertNotIn('not-a-real-key', ''.join(p.read_text(errors='replace')
                                                   for p in self.out.rglob('*') if p.is_file()))

    def test_ambient_cuda_overrides_are_recorded_or_refused(self):
        os.environ['CUDA_CACHE_MAXSIZE'] = '1073741824'
        try:
            status = self.fx.runner(self.out).run()
        finally:
            del os.environ['CUDA_CACHE_MAXSIZE']
        self.assertEqual(status, 0)
        runtime = json.loads((self.out / 'environment/runtime-environment.json').read_text())
        self.assertEqual(runtime['CUDA_CACHE_MAXSIZE'], '1073741824')
        for name, value in (('CUDA_LAUNCH_BLOCKING', '1'), ('LD_PRELOAD', '/tmp/x.so')):
            out = self.root / ('refused-' + name)
            os.environ[name] = value
            try:
                status = self.fx.runner(out).run()
            finally:
                del os.environ[name]
            self.assertEqual(status, 1)
            result = json.loads((out / 'result.json').read_text())
            steps = {s['name']: s for s in result['steps']}
            self.assertIn(name, steps['environment']['error'])
            self.assertFalse((out / 'gate').exists())               # refused before any compute


    # ----- self-binding: refused in the environment step, before nvidia-smi or any child -----
    def refused(self, message, **overrides):
        status = self.fx.runner(self.out, **overrides).run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertIn(message, steps['environment']['error'])
        self.assertEqual(result['notRun'], ['gate', 'units', 'comparison', 'reverify'])
        self.assertFalse((self.out / 'environment/nvidia-smi-q.txt').exists())
        self.assertFalse((self.out / 'logs').exists())
        return result

    def test_edited_controller_is_refused(self):
        with open(self.fx.controller, 'a') as stream:
            stream.write('# edited after the fetch\n')
        result = self.refused('differs from tools/run_in_pod.py at ' + COMMIT)
        self.assertNotEqual(result['source']['controllerSha256'], sha256(OPS / 'run_in_pod.py'))

    def test_controller_outside_the_fetched_tree_is_refused(self):
        # Same bytes, wrong place: the repository copy is not the fetched, hash-bound one.
        self.refused('is not the fetched', controller=OPS / 'run_in_pod.py')

    def test_receipt_for_another_commit_is_refused(self):
        self.refused('fetch receipt is for commit', source_commit='12' * 20)

    def test_receipt_rewritten_to_another_commit_is_refused(self):
        receipt = json.loads(self.fx.receipt.read_text())
        receipt['sourceCommit'] = '12' * 20
        self.fx.receipt.write_text(json.dumps(receipt))
        self.refused('fetch receipt is for commit')
        # Claiming that commit on the command line does not help: the hashed plan names the real one.
        shutil.rmtree(self.out)
        self.refused('fetched plan is not', source_commit='12' * 20)

    def test_wrong_plan_hash_is_refused(self):
        self.refused('differs from --plan-sha256', plan_sha256='0' * 64)

    def test_missing_receipt_is_refused(self):
        self.fx.receipt.unlink()
        self.refused('fetch receipt')

    def test_extra_file_in_inputs_is_refused(self):
        (self.fx.inputs / 'gate/extra.json').write_text('{}')
        self.refused('differ from the plan')
        self.assertEqual(json.loads((self.out / 'fetched-before.json').read_text())['unlisted'],
                         ['inputs/gate/extra.json'])

    def test_inputs_outside_the_fetched_tree_are_refused(self):
        copy = self.root / 'copied-inputs'
        shutil.copytree(self.fx.inputs, copy)
        self.refused('is not the fetched', inputs=copy)


class PlanTest(unittest.TestCase):
    def setUp(self):
        self.repo = {RUN_DIR + '/binding.json': b'{"files": {}}', RUN_DIR + '/oci-identity.json': b'{}'}
        self.read = reader(self.repo)
        self.repo[RUN_DIR + '/gate-SHA256SUMS'] = staging.gate_sums(
            self.read, RUN_DIR + '/binding.json', RUN_DIR + '/oci-identity.json').encode()

    def plan(self, **changes):
        args = dict(commit=COMMIT, binding=RUN_DIR + '/binding.json', oci_identity=RUN_DIR + '/oci-identity.json',
                    gate_sums_path=RUN_DIR + '/gate-SHA256SUMS', read=self.read)
        args.update(changes)
        return staging.build_plan(**args)

    def test_plan_is_deterministic_and_complete(self):
        text = self.plan()
        self.assertEqual(text, self.plan())
        plan = json.loads(text)
        self.assertEqual((plan['format'], plan['repository'], plan['sourceCommit']),
                         (staging.PLAN_FORMAT, 'starknet-innovation/qsb-solver', COMMIT))
        paths = [f['path'] for f in plan['files']]
        self.assertEqual(paths, sorted(set(paths)))
        for required in ('tools/run_in_pod.py', 'tools/export_chunks.py', 'tools/fetch_inputs.py',
                         'inputs/gate/SHA256SUMS', 'inputs/gate/binding.json', 'inputs/gate/oci-identity.json',
                         'inputs/gate/fixtures/round0-gap21.txt', 'inputs/comparison/compare_ranked.py'):
            self.assertIn(required, paths)
        for entry in plan['files']:
            self.assertEqual(entry['sha256'], hashlib.sha256(self.read(entry['repoPath'])).hexdigest())
        # The fetched gate passes the image's own inventory check.
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'f'
            fetching.fetch(COMMIT, PLAN_PATH, PLAN_COMMIT, hashlib.sha256(text.encode()).hexdigest(), out,
                           fetcher=fake_fetcher(text, self.read))
            spec = importlib.util.spec_from_file_location('qi', out / 'inputs/gate/qualify_image.py')
            sys.path.insert(0, str(out / 'inputs/gate'))
            # Importing from the gate must not write __pycache__ into it (the runner's children run
            # with PYTHONDONTWRITEBYTECODE=1); otherwise the inventory check sees unlisted files.
            bytecode, sys.dont_write_bytecode = sys.dont_write_bytecode, True
            try:
                module = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(module)
                module.verify_gate((out / 'inputs/gate').resolve())
            finally:
                sys.dont_write_bytecode = bytecode
                sys.path.remove(str(out / 'inputs/gate'))

    def test_plan_rejects_unsafe_paths_and_stale_gate_sums(self):
        for bad in ('../binding.json', '/etc/passwd', 'a//b', './x', 'a\\b'):
            with self.subTest(bad), self.assertRaisesRegex(ValueError, 'unsafe'):
                self.plan(binding=bad)
        expected = json.loads((ROOT / staging.GATE_SOURCES['expected.json']).read_text())
        expected['fixtures']['../escape.txt'] = '0' * 64
        self.repo[staging.GATE_SOURCES['expected.json']] = json.dumps(expected).encode()
        with self.assertRaisesRegex(ValueError, 'unsafe fixture'):
            self.plan()
        del self.repo[staging.GATE_SOURCES['expected.json']]
        self.repo[RUN_DIR + '/oci-identity.json'] = b'{"changed": true}'
        with self.assertRaisesRegex(ValueError, 'regenerate'):
            self.plan()
        with self.assertRaisesRegex(ValueError, 'commit'):
            self.plan(commit='HEAD')


class FetchTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.out = self.root / 'fetched'
        self.repo = {RUN_DIR + '/binding.json': b'{"files": {}}', RUN_DIR + '/oci-identity.json': b'{}'}
        self.read = reader(self.repo)
        self.repo[RUN_DIR + '/gate-SHA256SUMS'] = staging.gate_sums(
            self.read, RUN_DIR + '/binding.json', RUN_DIR + '/oci-identity.json').encode()
        self.text = staging.build_plan(COMMIT, RUN_DIR + '/binding.json', RUN_DIR + '/oci-identity.json',
                                       RUN_DIR + '/gate-SHA256SUMS', self.read)

    def tearDown(self):
        self.temp.cleanup()

    def fetch(self, text=None, plan_sha=None, commit=COMMIT, read=None):
        text = self.text if text is None else text
        plan_sha = plan_sha or hashlib.sha256(text.encode()).hexdigest()
        return fetching.fetch(commit, PLAN_PATH, PLAN_COMMIT, plan_sha, self.out,
                              fetcher=fake_fetcher(text, read or self.read))

    def refused(self, message, **kwargs):
        with self.assertRaisesRegex(fetching.FetchError, message):
            self.fetch(**kwargs)
        self.assertFalse(self.out.exists())                        # nothing written, nothing claimed

    def test_fetch_writes_the_plan_files_and_a_receipt(self):
        served = []
        receipt = fetching.fetch(COMMIT, PLAN_PATH, PLAN_COMMIT, hashlib.sha256(self.text.encode()).hexdigest(),
                                 self.out, fetcher=fake_fetcher(self.text, self.read, served))
        plan = json.loads(self.text)
        self.assertEqual(served[0], 'https://raw.githubusercontent.com/starknet-innovation/qsb-solver/%s/%s'
                         % (PLAN_COMMIT, PLAN_PATH))
        self.assertTrue(all('/%s/' % COMMIT in url for url in served[1:]))
        self.assertEqual([(f['path'], f['sha256']) for f in receipt['files']],
                         [(f['path'], f['sha256']) for f in plan['files']])
        on_disk = {p.relative_to(self.out).as_posix(): sha256(p) for p in self.out.rglob('*') if p.is_file()}
        self.assertEqual(on_disk.pop('plan.json'), hashlib.sha256(self.text.encode()).hexdigest())
        on_disk.pop('fetch-receipt.json')
        self.assertEqual(on_disk, {f['path']: f['sha256'] for f in plan['files']})
        self.assertEqual(json.loads((self.out / 'fetch-receipt.json').read_text()), receipt)
        self.assertEqual(sha256(self.out / 'tools/run_in_pod.py'), sha256(OPS / 'run_in_pod.py'))

    def test_wrong_plan_hash(self):
        self.refused('expected SHA-256', plan_sha='0' * 64)

    def test_plan_for_another_commit(self):
        self.refused('sourceCommit', commit='12' * 20)

    def test_tampered_file(self):
        def read(path):
            data = self.read(path)
            return data + b'#' if path == 'ops/runpod-pqb-qualify/run_in_pod.py' else data
        self.refused('run_in_pod.py at %s has SHA-256' % COMMIT, read=read)

    def test_unsafe_duplicate_reserved_or_extra_paths(self):
        plan = json.loads(self.text)
        entry = dict(plan['files'][0])
        cases = {'../escape': 'unsafe path', '/abs/path': 'unsafe path', 'inputs/./x': 'unsafe path',
                 'fetch-receipt.json': 'reserved', plan['files'][0]['path']: 'sorted and unique',
                 'inputs': 'directory of another'}
        for path, message in cases.items():
            with self.subTest(path):
                changed = json.loads(self.text)
                changed['files'].append(dict(entry, path=path))
                changed['files'].sort(key=lambda f: f['path'])
                self.refused(message, text=json.dumps(changed))
        repo = json.loads(self.text)
        repo['files'][0]['repoPath'] = '../outside'
        self.refused('unsafe repository path', text=json.dumps(repo))
        other = json.loads(self.text)
        other['repository'] = 'someone/else'
        self.refused('repository', text=json.dumps(other))
        missing = json.loads(self.text)
        missing['files'] = [f for f in missing['files'] if f['path'] != 'tools/run_in_pod.py']
        self.refused('does not list', text=json.dumps(missing))

    def test_http_error_and_existing_out(self):
        def read(path):
            if path.endswith('round1.txt'):
                raise OSError('not found')
            return self.read(path)
        self.refused('HTTP 404', read=read)
        self.out.mkdir()
        with self.assertRaisesRegex(fetching.FetchError, 'exists'):
            self.fetch()
        self.assertEqual(list(self.out.iterdir()), [])

    def test_cli_exit_codes(self):
        argv = ['--commit', COMMIT, '--plan', PLAN_PATH, '--plan-commit', PLAN_COMMIT,
                '--plan-sha256', '0' * 64, str(self.out)]
        with redirect_stderr(io.StringIO()) as err:
            self.assertEqual(fetching.main(argv, fetcher=fake_fetcher(self.text, self.read)), 1)
        self.assertIn('fetch failed', err.getvalue())
        argv[argv.index('0' * 64)] = hashlib.sha256(self.text.encode()).hexdigest()
        with redirect_stdout(io.StringIO()) as printed:
            self.assertEqual(fetching.main(argv, fetcher=fake_fetcher(self.text, self.read)), 0)
        self.assertEqual(json.loads(printed.getvalue())['sourceCommit'], COMMIT)

    def test_bootstrap_one_liner_in_the_readme_checks_the_hash(self):
        readme = (OPS / 'README.md').read_text()
        line = next(ln for ln in readme.splitlines() if ln.startswith('python3 -I -c '))
        self.assertNotIn('assert', line)                           # survives -O / PYTHONOPTIMIZE
        self.assertIn('raw.githubusercontent.com/starknet-innovation/qsb-solver/', line)
        self.assertIn('ops/runpod-pqb-qualify/fetch_inputs.py', line)
        code = line[len("python3 -I -c '"):line.rindex("'")]
        good = (OPS / 'fetch_inputs.py').read_bytes()
        requested = []

        class Response(io.BytesIO):
            def __enter__(self):
                return self

            def __exit__(self, *exc):
                return False

        def run(body, digest, target):
            def urlopen(url, timeout):
                requested.append(url)
                return Response(body)
            import urllib.request
            saved, saved_argv = urllib.request.urlopen, sys.argv
            urllib.request.urlopen, sys.argv = urlopen, ['-c', COMMIT, digest, str(target)]
            try:
                exec(compile(code, '<readme bootstrap>', 'exec'), {})
            finally:
                urllib.request.urlopen, sys.argv = saved, saved_argv
        target = self.root / 'fetch_inputs.py'
        with self.assertRaisesRegex(SystemExit, 'hash mismatch'):
            run(good + b'#', sha256(OPS / 'fetch_inputs.py'), target)
        self.assertFalse(target.exists())
        run(good, sha256(OPS / 'fetch_inputs.py'), target)
        self.assertEqual(target.read_bytes(), good)
        self.assertEqual(requested[-1], fetching.raw_url(COMMIT, 'ops/runpod-pqb-qualify/fetch_inputs.py'))
        with self.assertRaises(FileExistsError):                   # never overwrites
            run(good, sha256(OPS / 'fetch_inputs.py'), target)


class CliTest(unittest.TestCase):
    def test_arguments_are_validated_before_the_marker(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'out'
            base = ['--inputs', tmp, '--fetch-receipt', tmp, '--plan-sha256', 'a' * 64, '--baseline', tmp,
                    '--baseline-sha256', 'b' * 64, '--deadline', '1794400000', '--image-ref', IMAGE,
                    '--source-commit', COMMIT, str(out)]
            for flag, bad in (('--deadline', '+3600'), ('--image-ref', 'ghcr.io/x:latest'),
                              ('--baseline-sha256', 'B' * 64), ('--cuda-arch', '90'),
                              ('--plan-sha256', 'a' * 63), ('--source-commit', 'AB' * 20)):
                argv = list(base)
                if flag in argv:
                    argv[argv.index(flag) + 1] = bad
                else:
                    argv[:0] = [flag, bad]
                with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                    pod.parse_args(argv)
            self.assertFalse(out.exists())


class ExportTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.out = self.root / 'result'
        (self.out / 'units/round0/work').mkdir(parents=True)
        (self.out / 'units/round0/work/compute.log').write_bytes(os.urandom(150_000))
        (self.out / 'result.json').write_text('{"status": "passed"}\n')
        (self.out / 'exit-code.txt').write_text('0\n')
        (self.out / 'SHA256SUMS').write_text(''.join(
            '%s  %s\n' % (sha256(p), p.relative_to(self.out).as_posix())
            for p in sorted(self.out.rglob('*')) if p.is_file()))

    def tearDown(self):
        self.temp.cleanup()

    def capture_all(self, chunk_bytes=48 * 1024):
        """Run the real CLI once per chunk, as one exec-pod call each."""
        def call(index):
            done = subprocess.run([sys.executable, str(OPS / 'export_chunks.py'), str(self.out), '--chunk-bytes',
                                   str(chunk_bytes), '--index', str(index)], capture_output=True, text=True, timeout=30)
            self.assertEqual(done.returncode, 0, done.stderr)
            return done.stdout
        first = call(0)
        header = json.loads(first.splitlines()[0].split(' ', 1)[1])
        for key in ('index', 'total', 'chunkSha256', 'archiveSha256'):
            self.assertIn(key, header)
        return [first] + [call(i) for i in range(1, header['total'])], header

    def test_round_trip(self):
        captures, header = self.capture_all()
        self.assertEqual(header['total'], 4)                       # random data does not compress
        self.assertTrue(all(len(c) < 70_000 for c in captures))    # well within one exec-pod output
        paths = []
        for i, text in enumerate(captures):
            paths.append(self.root / ('capture-%d.txt' % i))
            paths[-1].write_text('$ exec-pod ...\n' + text + 'exit 0\n')
        sha = (self.root / 'result.tar.gz.sha256').read_text().split()[0]
        with redirect_stdout(io.StringIO()) as printed:
            status = reassembly.main(['--out', str(self.root / 'local'), '--archive-sha256', sha] + [str(p) for p in paths])
        self.assertEqual(status, 0)
        self.assertEqual(json.loads(printed.getvalue())['files'], 3)
        self.assertEqual((self.root / 'local/units/round0/work/compute.log').read_bytes(),
                         (self.out / 'units/round0/work/compute.log').read_bytes())
        self.assertEqual(sha256(self.root / 'local.tar.gz'), sha)
        # The archive is created once: a later call reuses the same bytes, after re-hashing.
        again, _ = self.capture_all()
        self.assertEqual(again, captures)

    def test_archive_is_deterministic(self):
        twin = self.root / 'twin' / 'result'
        shutil.copytree(self.out, twin)
        os.utime(twin / 'result.json', (1, 1))
        a, b = io.BytesIO(), io.BytesIO()
        export.write_archive(self.out, a)
        export.write_archive(twin, b)
        self.assertEqual(a.getvalue(), b.getvalue())

    def test_corrupted_or_missing_chunk_fails(self):
        captures, header = self.capture_all()
        sha = header['archiveSha256']
        lines = captures[1].split('\n')
        lines[1] = ('B' if lines[1][0] != 'B' else 'C') + lines[1][1:]
        corrupted = [captures[0], '\n'.join(lines)] + captures[2:]
        for label, texts, message in (('corrupt', corrupted, 'does not match its SHA-256'),
                                      ('missing', captures[:2] + captures[3:], 'missing chunks [2]'),
                                      ('other-archive', captures, 'separately captured')):
            with self.subTest(label):
                expected = '0' * 64 if label == 'other-archive' else sha
                with self.assertRaisesRegex(reassembly.ReassemblyError, message.replace('[', r'\[').replace(']', r'\]')):
                    reassembly.reassemble(texts, self.root / label, expected)
                self.assertFalse((self.root / label).exists())
        with redirect_stderr(io.StringIO()):
            self.assertEqual(reassembly.main(['--out', str(self.root / 'cli')] + [str(self.write(captures[:3]))]), 1)

    def write(self, texts):
        path = self.root / 'partial-capture.txt'
        path.write_text(''.join(texts))
        return path

    def test_tampered_result_or_unfinished_run_is_not_exported(self):
        (self.out / 'result.json').write_text('{"status": "edited"}\n')
        with self.assertRaisesRegex(export.ExportError, 'differs from its SHA256SUMS'):
            export.chunk(self.out, 0)
        (self.out / 'exit-code.txt').unlink()
        with self.assertRaisesRegex(export.ExportError, 'not finished'):
            export.chunk(self.out, 0)
        self.assertFalse((self.root / 'result.tar.gz').exists())

    def test_extracted_files_must_match_the_result_sums(self):
        (self.out / 'SHA256SUMS').write_text((self.out / 'SHA256SUMS').read_text().replace(
            sha256(self.out / 'exit-code.txt'), '0' * 64))
        raw = io.BytesIO()
        export.write_archive(self.out, raw)                         # bypass the in-pod check deliberately
        data = raw.getvalue()
        digest = hashlib.sha256(data).hexdigest()
        header = dict(format=export.FORMAT, index=0, total=1, chunkBytes=len(data), offset=0, length=len(data),
                      chunkSha256=digest, archiveSha256=digest, archiveBytes=len(data))
        import base64
        text = 'QSB-CHUNK-BEGIN %s\n%s\nQSB-CHUNK-END %s\n' % (
            json.dumps(header), base64.b64encode(data).decode(), json.dumps(dict(index=0, chunkSha256=digest)))
        with self.assertRaisesRegex(reassembly.ReassemblyError, 'differ from SHA256SUMS'):
            reassembly.reassemble([text], self.root / 'local')


class ExecPodCaptureTest(unittest.TestCase):
    """Captures as the exec-pod MCP tool returns them, and as Claude Code saves large results."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.out = self.root / 'result'
        (self.out / 'units/round0').mkdir(parents=True)
        (self.out / 'units/round0/native.json.gz').write_bytes(os.urandom(120_000))
        (self.out / 'result.json').write_text('{"status": "passed"}\n')
        (self.out / 'exit-code.txt').write_text('0\n')
        (self.out / 'SHA256SUMS').write_text(''.join(
            '%s  %s\n' % (sha256(p), p.relative_to(self.out).as_posix())
            for p in sorted(self.out.rglob('*')) if p.is_file()))

    def tearDown(self):
        self.temp.cleanup()

    def stdouts(self, chunk_bytes):
        first = export.chunk(self.out, 0, chunk_bytes)
        total = json.loads(first.splitlines()[0].split(' ', 1)[1])['total']
        return [first] + [export.chunk(self.out, i, chunk_bytes) for i in range(1, total)]

    def test_exec_pod_json_and_saved_tool_result_reassemble(self):
        stdouts = self.stdouts(48 * 1024)
        sha = (self.root / 'result.tar.gz.sha256').read_text().split()[0]
        for form in ('exec-pod', 'saved'):
            with self.subTest(form):
                paths = []
                for i, stdout in enumerate(stdouts):
                    text = json.dumps(dict(durationMs=50, exitCode=0, stderr='', stdout=stdout, timedOut=False,
                                           truncated=False), indent=2)
                    if form == 'saved':
                        text = json.dumps({'text': text}, indent=2)
                    self.assertNotIn('\nQSB-CHUNK-END', text)        # escaped: invisible to a plain scan
                    paths.append(self.root / ('%s-%d.txt' % (form, i)))
                    paths[-1].write_text(text)
                with redirect_stdout(io.StringIO()) as printed:
                    status = reassembly.main(['--out', str(self.root / form), '--archive-sha256', sha]
                                             + [str(p) for p in paths])
                self.assertEqual(status, 0)
                self.assertEqual(json.loads(printed.getvalue())['files'], 3)
                self.assertEqual((self.root / form / 'units/round0/native.json.gz').read_bytes(),
                                 (self.out / 'units/round0/native.json.gz').read_bytes())
        # The decoded form still fails closed: a missing chunk and a corrupted one are refused.
        wrapped = [json.dumps(dict(stdout=s)) for s in stdouts]
        with self.assertRaisesRegex(reassembly.ReassemblyError, r'missing chunks \[1\]'):
            reassembly.reassemble(wrapped[:1] + wrapped[2:], self.root / 'missing', sha)
        lines = stdouts[1].split('\n')
        lines[1] = ('B' if lines[1][0] != 'B' else 'C') + lines[1][1:]
        with self.assertRaisesRegex(reassembly.ReassemblyError, 'does not match its SHA-256'):
            reassembly.reassemble(wrapped + [json.dumps(dict(stdout='\n'.join(lines)))], self.root / 'bad', sha)

    def test_largest_chunk_fits_the_exec_pod_stdout_cap(self):
        # exec-pod cuts stdout at 1 MiB; the largest allowed chunk must print less than that.
        (self.out / 'units/round0/native.json.gz').write_bytes(os.urandom(2 * export.MAX_CHUNK_BYTES))
        (self.out / 'SHA256SUMS').write_text(''.join(
            '%s  %s\n' % (sha256(p), p.relative_to(self.out).as_posix())
            for p in sorted(self.out.rglob('*')) if p.is_file() and p.name != 'SHA256SUMS'))
        text = export.chunk(self.out, 0, export.MAX_CHUNK_BYTES)
        self.assertLess(len(text.encode()), 1 << 20)
        with self.assertRaisesRegex(export.ExportError, 'chunk size'):
            export.chunk(self.out, 0, export.MAX_CHUNK_BYTES + 1)


if __name__ == '__main__':
    unittest.main()
