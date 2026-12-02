"""Replay a RunPod PQB qualification result through the pinned qsb-app CPU consumer.

The RunPod counterpart of scripts/check_pqb_final.py (AWS/A10G), which stays unchanged. It reads
the result archive that ops/runpod-pqb-qualify/export_chunks.py made of the run_in_pod.py output
directory (reassemble.py keeps it as RESULT.tar.gz), binds it to the reviewed inputs and the signed
build artifacts, and then runs the same qsb-app TypeScript check as the AWS version on the three
unit outputs.

    # 1. the HOLD proposal (no `target`: qsb-app's descriptor schema is strict)
    python3 scripts/check_pqb_runpod.py proposal --build-artifacts DIR --commit SOLVER_COMMIT OUT.json

    # 2. the replay, on a clean pinned qsb-app checkout; receipts go outside both checkouts
    python3 scripts/check_pqb_runpod.py check CONSUMER CONSUMER_COMMIT RESULT.tar.gz H \
        PROPOSAL.json OUTPUT --build-artifacts DIR --native-gate-checksums FILE --native-gate-commit A \
        --plan-sha256 P

What differs from the AWS archive, and how each AWS check is carried over:

- Layout. A tar.gz of the result directory, not a gzip JSON archive. The caller passes H, the
  archive SHA-256 the pod wrote to RESULT.tar.gz.sha256 and the operator captured separately; the
  files are read from the archive itself (regular files and directories only, safe relative
  paths), never from an extracted copy that could be edited and resealed. The SHA256SUMS member
  must list every other member with its hash. Units are under `units/`, not `unit/`.
- `stage.txt == 'all'` becomes the runner's own result.json: format, status `passed`, all five
  steps passed, nothing failed or not run, no test overrides, exit code 0, and units/result.json
  with the three stages in order.
- `runtime-identity-check.json` and `image.json`/`verify_runtime` need Docker on the host, which a
  pod does not have. In their place: the runner's `imageRef` equals the proposal's image; the
  runner's environment/binaries.json found that digest equal to the gate's oci-identity.json; the
  installed binding.json and build-receipt.json equal the build artifacts; every installed file
  hash equals the binding; reverify.json found the worker unchanged. The image config is bound
  to the build artifact only (`image-config.json` must hash to `configDigest`); the pulled bytes
  are not observable inside a pod, as the plan's deviations table says.
- The GPU comes from the run's receipts, never a constant: the runner's `cudaArchitecture` and
  environment/identity.json `expectedDevice`, which must agree with the one GPU in
  environment/gpu.csv (name and compute capability) and with the build's architecture. Every
  native small case and unit must report that device.
- `workerTimeoutSeconds` must equal `TIMEOUT_SECONDS` of the worker committed at the solver
  commit (840 at the time of writing), and each unit's jobSeconds must stay under it.
- The gate commit must be the runner's source commit. The retained fetch plan must hash to P, the
  committed plan's SHA-256 recorded at staging, map tools/run_in_pod.py to its canonical source,
  list the reviewed gate SHA256SUMS and match every file at that commit.
- The standalone gate, every unit request and every unit response are bound to the fixed plan: the
  recorded GPU, the stage, the largest attempt, its work range and the committed contract hash.
- A result marked as a dry run (DRY-RUN-RELABELLED.txt or a `DRY RUN` evidenceKind) keeps that
  label in the receipt, which then never reads as native evidence.

No registry write, enrollment or deployment. Results are never rewritten to another identity.
"""
import argparse
import base64
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
from pqb_descriptor import (PQB_GENERATOR_COMMIT, ROOT, contract_hash, cuda_architecture, expected_flags,
                            sha, source)
from check_pqb_final import STAGES, TS, reviewed_gate, unique

RUNNER_FORMAT = 'qsb-pqb-runpod-qualification-v1'          # run_in_pod.FORMAT
RUNNER_STEPS = ('environment', 'gate', 'units', 'comparison', 'reverify')
NATIVE_DEVICES = {'86': 'A10G', '89': 'RTX 4090'}           # run_in_pod / run_full_unit NATIVE_DEVICES
# The exact model each architecture is qualified on. NATIVE_DEVICES is a substring the runner uses;
# here the full name must match, so e.g. an `RTX 4090 D` is not credited as the planned RTX 4090.
GPU_MODELS = {'86': 'NVIDIA A10G', '89': 'NVIDIA GeForce RTX 4090'}
BASELINE = 'inputs/baseline/grind'
HARNESS_DEPENDENCIES = ('scripts/check_pqb_final.py', 'scripts/pqb_descriptor.py')
CONSUMER_TIMEOUT_SECONDS = 120
GATE_CASES = 14
REGISTRY = 'ghcr.io/starknet-innovation/qsb-solver@'
BUILD_FILES = ('oci-identity.json', 'image-config.json', 'binding.json', 'build-receipt.json')
CONTROLLER = 'tools/run_in_pod.py'
CONTROLLER_SOURCE = 'ops/runpod-pqb-qualify/run_in_pod.py'
GATE_SUMS = 'inputs/gate/SHA256SUMS'
DRY_RUN_MARKER = 'DRY-RUN-RELABELLED.txt'
STDERR_SECTION = '\n--- stderr ---\n'                  # run_in_pod appends nvidia-smi stderr after this


def safe_relative(name):
    parts = PurePosixPath(name).parts
    if not parts or PurePosixPath(name).is_absolute() or any(p in ('', '.', '..') for p in parts) \
            or '\\' in name:
        raise ValueError('Unsafe result path: ' + name)
    return name


def read_result_archive(raw, archive_sha256):
    """Every file of the result archive, bound to the independently captured archive hash H."""
    if sha(raw) != archive_sha256:
        raise ValueError('Result archive differs from the independently captured hash')
    files = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:gz') as tar:
        for member in tar.getmembers():
            name = safe_relative(member.name)
            if name in files or not (member.isfile() or member.isdir()):
                raise ValueError('Unsafe result archive member: ' + name)
            if member.isfile():
                with tar.extractfile(member) as stream:
                    files[name] = stream.read()
    if 'SHA256SUMS' not in files:
        raise ValueError('Result archive has no SHA256SUMS')
    listed = {}
    for line in files['SHA256SUMS'].decode().splitlines():
        digest, _, name = line.partition('  ')
        if not re.fullmatch('[a-f0-9]{64}', digest) or name in listed or name == 'SHA256SUMS':
            raise ValueError('Invalid result SHA256SUMS')
        listed[safe_relative(name)] = digest
    actual = set(files) - {'SHA256SUMS'}
    if actual != set(listed):
        raise ValueError('Result inventory differs from SHA256SUMS: missing %s, unlisted %s'
                         % (sorted(set(listed) - actual)[:5], sorted(actual - set(listed))[:5]))
    for name, digest in listed.items():
        if sha(files[name]) != digest:
            raise ValueError('Result file hash mismatch: ' + name)
    return {name: files[name] for name in [*listed, 'SHA256SUMS']}


def text(files, name):
    if name not in files:
        raise ValueError('Missing result file: ' + name)
    return files[name].decode()


def read(files, name):
    return json.loads(text(files, name), object_pairs_hook=unique)


def native_device(files, build):
    """The GPU this run was qualified on, from its own receipts, checked against the build."""
    result = read(files, 'result.json')
    identity = read(files, 'environment/identity.json')
    arch = result.get('cudaArchitecture')
    if arch not in NATIVE_DEVICES or identity.get('cudaArchitecture') != arch \
            or identity.get('expectedDevice') != NATIVE_DEVICES[arch]:
        raise ValueError('Runner architecture/device receipts disagree')
    if build['receipt'].get('cudaArchitecture') != arch or build['binding'].get('cudaArchitecture') != arch:
        raise ValueError('Run architecture differs from the build')
    csv = text(files, 'environment/gpu.csv').split(STDERR_SECTION, 1)[0]
    rows = [ln for ln in csv.splitlines()[1:] if ln.strip()]
    if len(rows) != 1:
        raise ValueError('Expected exactly one recorded GPU')
    gpu = [c.strip() for c in rows[0].split(',')]
    device = identity['expectedDevice']
    if len(gpu) != 6 or gpu[3].replace('.', '') != arch or gpu[0] != GPU_MODELS[arch]:
        raise ValueError('Recorded GPU %r (compute capability %s) is not the expected %s'
                         % (gpu[0], gpu[3] if len(gpu) > 3 else '?', device))
    return dict(cudaArchitecture=arch, device=device, gpuName=gpu[0], gpuUuid=gpu[1], driver=gpu[2])


def worker_timeout(commit):
    found = re.findall(rb'^TIMEOUT_SECONDS = (\d+)\b', source(commit, 'worker/pqb/pqb_handler.py'), re.M)
    if len(found) != 1:
        raise ValueError('Committed worker timeout not found')
    return int(found[0])


def runner_receipts(files, solver, build, gate, gate_commit, plan_sha256, gpu):
    """The checks that replace the AWS stage.txt, runtime-identity-check.json and image.json."""
    result = read(files, 'result.json')
    steps = result.get('steps') or []
    if result.get('format') != RUNNER_FORMAT or result.get('status') != 'passed' \
            or [s.get('name') for s in steps] != list(RUNNER_STEPS) \
            or any(s.get('status') != 'passed' for s in steps) \
            or result.get('failedSteps') != [] or result.get('notRun') != [] or 'testOverrides' in result \
            or text(files, 'exit-code.txt').strip() != '0':
        raise ValueError('Runner qualification did not succeed')
    if result.get('imageRef') != solver['image']:
        raise ValueError('Runner image reference differs from the proposal')
    if result.get('sourceCommit') != gate_commit:
        raise ValueError('Runner source commit differs from the reviewed gate commit')
    # The fetched tree: plan at the gate commit, runner bytes, reviewed gate inventory.
    plan_raw = files.get('environment/fetch-plan.json')
    if plan_raw is None or sha(plan_raw) != plan_sha256 or result['source'].get('planSha256') != plan_sha256 \
            or result['source'].get('expectedPlanSha256') != result['source'].get('planSha256'):
        raise ValueError('Retained fetch plan differs from the runner receipt')
    plan = json.loads(plan_raw, object_pairs_hook=unique)
    planned = {f['path']: f for f in plan.get('files') or []}
    if plan.get('sourceCommit') != gate_commit or len(planned) != len(plan.get('files') or []):
        raise ValueError('Fetch plan is not for the reviewed gate commit')
    for path, row in planned.items():
        if sha(source(gate_commit, row['repoPath'])) != row['sha256']:
            raise ValueError('Fetch plan differs from the reviewed commit: ' + path)
    if planned.get(CONTROLLER, {}).get('repoPath') != CONTROLLER_SOURCE:
        raise ValueError('Fetch plan does not map the controller to ' + CONTROLLER_SOURCE)
    if planned.get(GATE_SUMS, {}).get('sha256') != gate['sha256']:
        raise ValueError('Fetched gate SHA256SUMS differs from the reviewed gate')
    if result['source'].get('controllerSha256') != planned[CONTROLLER]['sha256'] \
            or planned[CONTROLLER]['sha256'] != sha(source(gate_commit, CONTROLLER_SOURCE)):
        raise ValueError('Runner bytes differ from the planned controller')
    for label in ('before', 'after'):
        fetched = read(files, 'fetched-%s.json' % label)
        if fetched.get('status') != 'passed' or fetched.get('sourceCommit') != gate_commit \
                or fetched.get('files') != len(planned):
            raise ValueError('Fetched tree check failed: ' + label)
    # Image and installed files (the in-pod replacement for docker inspect).
    binaries = read(files, 'environment/binaries.json')
    if binaries.get('imageDigestMatchesGateIdentity') is not True \
            or binaries.get('gateImageDigest') != build['identity']['imageDigest'] \
            or binaries.get('imageRef') != solver['image'] \
            or binaries.get('candidateSha256') != build['binding']['files']['grind']:
        raise ValueError('Runner image/binary identity differs from the build')
    if read(files, 'environment/binding.json') != build['binding'] \
            or read(files, 'environment/build-receipt.json') != build['receipt']:
        raise ValueError('Installed binding/build receipt differs from the build artifacts')
    installed = read(files, 'environment/worker-files.json')
    if any(installed.get(name) != digest for name, digest in build['binding']['files'].items()):
        raise ValueError('Installed worker files differ from the binding')
    baseline = planned.get(BASELINE, {}).get('sha256')
    if not baseline or binaries.get('baselineSha256') != baseline \
            or (result.get('baseline') or {}).get('expectedSha256') != baseline:
        raise ValueError('Comparison baseline differs from the reviewed plan')
    reverify = read(files, 'reverify.json')
    if reverify.get('workerUnchanged') is not True or reverify.get('baselineUnchanged') is not True:
        raise ValueError('Worker or baseline changed during the run')
    gate_result = read(files, 'gate/result.json')
    rows = gate_result.get('correctness') or []
    if gate_result.get('status') != 'passed' or gate_result.get('correctnessPassed') is not True \
            or gate_result.get('nativeDevice') is not True or len(rows) != GATE_CASES \
            or (gate_result.get('device') or {}).get('device') != gpu['gpuName'] \
            or not all(r.get('pass') for r in rows):
        raise ValueError('Standalone native gate did not pass')
    return result


def verify_small_cases(files, prefix, row, gate, binary_sha, device):
    """check_pqb_final.verify_small_cases with the device taken from the run, not 'A10G'.

    device is the full GPU model recorded in gpu.csv; each case must report exactly that model."""
    if row['gateSha256'] != gate['sha256']:
        raise ValueError('Native gate checksum differs from reviewed gate')
    cases = gate['expected']['cases']
    if len(row['correctness']) != len(cases):
        raise ValueError('Native independent small cases incomplete')
    required = {f'small-cases/{i:02d}/{name}' for i in range(len(cases)) for name in
                ('P.txt', 'invocation.json', 'stdout.txt', 'stderr.txt', 'hits.txt')}
    actual = {p[len(prefix):] for p in files if p.startswith(prefix + 'small-cases/')}
    if actual != required:
        raise ValueError('Native small-case invocation inventory differs')
    for i, (case, reported) in enumerate(zip(cases, row['correctness'])):
        base = prefix + f'small-cases/{i:02d}/'
        invocation = read(files, base + 'invocation.json')
        if json.dumps(invocation, sort_keys=True) != json.dumps(
                dict(args=case['args'], env=case['env'], binarySha256=binary_sha), sort_keys=True):
            raise ValueError('Native small-case invocation differs: ' + case['label'])
        problem = gate['fixtures'][case['problem']]
        if case['problem'] != 'pin-planted.txt':
            problem = problem.replace(b'gate_bits 12\n', f"gate_bits {case['gateBits']}\n".encode())
        if files[base + 'P.txt'] != problem:
            raise ValueError('Native small-case problem differs: ' + case['label'])
        hits = sorted(line for line in text(files, base + 'hits.txt').splitlines() if line)
        if hits != case['hits'] or len(set(hits)) != len(hits):
            raise ValueError('Native small-case hits differ: ' + case['label'])
        stdout = text(files, base + 'stdout.txt').splitlines()
        reports = [json.loads(line[7:], object_pairs_hook=unique) for line in stdout if line.startswith('@range ')]
        setups = [json.loads(line[7:], object_pairs_hook=unique) for line in stdout if line.startswith('@setup ')]
        if len(reports) != 1 or len(setups) != 1 or setups[0].get('device') != device:
            raise ValueError('Native small-case completion/device differs: ' + case['label'])
        report = reports[0]
        args = {str(case['args'][i]): int(case['args'][i + 1]) for i in range(0, len(case['args']), 2)}
        want = {'der_filter': args.get('--der-filter', 0), 'complete': True, 'zblocks': case['zblocks'],
                'expected': case['zblocks'], 'gate_hits': case['gateHits'],
                'exact_zblocks': case['exactZblocks'], 'hits': len(hits)}
        if '--pin-seq' in args:
            want.update(kind='pin', seq=args['--pin-seq'], seq_count=args.get('--pin-seq-count', 1),
                        lt_start=args.get('--pin-lt-start', 500000000),
                        lt_count=args.get('--pin-lt-count', 1200000000))
        else:
            want.update(kind='round', prefix_start=args['--prefix-start'], prefix_count=args['--prefix-count'])
        if any(type(report.get(k)) != type(v) or report.get(k) != v for k, v in want.items()):
            raise ValueError('Native small-case range/accounting differs: ' + case['label'])
        wanted = dict(label=case['label'], zblocks=case['zblocks'], expectedHits=len(hits),
                      hits=len(hits), report=report, **{'pass': True})
        if json.dumps(reported, sort_keys=True) != json.dumps(wanted, sort_keys=True):
            raise ValueError('Native correctness row differs: ' + case['label'])


def native_rows(files, solver, build, gate, gate_commit, plan_sha256):
    """check_pqb_final.native_rows for the RunPod result directory."""
    if gate is None:
        raise ValueError('An independently reviewed native gate is required')
    if solver['kernelCommit'] != solver['solverCommit']:
        raise ValueError('Proposal kernelCommit differs from its solver commit')
    gpu = native_device(files, build)
    runner_receipts(files, solver, build, gate, gate_commit, plan_sha256, gpu)
    all_units = read(files, 'units/result.json')
    if all_units.get('status') != 'passed' or [r['stage'] for r in all_units['stages']] != list(STAGES):
        raise ValueError('Incomplete native stages')
    commit = solver['solverCommit']
    contract = source(commit, 'contracts/pqb-ranked-v2.json')
    ranges_raw = source(commit, 'worker/pqb/pqb_ranges.py')
    if contract_hash(contract, ranges_raw) != solver['searchContract']:
        raise ValueError('Descriptor differs from committed contract')
    ranges = {}
    exec(compile(ranges_raw, 'committed-pqb-ranges.py', 'exec'), ranges)
    timeout = worker_timeout(commit)
    rows = []
    for stage, summary in zip(STAGES, all_units['stages']):
        prefix = 'units/' + stage + '/'
        if summary['status'] != 'passed' or summary['resultPath'] != stage + '/result.json' \
                or sha(files[prefix + 'result.json']) != summary['resultSha256']:
            raise ValueError('Native stage summary differs')
        row = read(files, prefix + 'result.json')
        if row['status'] != 'passed' or row['stage'] != stage or row['workerTimeoutSeconds'] != timeout \
                or row['contractSha256'] != solver['searchContract'] \
                or row['binding'] != build['binding'] or row['buildReceipt'] != build['receipt'] \
                or row['image'] != build['identity'] \
                or solver['image'].split('@')[1] != row['image']['imageDigest']:
            raise ValueError('Native artifact identity differs')
        for name, digest in row['files'].items():
            if sha(files[prefix + name]) != digest:
                raise ValueError('Native retained file hash mismatch: ' + name)
        actual = {name[len(prefix):] for name in files if name.startswith(prefix)
                  and Path(name).name != 'result.json'}
        if actual != set(row['files']):
            raise ValueError('Native retained inventory differs')
        for name in ('pqb_handler.py', 'pqb_ranges.py'):
            if row['binding']['files'][name] != sha(source(commit, 'worker/pqb/' + name)):
                raise ValueError('Installed worker Python differs from committed source')
        if row['binding']['files']['grind'] != row['buildReceipt']['binarySha256']:
            raise ValueError('Native binary binding differs')
        verify_small_cases(files, prefix, row, gate, build['binding']['files']['grind'], gpu['gpuName'])
        unit = row['unit']
        attempt = max(range(1 if stage == 'pinning' else ranges['unit_count'](stage)),
                      key=lambda a: ranges['work_range'](stage, a)['count'])
        if not unit['pass'] or not unit['nativeDevice'] or not unit['gateCountSanity'] \
                or unit['jobSeconds'] >= timeout or unit['attempt'] != attempt \
                or unit['workRange'] != ranges['work_range'](stage, attempt) \
                or len(unit['device']) != 1 or unit['device'][0].get('device') != gpu['gpuName']:
            raise ValueError('Largest native unit did not meet the fixed plan')
        response = read(files, prefix + 'worker-result.json')
        request = read(files, prefix + 'request.json')['input']
        if response.get('kernelCommit') != solver['kernelCommit'] or request.get('kernelCommit') != solver['kernelCommit']:
            raise ValueError('Unit kernelCommit differs from the candidate: ' + stage)
        # Bind the response to the fixed plan, not only to its own copy in unit.json: qsb-app derives
        # the expected job from the response, so a self-consistent other unit must not pass.
        planned_range = ranges['work_range'](stage, attempt)
        if response.get('stage') != stage or response.get('attempt') != attempt \
                or response.get('workRange') != planned_range \
                or response.get('manifestHash') != solver['searchContract'] \
                or request.get('manifestHash') != solver['searchContract'] \
                or response.get('searchVersion') != solver['searchVersion'] \
                or request.get('searchVersion') != solver['searchVersion'] \
                or request.get('protocol') != solver['protocol']:
            raise ValueError('Unit request/response differ from the fixed plan: ' + stage)
        fixture = 'pin' if stage == 'pinning' else stage
        problem = source(commit, 'research/pqb-ranked/tests/fixtures/' + fixture + '.txt').replace(
            b'gate_bits 12\n', b'gate_bits 24\n')
        if response != unit['workerResult'] or response['status'] != 'completed' \
                or request['stage'] != stage or request['attempt'] != attempt \
                or request['problemSha256'] != sha(problem) \
                or base64.b64decode(request['problemBase64'], validate=True) != problem \
                or files[prefix + 'work/P.txt'] != problem:
            raise ValueError('Native request/result/problem differ')
        packet = source(commit, 'research/pqb-ranked/tests/fixtures/' + fixture + '.packet.json').decode()
        rows.append(dict(stage=stage, response=response, packet=packet, problem=problem.decode(),
                         jobSeconds=unit['jobSeconds'], workerSeconds=unit['workerSeconds']))
    return rows, gpu


def load_build(artifacts):
    """The build artifacts a proposal and a replay are bound to; image-config.json hashes to configDigest."""
    artifacts = Path(artifacts)
    sums = {}
    for line in (artifacts / 'SHA256SUMS').read_text().splitlines():
        digest, _, name = line.partition('  ')
        if not re.fullmatch('[a-f0-9]{64}', digest) or name in sums:
            raise ValueError('Invalid build SHA256SUMS')
        sums[name] = digest
    for name in BUILD_FILES:
        if name not in sums or sha((artifacts / name).read_bytes()) != sums[name]:
            raise ValueError('Build artifact differs from its SHA256SUMS: ' + name)
    build = {key: json.loads((artifacts / name).read_bytes(), object_pairs_hook=unique) for key, name in (
        ('identity', 'oci-identity.json'), ('config', 'image-config.json'),
        ('binding', 'binding.json'), ('receipt', 'build-receipt.json'))}
    if 'sha256:' + sha((artifacts / 'image-config.json').read_bytes()) != build['identity'].get('configDigest'):
        raise ValueError('image-config.json differs from the build configDigest')
    build['assetHashes'] = {name: sums[name] for name in ('binding.json', 'oci-identity.json')}
    build['sumsSha256'] = sha((artifacts / 'SHA256SUMS').read_bytes())
    return build


def build_proposal(artifacts, commit, cuda_arch='89'):
    """A HOLD proposal for the RunPod candidate. qsb-app's schema is strict: no `target` anywhere."""
    cuda_arch = cuda_architecture(cuda_arch)
    if not re.fullmatch('[a-f0-9]{40}', commit or ''):
        raise ValueError('An exact solver commit is required')
    build = load_build(artifacts)
    identity, binding, receipt = build['identity'], build['binding'], build['receipt']
    digest = identity.get('imageDigest', '')
    if not re.fullmatch('sha256:[0-9a-f]{64}', digest) or identity.get('status') != 'HOLD':
        raise ValueError('Invalid build image identity')
    recorded = Path(artifacts) / 'source-commit'
    if recorded.exists() and recorded.read_text().strip() != commit:
        raise ValueError('Build artifact source commit differs')
    if binding.get('format') != 'qsb-pqb-candidate-v1' or binding.get('status') != 'HOLD' \
            or binding.get('solverCommit') != commit or binding.get('cudaArchitecture') != cuda_arch \
            or set(binding.get('files', {})) != {'grind', 'pqb_handler.py', 'pqb_ranges.py'}:
        raise ValueError('Build binding differs from the candidate commit/architecture')
    lock_raw = source(commit, 'research/pqb-ranked/source-lock.json')
    if receipt.get('format') != 'qsb-pqb-build-receipt-v1' or receipt.get('status') != 'HOLD' \
            or receipt.get('binarySha256') != binding['files']['grind'] \
            or receipt.get('cudaArchitecture') != cuda_arch or receipt.get('flags') != expected_flags(cuda_arch) \
            or receipt.get('sourceLockSha256') != sha(lock_raw):
        raise ValueError('Build receipt differs from the candidate source/binary')
    for name in ('pqb_handler.py', 'pqb_ranges.py'):
        if sha(source(commit, 'worker/pqb/' + name)) != binding['files'][name]:
            raise ValueError('Installed Python source differs: ' + name)
    contract = contract_hash(source(commit, 'contracts/pqb-ranked-v2.json'),
                             source(commit, 'worker/pqb/pqb_ranges.py'))
    solver = dict(schemaVersion=3, id='pqb-ranked-v2-' + commit[:12] + '-' + digest[7:19],
                  protocol='pqb-v1', generatorCommit=PQB_GENERATOR_COMMIT, searchVersion='pqb-ranked-v2',
                  searchContract=contract, solverRepository='https://github.com/starknet-innovation/qsb-solver',
                  solverCommit=commit, kernelCommit=commit, image=REGISTRY + digest)
    return dict(format='qsb-pqb-final-descriptor-proposal-v1', status='HOLD', solver=solver,
                cudaArchitecture=cuda_arch, binarySha256=binding['files']['grind'],
                buildArtifactsSha256Sums=build['sumsSha256'],
                imageReferenceStatus='validation-only', publicationVerified=False,
                enrollmentApproved=False, qualification='pending')


def is_dry_run(files):
    kind = str(read(files, 'result.json').get('evidenceKind', ''))
    return DRY_RUN_MARKER in files or kind.startswith('DRY RUN')


def verify_proposal(proposal, artifacts):
    """The whole proposal, not only its solver, must be the one these build artifacts produce."""
    if proposal != build_proposal(artifacts, proposal['solver']['solverCommit'], proposal.get('cudaArchitecture')):
        raise ValueError('Proposal differs from the one these build artifacts produce')


def check(app, commit, archive, archive_sha256, proposal_path, out, artifacts, gate_checksums, gate_commit,
          plan_sha256):
    app, out, archive = app.resolve(), out.resolve(), Path(archive).resolve()
    if out.is_relative_to(ROOT) or out.is_relative_to(app):
        raise ValueError('Keep working receipts outside both checkouts')
    extracted = archive.with_name(archive.name.removesuffix('.tar.gz'))
    if out == archive or archive.is_relative_to(out) or out.is_relative_to(extracted):
        raise ValueError('Keep working receipts outside the retained result')
    def git(*args):
        return subprocess.check_output(['git', '-C', str(app), *args], text=True).strip()
    if git('rev-parse', 'HEAD') != commit or git('status', '--porcelain'):
        raise ValueError('Consumer must be clean and pinned')
    proposal = json.loads(proposal_path.read_bytes())
    solver = proposal['solver']
    if solver['solverCommit'] != solver['kernelCommit'] or proposal['status'] != 'HOLD' \
            or 'target' in solver or 'target' in proposal:
        raise ValueError('Unexpected descriptor/source')
    if (app / 'contracts/pqb-ranked-v2.json').read_bytes() != source(solver['solverCommit'], 'contracts/pqb-ranked-v2.json'):
        raise ValueError('Consumer contract differs')
    build = load_build(artifacts)
    if REGISTRY + build['identity']['imageDigest'] != solver['image'] \
            or build['binding']['solverCommit'] != solver['solverCommit']:
        raise ValueError('Descriptor differs from build artifact')
    verify_proposal(proposal, artifacts)
    gate = reviewed_gate(gate_checksums.read_bytes(), gate_commit, solver, build)
    files = read_result_archive(archive.read_bytes(), archive_sha256)
    rows, gpu = native_rows(files, solver, build, gate, gate_commit, plan_sha256)
    dry_run = is_dry_run(files)
    out.mkdir(parents=True, exist_ok=False)
    (out / 'check.mts').write_text(TS)
    (out / 'input.json').write_text(json.dumps(dict(proposal=proposal, rows=rows)))
    try:
        result = subprocess.run([str(app / 'node_modules/.bin/tsx'), str(out / 'check.mts'), str(app),
                                 str(out / 'input.json')], cwd=app, env={**os.environ, 'QSB_NETWORK': 'mainnet'},
                                capture_output=True, text=True, timeout=CONSUMER_TIMEOUT_SECONDS)
    except subprocess.TimeoutExpired as error:
        def captured(value):
            return value.decode(errors='replace') if isinstance(value, bytes) else (value or '')
        result = subprocess.CompletedProcess(error.cmd, 124, captured(error.stdout),
                                             captured(error.stderr) + '\nTimed out after %d s\n'
                                             % CONSUMER_TIMEOUT_SECONDS)
    (out / 'stdout').write_text(result.stdout); (out / 'stderr').write_text(result.stderr)
    runner = read(files, 'result.json')
    receipt = dict(format='qsb-pqb-runpod-consumer-v1', status='failed', consumerCommit=commit,
                   consumerTree=git('rev-parse', 'HEAD^{tree}'), resultArchiveSha256=archive_sha256,
                   resultSha256SumsSha256=sha(files['SHA256SUMS']), fetchPlanSha256=plan_sha256,
                   proposalSha256=sha(proposal_path.read_bytes()), harnessSha256=sha(Path(__file__).read_bytes()),
                   harnessDependencySha256={path: sha((ROOT / path).read_bytes()) for path in HARNESS_DEPENDENCIES},
                   typescriptSha256=sha(TS.encode()), nativeGateSha256=gate['sha256'], nativeGateCommit=gate['commit'],
                   runnerSourceCommit=runner['sourceCommit'], runnerControllerSha256=runner['source']['controllerSha256'],
                   imageRef=runner['imageRef'], gpu=gpu, dryRun=dry_run,
                   runnerEvidenceKind=runner.get('evidenceKind'),
                   buildMetadataSha256={name: sha((artifacts / name).read_bytes()) for name in ('SHA256SUMS',) + BUILD_FILES},
                   consumerLockSha256=sha((app / 'package-lock.json').read_bytes()),
                   runtimeLimits=['Image config bound to the build artifact only; a pod cannot inspect the pulled image',
                                  'Image reference checked by the runner against the gate identity, not by docker inspect'])
    if result.returncode == 0:
        receipt.update(json.loads(result.stdout))
    else:
        receipt['error'] = result.stderr
    if dry_run:   # never let the TypeScript scope label a relabelled fixture as native evidence
        receipt.update(scope='DRY RUN: relabelled outputs through the replay checks; not native evidence',
                       consumerScope=receipt.get('scope'))
    (out / 'result.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))
    return result.returncode


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    q = sub.add_parser('proposal', help='write the HOLD proposal from the build artifacts')
    q.add_argument('--build-artifacts', type=Path, required=True)
    q.add_argument('--commit', required=True, help='solver commit = kernel commit of the candidate')
    q.add_argument('--cuda-arch', choices=('86', '89'), default='89')
    q.add_argument('output', type=Path)
    c = sub.add_parser('check', help='verify a RunPod result directory and replay it through qsb-app')
    c.add_argument('consumer', type=Path); c.add_argument('commit')
    c.add_argument('archive', type=Path, help='the reassembled result archive, e.g. $CAP/result.tar.gz')
    c.add_argument('archive_sha256', help='H: the archive SHA-256 captured separately from the pod')
    c.add_argument('proposal', type=Path); c.add_argument('output', type=Path)
    c.add_argument('--build-artifacts', type=Path, required=True,
                   help='Exact independently attestation-verified build artifact directory, with image-config.json')
    c.add_argument('--native-gate-checksums', type=Path, required=True,
                   help='Reviewed gate SHA256SUMS at the gate commit, not a checksum from the result')
    c.add_argument('--native-gate-commit', required=True, help='Exact reviewed inputs commit (the runner source commit)')
    c.add_argument('--plan-sha256', required=True, help='P: SHA-256 of the committed fetch plan, recorded at staging')
    a = p.parse_args(argv)
    if a.command == 'proposal':
        proposal = build_proposal(a.build_artifacts, a.commit, a.cuda_arch)
        if a.output.exists():
            raise SystemExit('Refusing to overwrite ' + str(a.output))
        a.output.write_text(json.dumps(proposal, indent=1) + '\n')
        print(json.dumps(proposal, indent=1))
        return 0
    return check(a.consumer, a.commit, a.archive, a.archive_sha256, a.proposal, a.output, a.build_artifacts,
                 a.native_gate_checksums, a.native_gate_commit, a.plan_sha256)


if __name__ == '__main__':
    raise SystemExit(main())
