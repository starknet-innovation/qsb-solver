"""Build a RunPod-layout result directory from the 18 November A10G archive, relabelled. DRY RUN ONLY.

It exercises scripts/check_pqb_runpod.py before any paid run. The output is never evidence of an
sm89 run: the unit outputs are the 18 November A10G outputs with the kernel commit, device name,
binary hash and image identity rewritten to the sm89 candidate, the 14th gate case (round0-gap21,
absent on 18 November) is synthesized from expected.json, and the runner receipts are written
here, not by run_in_pod.py. Every directory carries DRY-RUN-RELABELLED.txt saying so.
"""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'ops/runpod-pqb-qualify'))
from export_chunks import write_archive  # noqa: E402  the pod's own reproducible tar.gz
ARCHIVE = ROOT / 'docs/pqb/evidence/adoption-2026-11-18/virginia/native.json.gz'
QUALIFIED = ROOT / 'docs/pqb/evidence/sm89-phase1-2026-12-02/qualified'
INPUTS_COMMIT = '3d053a493e4b545fbdef074ead2fa880ea5efa18'      # commit A, tag evidence/pqb-sm89-inputs-3d053a4
PLAN_COMMIT = '1d98edb0e856ca5d3d2e2ef964f775ffb7839b71'        # commit B, tag evidence/pqb-sm89-plan-1d98edb
PLAN_SHA256 = '51628f85837cd3b4ff144c5174b5c64f48d8e09d62c58cf96fe8b3e3a0fa4eb1'  # P, recorded at staging
RUN_DIR = 'ops/runpod-pqb-qualify/runs/2026-12-02-sm89/'
SM89_COMMIT = 'e62f9fb9b813031e5fac78ae82195e234cc3ba90'
OLD_COMMIT = '80d306ec74b0c5f5a8bd95a2c94ab047bafd2a28'
OLD_GRIND = 'c41083a84dd82e9b93778bbc77e6e2c133dd90a0e1327dad239ac14d2b254e07'
OLD_DEVICE, NEW_DEVICE = 'NVIDIA A10G', 'NVIDIA GeForce RTX 4090'
STAGES = ('pinning', 'round0', 'round1')
NOTICE = ('DRY RUN. Relabelled 18 November 2026 A10G outputs (docs/pqb/evidence/adoption-2026-11-18/'
          'virginia/native.json.gz) in the RunPod runner layout, made by tests/pqb_runpod_fixture.py. '
          'Not native sm89 evidence; no RunPod pod ran.\n')


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def git_show(commit, path):
    return subprocess.check_output(['git', '-C', str(ROOT), 'show', commit + ':' + path])


def dump(value):
    return (json.dumps(value, indent=1, sort_keys=True) + '\n').encode()


def build_artifacts():
    return {name: json.loads((QUALIFIED / name).read_bytes())
            for name in ('binding.json', 'build-receipt.json', 'oci-identity.json')}


def synthesized_case(case):
    """Native-shaped outputs for a gate case absent on 18 November, from expected.json alone."""
    args = {str(case['args'][i]): case['args'][i + 1] for i in range(0, len(case['args']), 2)}
    report = dict(kind='round', prefix_start=args['--prefix-start'], prefix_count=args['--prefix-count'],
                  zblocks=case['zblocks'], expected=case['zblocks'], hits=len(case['hits']),
                  der_filter=args.get('--der-filter', 0), gate_hits=case['gateHits'],
                  exact_zblocks=case['exactZblocks'], complete=True)
    stdout = '@setup %s\n@range %s\n@done %s\n' % (
        json.dumps(dict(device=NEW_DEVICE, kernel='ec_menu', synthesized=True)), json.dumps(report),
        json.dumps(dict(zblocks=case['zblocks'])))
    return stdout, ''.join(h + '\n' for h in case['hits']), report


def available():
    """True when the pinned evidence commits are in this clone (a shallow checkout lacks them)."""
    return all(subprocess.run(['git', '-C', str(ROOT), 'cat-file', '-e', c + '^{commit}'],
                              capture_output=True).returncode == 0
               for c in (INPUTS_COMMIT, PLAN_COMMIT, SM89_COMMIT))


def archive_of(out):
    """Seal OUTDIR as the pod does: OUTDIR.tar.gz (export_chunks.write_archive). Returns (path, H)."""
    out = Path(out)
    path = out.with_name(out.name + '.tar.gz')
    with open(path, 'wb') as stream:
        write_archive(out, stream)
    return path, sha(path.read_bytes())


def relabel(out, kernel_commit=SM89_COMMIT):
    """Write the relabelled RunPod result directory and its archive; return (archive path, H)."""
    out = Path(out)
    out.mkdir()
    old = json.loads(gzip.decompress(ARCHIVE.read_bytes()))
    build = build_artifacts()
    binding, receipt, identity = build['binding.json'], build['build-receipt.json'], build['oci-identity.json']
    grind = binding['files']['grind']
    image_ref = 'ghcr.io/starknet-innovation/qsb-solver@' + identity['imageDigest']
    gate_sums = git_show(INPUTS_COMMIT, RUN_DIR + 'gate-SHA256SUMS')
    expected = json.loads(git_show(INPUTS_COMMIT, 'research/pqb-ranked/measure/expected.json'))
    fixtures = {name: git_show(INPUTS_COMMIT, 'research/pqb-ranked/tests/fixtures/' + name)
                for name in expected['fixtures']}
    files = {'DRY-RUN-RELABELLED.txt': NOTICE.encode()}

    def swap(value):
        return (value.replace(OLD_COMMIT, kernel_commit).replace(OLD_DEVICE, NEW_DEVICE)
                .replace(OLD_GRIND, grind))

    stages = []
    gate_rows = None
    for stage in STAGES:
        src, dst = 'unit/%s/' % stage, 'units/%s/' % stage
        row = json.loads(old[src + 'result.json'])
        old_cases = len(row['correctness'])
        for name, value in old.items():
            if name.startswith(src) and name != src + 'result.json' and not name.startswith(src + 'small-cases/'):
                files[dst + name[len(src):]] = swap(value).encode()
        correctness = []
        for i, case in enumerate(expected['cases']):
            base_old, base = src + 'small-cases/%02d/' % i, dst + 'small-cases/%02d/' % i
            problem = fixtures[case['problem']]
            if case['problem'] != 'pin-planted.txt':
                problem = problem.replace(b'gate_bits 12\n', ('gate_bits %d\n' % case['gateBits']).encode())
            if i < old_cases:
                if row['correctness'][i]['label'] != case['label']:
                    raise ValueError('18 November case order differs at %d' % i)
                stdout, hits = swap(old[base_old + 'stdout.txt']), old[base_old + 'hits.txt']
                stderr, report = old[base_old + 'stderr.txt'], row['correctness'][i]['report']
            else:
                (stdout, hits, report), stderr = synthesized_case(case), ''
            files[base + 'P.txt'] = problem
            files[base + 'invocation.json'] = dump(dict(args=case['args'], env=case['env'], binarySha256=grind))
            files[base + 'stdout.txt'], files[base + 'stderr.txt'] = stdout.encode(), stderr.encode()
            files[base + 'hits.txt'] = hits.encode()
            n = len([h for h in hits.splitlines() if h])
            correctness.append({'label': case['label'], 'zblocks': case['zblocks'], 'expectedHits': n,
                                'hits': n, 'report': report, 'pass': True})
        unit = json.loads(swap(json.dumps(row['unit'])))
        unit['workerResult'] = json.loads(files[dst + 'worker-result.json'])
        row.update(image=identity, binding=binding, buildReceipt=receipt, gateSha256=sha(gate_sums),
                   correctness=correctness, unit=unit,
                   files={name[len(dst):]: sha(raw) for name, raw in sorted(files.items()) if name.startswith(dst)})
        files[dst + 'result.json'] = dump(row)
        stages.append(dict(stage=stage, status='passed', resultPath=stage + '/result.json',
                           resultSha256=sha(files[dst + 'result.json'])))
        gate_rows = correctness
    files['units/result.json'] = dump(dict(format='qsb-pqb-final-image-all-v1', status='passed',
                                           deadline=0, stages=stages))
    # Runner receipts, as run_in_pod.py would write them on a passing run.
    plan_raw = git_show(PLAN_COMMIT, RUN_DIR + 'fetch-plan.json')
    plan = json.loads(plan_raw)
    controller = {f['path']: f['sha256'] for f in plan['files']}['tools/run_in_pod.py']
    files['environment/fetch-plan.json'] = plan_raw
    files['environment/identity.json'] = dump(dict(cudaArchitecture='89', expectedDevice='RTX 4090',
                                                   imageRef=image_ref, sourceCommit=INPUTS_COMMIT))
    files['environment/gpu.csv'] = (
        'name, uuid, driver_version, compute_cap, clocks.max.sm [MHz], power.limit [W]\n'
        '%s, GPU-00000000-0000-0000-0000-000000000000, 570.00, 8.9, 3120 MHz, 450.00 W\n' % NEW_DEVICE).encode()
    files['environment/binding.json'] = (QUALIFIED / 'binding.json').read_bytes()
    files['environment/build-receipt.json'] = (QUALIFIED / 'build-receipt.json').read_bytes()
    files['environment/worker-files.json'] = dump(dict(binding['files']))
    files['environment/binaries.json'] = dump(dict(imageRef=image_ref, gateImageDigest=identity['imageDigest'],
                                                   imageDigestMatchesGateIdentity=True, candidateSha256=grind,
                                                   baselineSha256=OLD_GRIND))
    for label in ('before', 'after'):
        files['fetched-%s.json' % label] = dump(dict(planSha256=sha(plan_raw), sourceCommit=INPUTS_COMMIT,
                                                     files=len(plan['files']), missing=[], unlisted=[], changed=[],
                                                     status='passed'))
    files['reverify.json'] = dump(dict(workerUnchanged=True, baselineUnchanged=True, changedWorkerFiles=[]))
    files['gate/result.json'] = dump(dict(status='passed', correctnessPassed=True, nativeDevice=True,
                                          device=dict(device=NEW_DEVICE), correctness=gate_rows))
    files['result.json'] = dump(dict(
        format='qsb-pqb-runpod-qualification-v1', status='passed', cudaArchitecture='89', imageRef=image_ref,
        sourceCommit=INPUTS_COMMIT, failedSteps=[], notRun=[], baseline=dict(expectedSha256=OLD_GRIND),
        evidenceKind='DRY RUN: relabelled 18 November A10G outputs; not native sm89 evidence',
        source=dict(expectedPlanSha256=sha(plan_raw), planSha256=sha(plan_raw), controllerSha256=controller),
        steps=[dict(name=n, status='passed') for n in ('environment', 'gate', 'units', 'comparison', 'reverify')]))
    files['exit-code.txt'] = b'0\n'
    for name, raw in files.items():
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    sums = ''.join('%s  %s\n' % (sha(raw), name) for name, raw in sorted(files.items())).encode()
    (out / 'SHA256SUMS').write_bytes(sums)
    return archive_of(out)


def rewrite(out, name, transform):
    """Edit one file of a fixture, re-seal SHA256SUMS and the archive (as a forger would); return (path, H)."""
    out = Path(out)
    (out / name).write_bytes(transform((out / name).read_bytes()))
    rows = []
    for line in (out / 'SHA256SUMS').read_text().splitlines():
        digest, _, path = line.partition('  ')
        rows.append('%s  %s\n' % (sha((out / path).read_bytes()), path))
    (out / 'SHA256SUMS').write_bytes(''.join(rows).encode())
    return archive_of(out)


if __name__ == '__main__':
    import sys
    target, commit = sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else SM89_COMMIT
    print('%s %s' % relabel(target, commit))
