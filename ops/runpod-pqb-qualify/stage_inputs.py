"""Write the committed inputs for a RunPod qualification: the gate checksums and the fetch plan.

Runs locally. Two modes, in two commits, because a file cannot name the commit that contains it:

    # 1. after committing nothing yet: binding.json and oci-identity.json (from the CI build
    #    artifact) are in RUN_DIR; write the gate inventory beside them, then commit and push (A)
    python3 stage_inputs.py gate-sums --binding RUN_DIR/binding.json \
        --oci-identity RUN_DIR/oci-identity.json RUN_DIR/gate-SHA256SUMS

    # 2. read every listed file from commit A (git show, never the working tree), write the plan,
    #    then commit and push it (B). Its SHA-256 is printed on stderr.
    python3 stage_inputs.py plan --commit A --binding RUN_DIR/binding.json \
        --oci-identity RUN_DIR/oci-identity.json --gate-sums RUN_DIR/gate-SHA256SUMS RUN_DIR/fetch-plan.json

All paths given to these modes are repository paths (relative to --repo, default the current
directory). The plan lists every file the pod needs, with the repository path it is fetched from,
its path in the fetched tree and its SHA-256 at commit A:

    inputs/gate/         the native gate inventory qualify_image.verify_gate accepts (the file list
                         mirrors scripts/check_pqb_final.reviewed_gate), plus gate/SHA256SUMS
    inputs/comparison/   compare_ranked.py
    tools/               run_in_pod.py, export_chunks.py, fetch_inputs.py
    inputs/baseline/grind  optional (--baseline): the v0.2.0 grind, extracted by extract_baseline.py
                         and committed at A; refused unless its SHA-256 is the pinned v0.2.0 hash

fetch_inputs.py fetches exactly these bytes into the pod; run_in_pod.py refuses unless its own file
and every input equal the plan. Python stdlib plus the local git CLI; no network.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path, PurePosixPath

PLAN_FORMAT = 'qsb-pqb-runpod-fetch-plan-v1'
REPOSITORY = 'starknet-innovation/qsb-solver'
GATE_SOURCES = {
    'qualify_all.py': 'research/pqb-ranked/measure/qualify_all.py',
    'qualify_image.py': 'research/pqb-ranked/measure/qualify_image.py',
    'run_full_unit.py': 'research/pqb-ranked/measure/run_full_unit.py',
    'run_measure.py': 'research/pqb-ranked/measure/run_measure.py',
    'expected.json': 'research/pqb-ranked/measure/expected.json',
    'reference.py': 'research/pqb-ranked/tests/reference.py',
    'contract.json': 'contracts/pqb-ranked-v2.json',
}
FIXTURES = 'research/pqb-ranked/tests/fixtures'
COMPARISON = 'research/pqb-ranked/measure/compare_ranked.py'
TOOLS = {
    'tools/run_in_pod.py': 'ops/runpod-pqb-qualify/run_in_pod.py',
    'tools/export_chunks.py': 'ops/runpod-pqb-qualify/export_chunks.py',
    'tools/fetch_inputs.py': 'ops/runpod-pqb-qualify/fetch_inputs.py',
}
RESERVED = ('plan.json', 'fetch-receipt.json')      # written by fetch_inputs.py itself
BASELINE = 'inputs/baseline/grind'
# The v0.2.0 sm86 grind: qualification.json grinderSha256 in
# docs/pqb/evidence/adoption-2026-11-18/. Must equal extract_baseline.V020['sha256'] (tested).
V020_GRIND_SHA256 = 'c41083a84dd82e9b93778bbc77e6e2c133dd90a0e1327dad239ac14d2b254e07'
COMMIT = re.compile(r'[0-9a-f]{40}')


def safe_path(value, what='path'):
    """A relative POSIX path with no empty, '.', '..' or backslash components; returned unchanged."""
    if not isinstance(value, str) or not value or '\\' in value or '\0' in value:
        raise ValueError('unsafe %s: %r' % (what, value))
    parts = value.split('/')
    if PurePosixPath(value).is_absolute() or any(p in ('', '.', '..') for p in parts):
        raise ValueError('unsafe %s: %r' % (what, value))
    return value


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def git_reader(repo, commit):
    """read(repo_path) -> bytes of that path at commit, from the local repository."""
    def read(path):
        done = subprocess.run(['git', '-C', str(repo), 'show', '%s:%s' % (commit, safe_path(path))],
                              capture_output=True, timeout=60)
        if done.returncode:
            raise ValueError('%s is not in commit %s: %s' % (path, commit, done.stderr.decode(errors='replace')[:200]))
        return done.stdout
    return read


def tree_reader(repo):
    """read(repo_path) -> bytes from the working tree (gate-sums mode only)."""
    def read(path):
        return (Path(repo) / safe_path(path)).read_bytes()
    return read


def gate_entries(read, binding, oci_identity):
    """[(name inside gate/, repo path)] for every gate file except SHA256SUMS."""
    rows = list(GATE_SOURCES.items())
    expected = json.loads(read(GATE_SOURCES['expected.json']))
    for name in sorted(expected['fixtures']):
        if PurePosixPath(name).name != name:
            raise ValueError('unsafe fixture name: %r' % name)
        rows.append(('fixtures/' + safe_path(name, 'fixture name'), FIXTURES + '/' + name))
    rows.append(('binding.json', safe_path(binding, 'binding path')))
    rows.append(('oci-identity.json', safe_path(oci_identity, 'oci-identity path')))
    return sorted(rows)


def gate_sums(read, binding, oci_identity):
    """The gate/SHA256SUMS text over every other gate file, sorted by name."""
    return ''.join('%s  %s\n' % (sha256_bytes(read(source)), name)
                   for name, source in gate_entries(read, binding, oci_identity))


def build_plan(commit, binding, oci_identity, gate_sums_path, read, baseline=None,
               baseline_sha256=V020_GRIND_SHA256):
    """The fetch plan text (canonical JSON). read(repo_path) returns the bytes at commit.

    baseline, if given, is the repository path of the committed baseline grind; it is listed as
    inputs/baseline/grind and refused unless its bytes at commit hash to baseline_sha256."""
    if not COMMIT.fullmatch(commit):
        raise ValueError('commit must be 40 lowercase hex characters')
    entries = [('inputs/gate/' + name, source) for name, source in gate_entries(read, binding, oci_identity)]
    entries.append(('inputs/gate/SHA256SUMS', safe_path(gate_sums_path, 'gate sums path')))
    entries.append(('inputs/comparison/compare_ranked.py', COMPARISON))
    entries.extend(TOOLS.items())
    if baseline is not None:
        found = sha256_bytes(read(safe_path(baseline, 'baseline path')))
        if found != baseline_sha256:
            raise ValueError('baseline %s at %s has SHA-256 %s, not the pinned %s'
                             % (baseline, commit, found, baseline_sha256))
        entries.append((BASELINE, baseline))
    files = []
    for path, source in sorted(entries):
        safe_path(path)
        files.append(dict(path=path, repoPath=safe_path(source, 'repository path'), sha256=sha256_bytes(read(source))))
    paths = [f['path'] for f in files]
    if len(set(paths)) != len(paths) or set(paths) & set(RESERVED):
        raise ValueError('duplicate or reserved path in the plan')
    # The committed gate inventory must describe the gate bytes at this commit.
    want = gate_sums(read, binding, oci_identity)
    if read(gate_sums_path).decode() != want:
        raise ValueError('%s does not match the gate files at %s; regenerate it with gate-sums' % (gate_sums_path, commit))
    plan = dict(format=PLAN_FORMAT, repository=REPOSITORY, sourceCommit=commit, files=files)
    return json.dumps(plan, indent=1, sort_keys=True) + '\n'


def write_new(path, text):
    with open(path, 'x') as stream:
        stream.write(text)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    modes = parser.add_subparsers(dest='mode', required=True)
    sums = modes.add_parser('gate-sums', help='write the gate SHA256SUMS from the working tree')
    plan = modes.add_parser('plan', help='write the fetch plan from a commit')
    for sub in (sums, plan):
        sub.add_argument('--repo', type=Path, default=Path('.'))
        sub.add_argument('--binding', required=True, help='repository path of the candidate binding.json')
        sub.add_argument('--oci-identity', required=True, help='repository path of oci-identity.json')
        sub.add_argument('out', type=Path, help='file to create (must not exist)')
    plan.add_argument('--commit', required=True, help='commit A, containing every listed file')
    plan.add_argument('--gate-sums', required=True, help='repository path of the committed gate SHA256SUMS')
    plan.add_argument('--baseline', help='repository path of the committed v0.2.0 grind (listed as %s)' % BASELINE)
    args = parser.parse_args(argv)
    if args.mode == 'gate-sums':
        write_new(args.out, gate_sums(tree_reader(args.repo), args.binding, args.oci_identity))
        return 0
    text = build_plan(args.commit, args.binding, args.oci_identity, args.gate_sums, git_reader(args.repo, args.commit),
                      baseline=args.baseline)
    write_new(args.out, text)
    print('plan-sha256 ' + sha256_bytes(text.encode()), file=sys.stderr)
    return 0


if __name__ == '__main__':
    sys.exit(main())
