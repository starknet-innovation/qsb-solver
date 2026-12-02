"""Stage the public qualification inputs from a checkout, and write their input manifest.

    python3 stage_inputs.py --repo CHECKOUT --binding binding.json --oci-identity oci-identity.json \
        INPUTS [--manifest-out FILE]

INPUTS (must not exist) gets the same layout the AWS harness mounts from /opt/qsb-pqb-final:

    gate/        the native gate inventory qualify_image.verify_gate accepts, plus gate/SHA256SUMS
    comparison/  compare_ranked.py

The gate file list mirrors scripts/check_pqb_final.reviewed_gate. The manifest is a SHA256SUMS
listing of every file under INPUTS. Run this locally to produce the manifest that gets committed
and reviewed; run it again in the pod from a clone at that commit, and run_in_pod.py refuses
unless the staged bytes equal the committed manifest. Python stdlib only; no network.
"""
import argparse
import hashlib
import json
import shutil
import sys
from pathlib import Path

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


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def listing(root, exclude=()):
    """SHA256SUMS text over every regular file under root, sorted; symlinks are refused."""
    root = Path(root)
    rows = []
    for path in sorted(root.rglob('*')):
        rel = path.relative_to(root).as_posix()
        if path.is_symlink():
            raise ValueError('symlink in staged inputs: ' + rel)
        if path.is_file() and rel not in exclude:
            rows.append('%s  %s\n' % (sha256(path), rel))
    return ''.join(rows)


def write_gate_sums(gate):
    (Path(gate) / 'SHA256SUMS').write_text(listing(gate, exclude=('SHA256SUMS',)))


def stage(repo, binding, oci_identity, inputs, comparison_script=None):
    """Copy the inputs; return the manifest text. comparison_script overrides only for tests."""
    repo, inputs = Path(repo), Path(inputs)
    inputs.mkdir()                                   # never merge into an existing staging directory
    gate = inputs / 'gate'
    (gate / 'fixtures').mkdir(parents=True)
    for name, source in GATE_SOURCES.items():
        shutil.copyfile(repo / source, gate / name)
    expected = json.loads((gate / 'expected.json').read_text())
    for name in expected['fixtures']:
        if Path(name).name != name:
            raise ValueError('unsafe fixture name: ' + name)
        shutil.copyfile(repo / FIXTURES / name, gate / 'fixtures' / name)
    shutil.copyfile(binding, gate / 'binding.json')
    shutil.copyfile(oci_identity, gate / 'oci-identity.json')
    write_gate_sums(gate)
    (inputs / 'comparison').mkdir()
    shutil.copyfile(comparison_script or repo / COMPARISON, inputs / 'comparison' / 'compare_ranked.py')
    return listing(inputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--binding', type=Path, required=True)
    parser.add_argument('--oci-identity', type=Path, required=True)
    parser.add_argument('--manifest-out', type=Path)
    parser.add_argument('inputs', type=Path)
    args = parser.parse_args()
    manifest = stage(args.repo, args.binding, args.oci_identity, args.inputs)
    if args.manifest_out:
        with args.manifest_out.open('x') as stream:
            stream.write(manifest)
    else:
        sys.stdout.write(manifest)
    print('manifest-sha256 ' + hashlib.sha256(manifest.encode()).hexdigest(), file=sys.stderr)


if __name__ == '__main__':
    main()
