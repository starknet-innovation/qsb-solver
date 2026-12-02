"""scripts/check_pqb_runpod.py on relabelled 18 November outputs. Local only: no pod, no qsb-app run."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
sys.path.insert(0, str(ROOT / 'tests'))
import check_pqb_runpod as runpod  # noqa: E402
from pqb_descriptor import source  # noqa: E402
import pqb_runpod_fixture as fixture  # noqa: E402

QUALIFIED = fixture.QUALIFIED
A = fixture.INPUTS_COMMIT
SM89 = fixture.SM89_COMMIT


def sums_hash(root):
    return hashlib.sha256((Path(root) / 'SHA256SUMS').read_bytes()).hexdigest()


class RunpodReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.base = Path(cls.tmp.name) / 'base'
        fixture.relabel(cls.base)
        cls.proposal = runpod.build_proposal(QUALIFIED, SM89)
        cls.build = runpod.load_build(QUALIFIED)
        cls.gate = runpod.reviewed_gate(source(A, fixture.RUN_DIR + 'gate-SHA256SUMS'), A,
                                        cls.proposal['solver'], cls.build)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def copy(self):
        target = Path(tempfile.mkdtemp(dir=self.tmp.name))
        shutil.copytree(self.base, target / 'r')
        return target / 'r'

    def rows(self, root, solver=None):
        files = runpod.read_result_dir(root, sums_hash(root))
        return runpod.native_rows(files, solver or self.proposal['solver'], self.build, self.gate, A)

    def refuses(self, root, message, solver=None):
        with self.assertRaisesRegex(ValueError, message):
            self.rows(root, solver)

    def edit_json(self, root, name, change):
        def transform(raw):
            value = json.loads(raw)
            change(value)
            return (json.dumps(value, indent=1, sort_keys=True) + '\n').encode()
        return fixture.rewrite(root, name, transform)

    # ----- layout -----
    def test_relabelled_runpod_layout_passes(self):
        rows, gpu = self.rows(self.base)
        self.assertEqual([r['stage'] for r in rows], ['pinning', 'round0', 'round1'])
        self.assertEqual(gpu['device'], 'RTX 4090')
        self.assertEqual(gpu['cudaArchitecture'], '89')
        for row in rows:
            self.assertEqual(row['response']['kernelCommit'], SM89)
        self.assertEqual(sum(len(r['response']['candidates']) for r in rows), 1)

    def test_layout_requires_independent_sums_hash(self):
        with self.assertRaisesRegex(ValueError, 'independently collected'):
            runpod.read_result_dir(self.base, '0' * 64)

    def test_layout_refuses_changed_unlisted_and_missing_files(self):
        root = self.copy()
        (root / 'units/round0/work/P.txt').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError, 'hash mismatch'):
            runpod.read_result_dir(root, sums_hash(root))
        root = self.copy()
        (root / 'extra.txt').write_text('x')
        with self.assertRaisesRegex(ValueError, 'unlisted'):
            runpod.read_result_dir(root, sums_hash(root))
        root = self.copy()
        os.remove(root / 'reverify.json')
        with self.assertRaisesRegex(ValueError, 'missing'):
            runpod.read_result_dir(root, sums_hash(root))

    def test_layout_refuses_symlinks_and_escaping_paths(self):
        root = self.copy()
        os.remove(root / 'reverify.json')
        os.symlink(self.base / 'reverify.json', root / 'reverify.json')
        with self.assertRaisesRegex(ValueError, 'Symlink'):
            runpod.read_result_dir(root, sums_hash(root))
        root = self.copy()
        sums = (root / 'SHA256SUMS').read_text() + '%s  ../outside\n' % ('0' * 64)
        (root / 'SHA256SUMS').write_text(sums)
        with self.assertRaisesRegex(ValueError, 'Unsafe'):
            runpod.read_result_dir(root, sums_hash(root))

    def test_aws_unit_directory_is_not_read(self):
        root = self.copy()
        os.rename(root / 'units', root / 'unit')
        lines = (root / 'SHA256SUMS').read_text().replace('  units/', '  unit/')
        (root / 'SHA256SUMS').write_text(lines)
        self.refuses(root, 'Missing result file: units/result.json')

    # ----- receipts that replace stage.txt, runtime-identity-check.json and image.json -----
    def test_gpu_comes_from_the_receipts(self):
        root = self.copy()
        fixture.rewrite(root, 'environment/gpu.csv', lambda raw: raw.replace(b'GeForce RTX 4090', b'A10G')
                        .replace(b', 8.9,', b', 8.6,'))
        self.refuses(root, 'Recorded GPU')
        root = self.copy()
        self.edit_json(root, 'environment/identity.json', lambda v: v.update(expectedDevice='A10G'))
        self.refuses(root, 'architecture/device')
        root = self.copy()
        self.edit_json(root, 'units/pinning/result.json',
                       lambda v: v['unit']['device'][0].update(device='NVIDIA A10G'))
        self.refuses(root, 'Native stage summary differs')   # the units summary binds every result.json

    def test_small_case_device_must_be_the_recorded_gpu(self):
        root = self.copy()
        name = 'units/round1/small-cases/00/stdout.txt'
        fixture.rewrite(root, name, lambda raw: raw.replace(b'GeForce RTX 4090', b'A10G'))
        # the unit result.json records each retained file hash; re-seal it as a forger would
        self.edit_json(root, 'units/round1/result.json', lambda v: v['files'].update(
            {name[len('units/round1/'):]: hashlib.sha256((root / name).read_bytes()).hexdigest()}))
        self.edit_json(root, 'units/result.json', lambda v: v['stages'][2].update(
            resultSha256=hashlib.sha256((root / 'units/round1/result.json').read_bytes()).hexdigest()))
        self.refuses(root, 'completion/device differs')

    def test_runner_must_have_passed_every_step(self):
        for change, message in (
                (lambda v: v.update(status='failed'), 'did not succeed'),
                (lambda v: v['steps'][3].update(status='failed'), 'did not succeed'),
                (lambda v: v.update(notRun=['comparison']), 'did not succeed'),
                (lambda v: v.update(testOverrides={'allowEmulatedGate': True}), 'did not succeed'),
                (lambda v: v.update(imageRef=v['imageRef'][:-1] + '0'), 'image reference'),
                (lambda v: v.update(sourceCommit='0' * 40), 'source commit'),
                (lambda v: v['source'].update(controllerSha256='0' * 64), 'planned controller')):
            root = self.copy()
            self.edit_json(root, 'result.json', change)
            self.refuses(root, message)
        root = self.copy()
        fixture.rewrite(root, 'exit-code.txt', lambda raw: b'1\n')
        self.refuses(root, 'did not succeed')

    def test_installed_image_identity_replaces_docker_inspect(self):
        for name, change, message in (
                ('environment/binaries.json', lambda v: v.update(imageDigestMatchesGateIdentity=False), 'image/binary'),
                ('environment/binaries.json', lambda v: v.update(candidateSha256='0' * 64), 'image/binary'),
                ('environment/binding.json', lambda v: v.update(cudaArchitecture='86'), 'Installed binding'),
                ('environment/worker-files.json', lambda v: v.update(grind='0' * 64), 'worker files'),
                ('reverify.json', lambda v: v.update(workerUnchanged=False), 'changed during'),
                ('fetched-after.json', lambda v: v.update(status='failed'), 'Fetched tree'),
                ('gate/result.json', lambda v: v['correctness'].pop(), 'Standalone native gate')):
            root = self.copy()
            self.edit_json(root, name, change)
            self.refuses(root, message)

    def test_worker_timeout_comes_from_the_committed_worker(self):
        self.assertEqual(runpod.worker_timeout(SM89), 840)
        root = self.copy()
        self.edit_json(root, 'units/round0/result.json', lambda v: v.update(workerTimeoutSeconds=900))
        self.edit_json(root, 'units/result.json', lambda v: v['stages'][1].update(
            resultSha256=hashlib.sha256((root / 'units/round0/result.json').read_bytes()).hexdigest()))
        self.refuses(root, 'Native artifact identity differs')

    # ----- kernel commit -----
    def test_wrong_kernel_commit_is_refused(self):
        root = Path(tempfile.mkdtemp(dir=self.tmp.name)) / 'wrong'
        fixture.relabel(root, fixture.OLD_COMMIT)
        self.refuses(root, 'kernelCommit differs from the candidate')
        root = Path(tempfile.mkdtemp(dir=self.tmp.name)) / 'zero'
        fixture.relabel(root, '0' * 40)
        self.refuses(root, 'kernelCommit differs from the candidate')

    def test_proposal_kernel_commit_must_be_its_solver_commit(self):
        solver = dict(self.proposal['solver'], kernelCommit=fixture.OLD_COMMIT)
        self.refuses(self.base, 'kernelCommit differs from its solver commit', solver)

    # ----- proposal -----
    def test_proposal_is_held_strict_and_bound_to_the_sm89_build(self):
        p = self.proposal
        self.assertEqual(p['status'], 'HOLD')
        self.assertFalse(p['publicationVerified'])
        self.assertFalse(p['enrollmentApproved'])
        self.assertNotIn('target', json.dumps(p))
        self.assertEqual(p['solver'], dict(
            schemaVersion=3, id='pqb-ranked-v2-e62f9fb9b813-745f28e0a189', protocol='pqb-v1',
            generatorCommit='eccdd09772edf14ab37fc63992b0626ad7ff2221', searchVersion='pqb-ranked-v2',
            searchContract='5217daa6415b83dcce2d85159130df4994ab0e9bb67910c7bdf00e5804f4ee71',
            solverRepository='https://github.com/starknet-innovation/qsb-solver', solverCommit=SM89,
            kernelCommit=SM89,
            image='ghcr.io/starknet-innovation/qsb-solver@sha256:'
                  '745f28e0a189bdf0e326eb65c236f748a0dfe0b1e5b2d2c0e38713aad3e8ecad'))
        self.assertEqual(p['binarySha256'], 'f66c5244c161920efc71e38ea39069548853a02d1845774890b2e6a419a7e393')
        self.assertEqual(p['cudaArchitecture'], '89')

    def test_proposal_refuses_other_commit_architecture_or_config(self):
        with self.assertRaisesRegex(ValueError, 'source commit differs'):
            runpod.build_proposal(QUALIFIED, fixture.OLD_COMMIT)
        with self.assertRaisesRegex(ValueError, 'commit/architecture'):
            runpod.build_proposal(QUALIFIED, SM89, '86')
        artifacts = Path(tempfile.mkdtemp(dir=self.tmp.name))
        for path in QUALIFIED.iterdir():
            shutil.copy(path, artifacts / path.name)
        (artifacts / 'image-config.json').write_bytes(b'{}')
        with self.assertRaisesRegex(ValueError, 'image-config.json'):
            runpod.build_proposal(artifacts, SM89)
        os.remove(artifacts / 'image-config.json')
        with self.assertRaises(OSError):
            runpod.build_proposal(artifacts, SM89)

    def test_check_keeps_receipts_outside_both_checkouts(self):
        with self.assertRaisesRegex(ValueError, 'outside both checkouts'):
            runpod.check(Path(self.tmp.name), 'x', self.base, sums_hash(self.base), Path('p'),
                         ROOT / 'tmp-receipts', QUALIFIED, Path('g'), A)

    def test_native_device_table_mirrors_the_runner(self):
        sys.path.insert(0, str(ROOT / 'ops/runpod-pqb-qualify'))
        import run_in_pod
        self.assertEqual(runpod.NATIVE_DEVICES, run_in_pod.NATIVE_DEVICES)
        self.assertEqual(runpod.RUNNER_FORMAT, run_in_pod.FORMAT)
        self.assertEqual(runpod.RUNNER_STEPS, run_in_pod.STEPS)


if __name__ == '__main__':
    unittest.main()
