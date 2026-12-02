"""scripts/check_pqb_runpod.py on relabelled 18 November outputs. Local only: no pod, no qsb-app run."""
import contextlib
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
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
P = fixture.PLAN_SHA256
SM89 = fixture.SM89_COMMIT


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def tar_gz(members):
    """A tar.gz of (name, bytes or None for a directory, type) rows, for hostile-archive tests."""
    stream = io.BytesIO()
    with gzip.GzipFile(fileobj=stream, mode='wb', mtime=0) as gz, tarfile.open(fileobj=gz, mode='w') as tar:
        for name, data, kind in members:
            info = tarfile.TarInfo(name)
            info.type = kind
            if kind == tarfile.SYMTYPE:
                info.linkname = 'result.json'
            if data is not None:
                info.size = len(data)
                tar.addfile(info, io.BytesIO(data))
            else:
                tar.addfile(info)
    return stream.getvalue()


# Shallow checkouts (release.yml, candidate.yml) lack the pinned evidence commits; ci.yml fetches
# full history and runs these.
@unittest.skipUnless(fixture.available(), 'pinned sm89 evidence commits not in this clone')
class RunpodReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.base = Path(cls.tmp.name) / 'base'
        cls.archive, cls.h = fixture.relabel(cls.base)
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

    def files(self, archive, h=None):
        raw = Path(archive).read_bytes()
        return runpod.read_result_archive(raw, h or sha(raw))

    def rows(self, archive, solver=None, plan=P):
        return runpod.native_rows(self.files(archive), solver or self.proposal['solver'], self.build,
                                  self.gate, A, plan)

    def refuses(self, archive, message, solver=None, plan=P):
        with self.assertRaisesRegex(ValueError, message):
            self.rows(archive, solver, plan)

    def edit_json(self, root, name, change):
        def transform(raw):
            value = json.loads(raw)
            change(value)
            return (json.dumps(value, indent=1, sort_keys=True) + '\n').encode()
        return fixture.rewrite(root, name, transform)[0]

    def reseal_unit(self, root, stage, index):
        """Re-hash a unit's result.json into units/result.json, as a forger would."""
        digest = sha((root / 'units' / stage / 'result.json').read_bytes())
        return self.edit_json(root, 'units/result.json',
                              lambda v: v['stages'][index].update(resultSha256=digest))

    # ----- layout -----
    def test_relabelled_runpod_layout_passes(self):
        rows, gpu = self.rows(self.archive)
        self.assertEqual([r['stage'] for r in rows], ['pinning', 'round0', 'round1'])
        self.assertEqual(gpu['device'], 'RTX 4090')
        self.assertEqual(gpu['cudaArchitecture'], '89')
        for row in rows:
            self.assertEqual(row['response']['kernelCommit'], SM89)
        self.assertEqual(sum(len(r['response']['candidates']) for r in rows), 1)
        self.assertTrue(runpod.is_dry_run(self.files(self.archive)))

    def test_archive_requires_the_captured_hash(self):
        with self.assertRaisesRegex(ValueError, 'independently captured'):
            runpod.read_result_archive(self.archive.read_bytes(), '0' * 64)

    def test_a_resealed_archive_does_not_match_h(self):
        root = self.copy()
        archive, _ = fixture.rewrite(root, 'units/round0/work/P.txt', lambda raw: b'changed')
        with self.assertRaisesRegex(ValueError, 'independently captured'):
            runpod.read_result_archive(archive.read_bytes(), self.h)

    def test_archive_inventory_must_equal_its_sums(self):
        sums = b'%s  a.txt\n' % sha(b'a').encode()
        for members, message in (
                ([('SHA256SUMS', sums, tarfile.REGTYPE), ('a.txt', b'b', tarfile.REGTYPE)], 'hash mismatch'),
                ([('SHA256SUMS', sums, tarfile.REGTYPE), ('a.txt', b'a', tarfile.REGTYPE),
                  ('b.txt', b'b', tarfile.REGTYPE)], 'unlisted'),
                ([('SHA256SUMS', sums, tarfile.REGTYPE)], 'missing'),
                ([('a.txt', b'a', tarfile.REGTYPE)], 'no SHA256SUMS'),
                ([('SHA256SUMS', sums, tarfile.REGTYPE), ('a.txt', b'a', tarfile.REGTYPE),
                  ('link', None, tarfile.SYMTYPE)], 'Unsafe result archive member'),
                ([('SHA256SUMS', sums, tarfile.REGTYPE), ('../a.txt', b'a', tarfile.REGTYPE)], 'Unsafe'),
                ([('SHA256SUMS', sums, tarfile.REGTYPE), ('a.txt', b'a', tarfile.REGTYPE),
                  ('a.txt', b'a', tarfile.REGTYPE)], 'Unsafe result archive member')):
            raw = tar_gz(members)
            with self.assertRaisesRegex(ValueError, message):
                runpod.read_result_archive(raw, sha(raw))
        raw = tar_gz([('d', None, tarfile.DIRTYPE), ('SHA256SUMS', sums.replace(b'a.txt', b'd/a.txt'),
                                                      tarfile.REGTYPE), ('d/a.txt', b'a', tarfile.REGTYPE)])
        self.assertEqual(set(runpod.read_result_archive(raw, sha(raw))), {'d/a.txt', 'SHA256SUMS'})

    def test_aws_unit_directory_is_not_read(self):
        root = self.copy()
        os.rename(root / 'units', root / 'unit')
        lines = (root / 'SHA256SUMS').read_text().replace('  units/', '  unit/')
        (root / 'SHA256SUMS').write_text(lines)
        archive, _ = fixture.archive_of(root)
        self.refuses(archive, 'Missing result file: units/result.json')

    # ----- receipts that replace stage.txt, runtime-identity-check.json and image.json -----
    def test_gpu_comes_from_the_receipts(self):
        root = self.copy()
        archive, _ = fixture.rewrite(root, 'environment/gpu.csv', lambda raw: raw.replace(
            b'GeForce RTX 4090', b'A10G').replace(b', 8.9,', b', 8.6,'))
        self.refuses(archive, 'Recorded GPU')
        root = self.copy()
        self.refuses(self.edit_json(root, 'environment/identity.json', lambda v: v.update(expectedDevice='A10G')),
                     'architecture/device')
        root = self.copy()
        self.edit_json(root, 'units/pinning/result.json',
                       lambda v: v['unit']['device'][0].update(device='NVIDIA A10G'))
        self.refuses(self.reseal_unit(root, 'pinning', 0), 'Largest native unit')

    def test_gpu_model_must_be_exact(self):
        root = self.copy()
        archive, _ = fixture.rewrite(root, 'environment/gpu.csv',
                                     lambda raw: raw.replace(b'GeForce RTX 4090,', b'GeForce RTX 4090 D,'))
        self.refuses(archive, 'Recorded GPU')
        root = self.copy()
        self.refuses(self.edit_json(root, 'gate/result.json', lambda v: v.update(
            device={'device': 'NVIDIA GeForce RTX 4090 D'})), 'Standalone native gate')
        root = self.copy()
        self.edit_json(root, 'units/round0/result.json',
                       lambda v: v['unit']['device'][0].update(device='NVIDIA GeForce RTX 4090 D'))
        self.refuses(self.reseal_unit(root, 'round0', 1), 'Largest native unit')

    def test_baseline_must_be_the_planned_binary(self):
        for name, change in (('environment/binaries.json', lambda v: v.update(baselineSha256='1' * 64)),
                             ('result.json', lambda v: v.update(baseline={'expectedSha256': '1' * 64})),
                             ('result.json', lambda v: v.pop('baseline'))):
            root = self.copy()
            self.refuses(self.edit_json(root, name, change), 'baseline differs from the reviewed plan')

    def test_gpu_csv_with_nvidia_smi_stderr_is_read(self):
        root = self.copy()
        archive, _ = fixture.rewrite(root, 'environment/gpu.csv',
                                     lambda raw: raw + b'\n--- stderr ---\nWARNING: persistence mode off\n')
        self.assertEqual(self.rows(archive)[1]['device'], 'RTX 4090')

    def test_standalone_gate_must_run_on_the_recorded_gpu(self):
        root = self.copy()
        self.refuses(self.edit_json(root, 'gate/result.json', lambda v: v.update(device={'device': 'NVIDIA A10G'})),
                     'Standalone native gate')

    def test_small_case_device_must_be_the_recorded_gpu(self):
        root = self.copy()
        name = 'units/round1/small-cases/00/stdout.txt'
        fixture.rewrite(root, name, lambda raw: raw.replace(b'GeForce RTX 4090', b'A10G'))
        self.edit_json(root, 'units/round1/result.json', lambda v: v['files'].update(
            {name[len('units/round1/'):]: sha((root / name).read_bytes())}))
        self.refuses(self.reseal_unit(root, 'round1', 2), 'completion/device differs')

    def test_runner_must_have_passed_every_step(self):
        for change, message in (
                (lambda v: v.update(status='failed'), 'did not succeed'),
                (lambda v: v['steps'][3].update(status='failed'), 'did not succeed'),
                (lambda v: v.update(notRun=['comparison']), 'did not succeed'),
                (lambda v: v.update(testOverrides={'allowEmulatedGate': True}), 'did not succeed'),
                (lambda v: v.update(imageRef=v['imageRef'][:-1] + '0'), 'image reference'),
                (lambda v: v.update(sourceCommit='0' * 40), 'source commit'),
                (lambda v: v['source'].update(controllerSha256='0' * 64), 'planned controller'),
                (lambda v: v['source'].pop('controllerSha256'), 'planned controller')):
            root = self.copy()
            self.refuses(self.edit_json(root, 'result.json', change), message)
        root = self.copy()
        archive, _ = fixture.rewrite(root, 'exit-code.txt', lambda raw: b'1\n')
        self.refuses(archive, 'did not succeed')

    def test_fetch_plan_is_bound_to_p_and_the_canonical_controller(self):
        self.refuses(self.archive, 'Retained fetch plan', plan='0' * 64)
        # A resealed plan that maps the controller to another committed file and matches its own
        # runner receipt is still refused: it no longer hashes to P.
        root = self.copy()
        other = 'ops/runpod-pqb-qualify/fetch_inputs.py'
        other_sha = sha(source(A, other))

        def remap(plan):
            for row in plan['files']:
                if row['path'] == 'tools/run_in_pod.py':
                    row.update(repoPath=other, sha256=other_sha)
        self.edit_json(root, 'environment/fetch-plan.json', remap)
        new_p = sha((root / 'environment/fetch-plan.json').read_bytes())
        archive = self.edit_json(root, 'result.json', lambda v: v['source'].update(
            planSha256=new_p, expectedPlanSha256=new_p, controllerSha256=other_sha))
        self.refuses(archive, 'Retained fetch plan')
        # Even if the operator were handed that plan's hash, the controller mapping is refused.
        self.refuses(archive, 'controller to ops/runpod-pqb-qualify/run_in_pod.py', plan=new_p)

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
            self.refuses(self.edit_json(root, name, change), message)

    def test_worker_timeout_comes_from_the_committed_worker(self):
        self.assertEqual(runpod.worker_timeout(SM89), 840)
        root = self.copy()
        self.edit_json(root, 'units/round0/result.json', lambda v: v.update(workerTimeoutSeconds=900))
        self.refuses(self.reseal_unit(root, 'round0', 1), 'Native artifact identity differs')

    def test_unit_response_is_bound_to_the_fixed_plan(self):
        """A self-consistent response (worker-result.json = unit.workerResult) for another unit is refused."""
        for change in (lambda r: r.update(attempt=1), lambda r: r.update(manifestHash='0' * 64),
                       lambda r: r['workRange'].update(start='1'), lambda r: r.update(stage='round0')):
            root = self.copy()
            response = json.loads((root / 'units/pinning/worker-result.json').read_bytes())
            change(response)
            self.edit_json(root, 'units/pinning/worker-result.json', lambda v: (v.clear(), v.update(response)))
            raw = (root / 'units/pinning/worker-result.json').read_bytes()
            self.edit_json(root, 'units/pinning/result.json', lambda v: (
                v['unit'].update(workerResult=response), v['files'].update({'worker-result.json': sha(raw)})))
            self.refuses(self.reseal_unit(root, 'pinning', 0), 'fixed plan')
        root = self.copy()
        self.edit_json(root, 'units/round0/request.json', lambda v: v['input'].update(manifestHash='0' * 64))
        raw = (root / 'units/round0/request.json').read_bytes()
        self.edit_json(root, 'units/round0/result.json', lambda v: v['files'].update({'request.json': sha(raw)}))
        self.refuses(self.reseal_unit(root, 'round0', 1), 'fixed plan')

    # ----- kernel commit -----
    def test_wrong_kernel_commit_is_refused(self):
        for commit in (fixture.OLD_COMMIT, '0' * 40):
            archive, _ = fixture.relabel(Path(tempfile.mkdtemp(dir=self.tmp.name)) / 'r', commit)
            self.refuses(archive, 'kernelCommit differs from the candidate')

    def test_proposal_kernel_commit_must_be_its_solver_commit(self):
        solver = dict(self.proposal['solver'], kernelCommit=fixture.OLD_COMMIT)
        self.refuses(self.archive, 'kernelCommit differs from its solver commit', solver)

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
        with self.assertRaisesRegex(ValueError, 'differs from its SHA256SUMS: image-config.json'):
            runpod.build_proposal(artifacts, SM89)
        # Reseal the inventory too: only the configDigest comparison can refuse it now.
        sums = (artifacts / 'SHA256SUMS').read_text().replace(
            'de53d543e7c5217732601793058c5dbd64616776321a2bffb533b3a2a068a8f7', sha(b'{}'))
        (artifacts / 'SHA256SUMS').write_text(sums)
        with self.assertRaisesRegex(ValueError, 'image-config.json differs from the build configDigest'):
            runpod.build_proposal(artifacts, SM89)
        os.remove(artifacts / 'image-config.json')
        with self.assertRaises(OSError):
            runpod.build_proposal(artifacts, SM89)

    def test_whole_proposal_must_match_the_build(self):
        runpod.verify_proposal(self.proposal, QUALIFIED)
        for change in (dict(binarySha256='0' * 64), dict(cudaArchitecture='86'),
                       dict(buildArtifactsSha256Sums='0' * 64), dict(publicationVerified=True),
                       dict(status='READY')):
            with self.assertRaises(ValueError):
                runpod.verify_proposal(dict(self.proposal, **change), QUALIFIED)

    # ----- end to end, with a stub consumer (no qsb-app, no network) -----
    def stub_consumer(self, script):
        app = Path(tempfile.mkdtemp(dir=self.tmp.name)) / 'app'
        (app / 'contracts').mkdir(parents=True)
        (app / 'contracts/pqb-ranked-v2.json').write_bytes(source(SM89, 'contracts/pqb-ranked-v2.json'))
        (app / 'package-lock.json').write_text('{}')
        tsx = app / 'node_modules/.bin/tsx'
        tsx.parent.mkdir(parents=True)
        tsx.write_text('#!/bin/sh\n' + script)
        tsx.chmod(0o755)
        def git(*args):
            return subprocess.check_output(['git', '-C', str(app), *args], text=True,
                                           env={**os.environ, 'GIT_AUTHOR_NAME': 't', 'GIT_AUTHOR_EMAIL': 't@t',
                                                'GIT_COMMITTER_NAME': 't', 'GIT_COMMITTER_EMAIL': 't@t'}).strip()
        git('init', '-q'); git('add', '-A'); git('commit', '-qm', 'stub')
        proposal = app.parent / 'proposal.json'
        proposal.write_text(json.dumps(self.proposal))
        gate = app.parent / 'gate-SHA256SUMS'
        gate.write_bytes(source(A, fixture.RUN_DIR + 'gate-SHA256SUMS'))
        return app, git('rev-parse', 'HEAD'), proposal, gate

    def run_check(self, script):
        app, commit, proposal, gate = self.stub_consumer(script)
        out = app.parent / 'receipts'
        with contextlib.redirect_stdout(io.StringIO()):
            status = runpod.check(app, commit, self.archive, self.h, proposal, out, QUALIFIED, gate, A, P)
        return status, json.loads((out / 'result.json').read_text())

    def test_check_end_to_end_keeps_the_dry_run_label_and_dependency_hashes(self):
        status, receipt = self.run_check('echo \'{"status":"passed","scope":"Fresh exact-image native envelopes"}\'\n')
        self.assertEqual(status, 0)
        self.assertEqual(receipt['status'], 'passed')
        self.assertTrue(receipt['dryRun'])
        self.assertTrue(receipt['scope'].startswith('DRY RUN'))
        self.assertEqual(receipt['consumerScope'], 'Fresh exact-image native envelopes')
        self.assertEqual(receipt['resultArchiveSha256'], self.h)
        self.assertEqual(set(receipt['harnessDependencySha256']), set(runpod.HARNESS_DEPENDENCIES))

    def test_check_records_a_consumer_timeout_as_a_failed_receipt(self):
        original = runpod.CONSUMER_TIMEOUT_SECONDS
        runpod.CONSUMER_TIMEOUT_SECONDS = 1
        try:
            status, receipt = self.run_check('echo partial\nsleep 5\n')
        finally:
            runpod.CONSUMER_TIMEOUT_SECONDS = original
        self.assertEqual(status, 124)
        self.assertEqual(receipt['status'], 'failed')
        self.assertIn('Timed out after 1 s', receipt['error'])

    # ----- receipts -----
    def test_check_keeps_receipts_outside_checkouts_and_the_retained_result(self):
        args = ('x', self.archive, self.h, Path('p'))
        rest = (QUALIFIED, Path('g'), A, P)
        with self.assertRaisesRegex(ValueError, 'outside both checkouts'):
            runpod.check(Path(self.tmp.name) / 'app', *args, ROOT / 'tmp-receipts', *rest)
        for out in (self.base / 'consumer', self.archive, self.archive.parent):
            with self.assertRaisesRegex(ValueError, 'outside the retained result'):
                runpod.check(Path(self.tmp.name) / 'app', *args, out, *rest)

    def test_dry_run_marker_is_detected(self):
        root = self.copy()
        os.remove(root / runpod.DRY_RUN_MARKER)
        (root / 'SHA256SUMS').write_text(''.join(
            ln + '\n' for ln in (root / 'SHA256SUMS').read_text().splitlines()
            if not ln.endswith(runpod.DRY_RUN_MARKER)))
        archive, _ = fixture.archive_of(root)
        self.assertTrue(runpod.is_dry_run(self.files(archive)))      # evidenceKind still says DRY RUN
        archive = self.edit_json(root, 'result.json', lambda v: v.update(evidenceKind='Native qualification'))
        self.assertFalse(runpod.is_dry_run(self.files(archive)))

    def test_native_device_table_mirrors_the_runner(self):
        sys.path.insert(0, str(ROOT / 'ops/runpod-pqb-qualify'))
        import run_in_pod
        self.assertEqual(runpod.NATIVE_DEVICES, run_in_pod.NATIVE_DEVICES)
        self.assertEqual(runpod.RUNNER_FORMAT, run_in_pod.FORMAT)
        self.assertEqual(runpod.RUNNER_STEPS, run_in_pod.STEPS)


if __name__ == '__main__':
    unittest.main()
