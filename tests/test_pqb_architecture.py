"""The expected CUDA architecture is an explicit input (default 86) and is never self-vouched."""
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import pqb_descriptor as descriptor
import verify_pqb_build as build

EVIDENCE = ROOT / 'docs/pqb/evidence/public-transport-2026-11-11'
REVIEW = 'b0ea0147eb6680b9e16e1a69129307ebe2f0339b'
UNSUPPORTED = ('90', '', '8.9', 'sm_89', 86, 89, None)
SM86_FLAGS = ['-O3', '-std=c++17', '-arch=sm_86', '-I', '/src/vendor/pqb/grinder']
SM89_FLAGS = ['-O3', '-std=c++17', '-arch=sm_89', '-I', '/src/vendor/pqb/grinder']


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def rebound(evidence, arch):
    """Copy of the retained evidence whose binding/receipt claim another architecture."""
    def change(name, update):
        path = evidence / name
        data = json.loads(path.read_bytes())
        update(data)
        path.write_text(json.dumps(data))
        manifest = json.loads((evidence / 'manifest.json').read_bytes())
        row = next(row for row in manifest['files'] if row['path'] == name)
        row.update(bytes=path.stat().st_size, sha256=descriptor.sha(path.read_bytes()))
        (evidence / 'manifest.json').write_text(json.dumps(manifest))
    change('private-image.json', lambda d: d['binding'].update(cudaArchitecture=arch))
    change('publisher/public/binding.json', lambda d: d.update(cudaArchitecture=arch))
    change('publisher/public/build-receipt.json',
           lambda d: d.update(cudaArchitecture=arch, flags=['-O3', '-std=c++17', '-arch=sm_' + arch,
                                                            '-I', '/src/vendor/pqb/grinder']))
    return evidence


class ArchitectureHelpers(unittest.TestCase):
    def test_default_is_86_and_flags_are_unchanged(self):
        self.assertEqual(descriptor.cuda_architecture(), '86')
        self.assertEqual(descriptor.expected_flags(), SM86_FLAGS)
        self.assertEqual(descriptor.expected_flags('89'), SM89_FLAGS)

    def test_unsupported_architectures_are_rejected(self):
        for bad in UNSUPPORTED:
            with self.subTest(arch=bad), self.assertRaises(ValueError):
                descriptor.cuda_architecture(bad)
            with self.subTest(arch=bad), self.assertRaises(ValueError):
                descriptor.expected_flags(bad)


class VerifyBuildArchitecture(unittest.TestCase):
    COMMIT = 'a' * 40

    def binding(self, arch):
        return {'solverCommit': self.COMMIT, 'status': 'HOLD', 'cudaArchitecture': arch}

    def test_matching_architecture_passes(self):
        build.check_binding(self.binding('86'), self.COMMIT)            # default stays sm86
        build.check_flags({'flags': SM86_FLAGS, 'cudaArchitecture': '86'})
        build.check_binding(self.binding('89'), self.COMMIT, '89')
        build.check_flags({'flags': SM89_FLAGS, 'cudaArchitecture': '89'}, '89')

    def test_mismatched_architecture_is_rejected_both_ways(self):
        for artifact, expected in (('86', '89'), ('89', '86')):
            flags = SM86_FLAGS if artifact == '86' else SM89_FLAGS
            with self.subTest(artifact=artifact, expected=expected):
                with self.assertRaisesRegex(ValueError, 'Installed binding differs'):
                    build.check_binding(self.binding(artifact), self.COMMIT, expected)
                with self.assertRaisesRegex(ValueError, 'Compiler flags differ'):
                    build.check_flags({'flags': flags, 'cudaArchitecture': expected}, expected)
                with self.assertRaisesRegex(ValueError, 'Build receipt architecture differs'):
                    build.check_flags({'flags': flags, 'cudaArchitecture': artifact}, expected)
        # An sm89 artifact cannot pass the default (sm86) verification by claiming its own arch.
        with self.assertRaises(ValueError):
            build.check_binding(self.binding('89'), self.COMMIT)
        with self.assertRaises(ValueError):
            build.check_flags({'flags': SM89_FLAGS, 'cudaArchitecture': '89'})

    def test_receipt_architecture_must_agree_with_flags_and_expectation(self):
        # Flags and binding say sm89, but the receipt's own field says sm86 (or is missing).
        for claimed in ('86', None, '8.9'):
            receipt = {'flags': SM89_FLAGS}
            if claimed is not None:
                receipt['cudaArchitecture'] = claimed
            with self.subTest(claimed=claimed), self.assertRaisesRegex(ValueError, 'Build receipt architecture differs'):
                build.check_flags(receipt, '89')

    def test_unsupported_expected_architecture_is_refused_before_any_output(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp) / 'out'
            for bad in UNSUPPORTED:
                with self.subTest(arch=bad), self.assertRaises(ValueError):
                    build.verify(Path(temp), out, self.COMMIT, 'refs/heads/codex/pqb-qualify-test', 1, bad)
                self.assertFalse(out.exists())
                with self.subTest(arch=bad), self.assertRaises(ValueError):
                    build.check_binding(self.binding(bad), self.COMMIT, bad)


class DescriptorArchitecture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.default = descriptor.prepare(EVIDENCE, REVIEW)

    def test_default_output_is_the_explicit_sm86_output(self):
        explicit = descriptor.prepare(EVIDENCE, REVIEW, '86')
        self.assertEqual(json.dumps(self.default, indent=2), json.dumps(explicit, indent=2))
        self.assertEqual(self.default['binding']['target'], 'aws-sm86')

    def test_sm86_evidence_is_rejected_when_89_is_expected(self):
        with self.assertRaises(ValueError):
            descriptor.prepare(EVIDENCE, REVIEW, '89')

    def test_sm89_evidence_passes_only_when_89_is_expected(self):
        with tempfile.TemporaryDirectory() as temp:
            evidence = rebound(Path(shutil.copytree(EVIDENCE, Path(temp) / 'evidence')), '89')
            value = descriptor.prepare(evidence, REVIEW, '89')
            self.assertEqual(value['binding']['target'], 'aws-sm89')
            self.assertEqual(value['status'], 'HOLD')
            self.assertEqual(value['solver'], self.default['solver'])
            with self.assertRaises(ValueError):
                descriptor.prepare(evidence, REVIEW)                     # default expects sm86

    def test_unsupported_expected_architecture_is_rejected(self):
        for bad in UNSUPPORTED:
            with self.subTest(arch=bad), self.assertRaises(ValueError):
                descriptor.prepare(EVIDENCE, REVIEW, bad)

    def test_an_evidence_package_claiming_an_unsupported_arch_is_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            evidence = rebound(Path(shutil.copytree(EVIDENCE, Path(temp) / 'evidence')), '90')
            for arch in ('86', '89'):
                with self.subTest(arch=arch), self.assertRaises(ValueError):
                    descriptor.prepare(evidence, REVIEW, arch)


class QualificationArchitecture(unittest.TestCase):
    def test_native_device_per_architecture(self):
        full = load('pqb_arch_full_unit', 'research/pqb-ranked/measure/run_full_unit.py')
        self.assertEqual(full.NATIVE_DEVICES, {'86': 'A10G', '89': 'RTX 4090'})
        self.assertEqual(full.cuda_architecture(), '86')
        for bad in UNSUPPORTED:
            with self.subTest(arch=bad), self.assertRaises(ValueError):
                full.cuda_architecture(bad)

    def test_unsupported_architecture_is_refused_before_the_one_shot_marker(self):
        full = load('pqb_arch_full_unit_run', 'research/pqb-ranked/measure/run_full_unit.py')
        image = load('pqb_arch_qualify_image', 'research/pqb-ranked/measure/qualify_image.py')
        with tempfile.TemporaryDirectory() as temp:
            for bad in UNSUPPORTED:
                with self.subTest(arch=bad):
                    with self.assertRaises(ValueError):
                        full.run(temp, Path(temp) / 'full', 'pinning', bad)
                    with self.assertRaises(ValueError):
                        image.run(temp, Path(temp) / 'image', 'pinning', bad)
                    self.assertFalse((Path(temp) / 'full').exists())
                    self.assertFalse((Path(temp) / 'image').exists())


if __name__ == '__main__':
    unittest.main()


class ComparisonArchitectureTest(unittest.TestCase):
    """compare_ranked.py takes the baseline and architecture from its caller, default v0.1.0/sm86."""

    def setUp(self):
        sys.path.insert(0, str(ROOT / 'research/pqb-ranked/measure'))
        self.addCleanup(sys.path.remove, str(ROOT / 'research/pqb-ranked/measure'))
        self.compare = load('compare_ranked_under_test', 'research/pqb-ranked/measure/compare_ranked.py')

    def test_defaults_keep_the_qualified_baseline_and_sm86(self):
        import inspect
        params = inspect.signature(self.compare.compare).parameters
        self.assertEqual(params['baseline_sha256'].default,
                         '0e811c59de2d36f66142a6f65393c55a64e0e37c7eb40df4251f86b713ef3d82')
        self.assertEqual(params['cuda_arch'].default, '86')
        self.assertIn('cuda_arch', self.compare.ARGUMENTS)

    def test_bad_architecture_or_baseline_is_refused_before_the_result_directory(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = Path(tmp) / 'samples'
            for arch in UNSUPPORTED:
                with self.assertRaises(ValueError):
                    self.compare.compare(Path(tmp), Path(tmp), result, 0, 'a' * 64, arch)
            for sha in ('', 'A' * 64, 'a' * 63, None):
                with self.assertRaises(ValueError):
                    self.compare.compare(Path(tmp), Path(tmp), result, 0, sha, '89')
            self.assertFalse(result.exists())


class ReleaseCheckArchitecture(unittest.TestCase):
    """check_pqb_release.py re-derives the proposal with the caller's architecture, default sm86."""

    def test_the_expected_architecture_is_forwarded_to_prepare(self):
        import subprocess
        from unittest import mock
        import check_pqb_release as release
        with tempfile.TemporaryDirectory() as temp:
            app = Path(temp) / 'app'
            app.mkdir()
            git = ['git', '-C', str(app), '-c', 'user.name=t', '-c', 'user.email=t@example.invalid']
            subprocess.run(git[:3] + ['init', '-q'], check=True)
            subprocess.run(git + ['commit', '-q', '--allow-empty', '-m', 'x'], check=True)
            commit = subprocess.check_output(['git', '-C', str(app), 'rev-parse', 'HEAD'], text=True).strip()
            proposal = Path(temp) / 'proposal.json'
            proposal.write_text(json.dumps({'binding': {'reviewedSourceCommit': 'b' * 40}}))
            for args, want in (((), '86'), (('89',), '89')):
                seen = []
                with mock.patch.object(release, 'prepare', lambda e, c, a='86': seen.append(a) or {}):
                    with self.subTest(arch=want), self.assertRaisesRegex(ValueError, 'Proposal differs'):
                        release.check(app, commit, Path(temp), proposal, Path(temp) / 'out', *args)
                self.assertEqual(seen, [want])
