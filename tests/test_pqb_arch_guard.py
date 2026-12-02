"""The PQB worker's GPU architecture guard: the handler refuses before starting the grinder unless
every visible GPU reports the binary's compute capability. No GPU: nvidia-smi is faked."""
import base64
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tests'))
sys.path.insert(0, str(ROOT / 'worker/pqb'))
import pqb_emulation as emu  # noqa: E402
import pqb_handler as handler  # noqa: E402

COMMIT = 'ab' * 20


def event():
    raw = emu.problem('pin', gate_bits=24)
    return {'input': {'protocol': 'pqb-v1', 'stage': 'pinning', 'attempt': 0,
                      'searchVersion': 'pqb-ranked-v2', 'problemBase64': base64.b64encode(raw).decode(),
                      'problemSha256': hashlib.sha256(raw).hexdigest(), 'manifestHash': 'cd' * 32,
                      'kernelCommit': COMMIT}}


class ArchitectureGuardTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        # A stand-in grinder that records it ran and completes nothing: the guard tests only need to
        # know whether it was started.
        (self.root / 'grind').write_text('#!/bin/sh\ntouch "$0.started"\nexit 1\n')
        (self.root / 'grind').chmod(0o755)
        for name in ('pqb_handler.py', 'pqb_ranges.py'):
            (self.root / name).write_bytes((ROOT / 'worker/pqb' / name).read_bytes())
        self.popen = []
        real = subprocess.Popen

        def recorded(command, *args, **kwargs):
            self.popen.append(command[0])
            return real(command, *args, **kwargs)

        guard = patch.object(handler.subprocess, 'Popen', recorded)
        guard.start()
        self.addCleanup(guard.stop)

    def bind(self, arch):
        files = {n: hashlib.sha256((self.root / n).read_bytes()).hexdigest() for n in handler.REQUIRED}
        binding = {'format': 'qsb-pqb-candidate-v1', 'status': 'HOLD', 'solverCommit': COMMIT, 'files': files}
        if arch is not None:
            binding['cudaArchitecture'] = arch
        (self.root / 'binding.json').write_text(json.dumps(binding))

    def grind_started(self):
        return (self.root / 'grind.started').exists() or str(self.root / 'grind') in self.popen

    def run_with(self, arch, output, evidence=None):
        self.bind(arch)
        return handler.handler(event(), root=self.root, gpu_query=lambda: output, evidence_directory=evidence)

    def refused(self, arch, output, message):
        evidence = self.root / 'evidence'
        with self.assertRaisesRegex(handler.ArchitectureRefused, message):
            self.run_with(arch, output, evidence)
        self.assertFalse(self.grind_started())
        self.assertFalse(evidence.exists())           # refused before any work directory exists

    def test_matching_architecture_runs_the_grinder(self):
        for arch, output in (('86', '8.6\n'), ('89', '8.9\n'), ('89', '8.9\n8.9\n8.9\n8.9\n'),
                             ('86', '8.6')):
            (self.root / 'grind.started').unlink(missing_ok=True)
            out = self.run_with(arch, output)
            self.assertTrue(self.grind_started(), (arch, output))
            # the stand-in grinder fails: the guard passing is not a completion
            self.assertEqual((out['status'], out['checkpoint']), ('failed', 'requires-verification-or-resume'))

    def test_sm86_binary_on_an_rtx_4090_is_refused(self):
        self.refused('86', '8.9\n', 'binary is sm_86, visible GPUs report compute capability 8.9')

    def test_sm89_binary_on_an_a10g_is_refused(self):
        self.refused('89', '8.6\n', 'binary is sm_89, visible GPUs report compute capability 8.6')

    def test_other_architectures_are_refused(self):
        for output in ('8.0\n', '9.0\n', '12.0\n', '7.5\n'):
            self.refused('86', output, 'binary is sm_86')

    def test_mixed_gpus_are_refused(self):
        self.refused('86', '8.6\n8.9\n', 'report compute capability 8.6, 8.9')
        self.refused('89', '8.9\n8.6\n8.9\n', 'report compute capability 8.9, 8.6, 8.9')

    def test_empty_or_unparsable_output_is_refused(self):
        for output in ('', '\n', '8.6\n\n8.6\n', '86\n', '8,6\n', '[N/A]\n', 'compute_cap\n8.6\n',
                       '8.6.1\n', '08.6\n', 'No devices were found\n', b'8.6\n', None):
            self.refused('86', output, 'unreadable compute capability')

    def test_a_failing_query_is_refused(self):
        def broken():
            raise OSError('no driver')
        self.bind('86')
        with self.assertRaisesRegex(handler.ArchitectureRefused, 'compute capability query failed: OSError'):
            handler.handler(event(), root=self.root, gpu_query=broken)
        self.assertFalse(self.grind_started())

    def test_the_default_query_runs_nvidia_smi_and_refuses_its_failures(self):
        self.bind('86')
        cases = ((FileNotFoundError(2, 'No such file'), 'nvidia-smi query failed: FileNotFoundError'),
                 (subprocess.TimeoutExpired(handler.GPU_QUERY, 30), 'nvidia-smi query failed: TimeoutExpired'),
                 (SimpleNamespace(returncode=9, stdout='8.6\n'), 'nvidia-smi exited with status 9'),
                 (SimpleNamespace(returncode=0, stdout=''), 'unreadable compute capability'),
                 (SimpleNamespace(returncode=0, stdout='8.9\n'), 'binary is sm_86'))
        for outcome, message in cases:
            calls = []

            def run(command, **kwargs):
                calls.append(command)
                if isinstance(outcome, BaseException):
                    raise outcome
                return outcome

            with patch.object(handler.subprocess, 'run', run), \
                    self.assertRaisesRegex(handler.ArchitectureRefused, message):
                handler.handler(event(), root=self.root)
            self.assertEqual(calls, [['nvidia-smi', '--query-gpu=compute_cap', '--format=csv,noheader']])
            self.assertFalse(self.grind_started())
        with patch.object(handler.subprocess, 'run', return_value=SimpleNamespace(returncode=0, stdout='8.6\n')):
            handler.handler(event(), root=self.root)
        self.assertTrue(self.grind_started())

    def test_binding_must_name_a_built_architecture(self):
        for arch in (None, '', '80', '90', 86, '8.6', ['86'], 'sm_86'):
            self.bind(arch)
            with self.assertRaisesRegex(ValueError, 'Invalid PQB release binding'):
                handler.release_binding(self.root)
            with self.assertRaisesRegex(ValueError, 'Invalid PQB release binding'):
                handler.handler(event(), root=self.root, gpu_query=lambda: '8.6\n')
            self.assertFalse(self.grind_started())

    def test_retained_v0_2_0_bindings_name_sm86(self):
        # Every retained binding names the architecture of its own evidence set: the sm89
        # candidate's under docs/pqb/evidence/sm89-*, the v0.2.0 (sm86) ones everywhere else.
        root = ROOT / 'docs/pqb/evidence'
        bindings = sorted(root.glob('**/binding.json'))
        self.assertTrue(any(not p.relative_to(root).parts[0].startswith('sm89-') for p in bindings))
        for path in bindings:
            expected = '89' if path.relative_to(root).parts[0].startswith('sm89-') else '86'
            self.assertEqual(json.loads(path.read_text())['cudaArchitecture'], expected, path)


if __name__ == '__main__':
    unittest.main()
