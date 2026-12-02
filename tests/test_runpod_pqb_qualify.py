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
export = load('export_chunks')
reassembly = load('reassemble')
BINARY = emu.build()
COMMIT = 'ab' * 20
IMAGE = 'ghcr.io/example/qsb-solver@sha256:' + 'cd' * 32

NVIDIA_SMI = r'''
import os,sys
if sys.argv[1]=='-q':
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


class Fixture:
    """An installed worker, staged public inputs, a committed-style manifest and stand-ins."""

    def __init__(self, root, arch='89', binary=None):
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
        oci = root / 'oci-identity.json'
        oci.write_text(json.dumps(dict(format='qsb-pqb-oci-identity-v1', imageDigest=IMAGE.split('@')[1])))
        self.inputs = root / 'inputs'
        self.stage_inputs(oci)
        self.arch = arch

    def stage_inputs(self, oci):
        text = staging.stage(ROOT, self.worker / 'binding.json', oci, self.inputs, comparison_script=self.compare)
        self.write_manifest(text)

    def write_manifest(self, text=None):
        text = staging.listing(self.inputs) if text is None else text
        self.manifest = self.root / 'inputs.SHA256SUMS'
        self.manifest.write_text(text)
        self.manifest_sha = hashlib.sha256(text.encode()).hexdigest()

    def runner(self, out, *, units_mode='pass', **overrides):
        units, fixture = self.units, self

        class Stand(pod.Runner):
            def units_argv(self, deadline):
                return [sys.executable, units, self.gate, self.out / 'units', deadline, self.cuda_arch, units_mode]
        args = dict(inputs=self.inputs, manifest=self.manifest, manifest_sha256=self.manifest_sha,
                    baseline=self.baseline, baseline_sha256=sha256(self.baseline),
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
        self.fx = Fixture(self.root)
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
        self.assertIn('VBIOS', (self.out / 'environment/nvidia-smi-q.txt').read_text())
        for name in ('gate', 'units', 'comparison'):
            self.assertTrue((self.out / 'logs' / (name + '.invocation.json')).is_file())
        # The units argv carries the expected architecture through to qualify_all.
        argv = json.loads((self.out / 'logs/units.invocation.json').read_text())['argv']
        self.assertEqual(argv[5], '89')
        # Nothing executed wrote into the staged inputs (no bytecode, no stray files).
        self.assertEqual(json.loads((self.out / 'manifest-after.json').read_text())['status'], 'passed')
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
        (self.fx.inputs / 'gate/expected.json').write_text(json.dumps(expected))
        staging.write_gate_sums(self.fx.inputs / 'gate')
        self.fx.write_manifest()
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
        shutil.rmtree(self.root / 'opt-qsb-pqb')
        shutil.rmtree(self.root / 'bin')
        shutil.rmtree(self.fx.inputs)
        self.fx = Fixture(self.root, binary=emu.build(source))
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
        argv = ['--inputs', str(self.fx.inputs), '--manifest', str(self.fx.manifest),
                '--manifest-sha256', self.fx.manifest_sha, '--baseline', str(self.fx.baseline),
                '--baseline-sha256', sha256(self.fx.baseline), '--deadline', str(int(time.time()) + 10000),
                '--image-ref', IMAGE, '--source-commit', COMMIT, '--cuda-arch', '89', str(self.out)]
        with redirect_stderr(io.StringIO()) as err:
            self.assertEqual(pod.main(argv, worker=self.fx.worker, nvidia_smi=str(self.fx.nvidia_smi)), 2)
        self.assertIn('one-shot', err.getvalue())
        self.assertEqual([p.name for p in self.out.iterdir()], ['earlier.txt'])   # untouched

    def test_tampered_input_before_the_run(self):
        with open(self.fx.inputs / 'gate/fixtures/pin.txt', 'ab') as stream:
            stream.write(b'\n')
        status = self.fx.runner(self.out).run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertIn('differ from the input manifest', steps['environment']['error'])
        self.assertEqual(json.loads((self.out / 'manifest-before.json').read_text())['changed'],
                         ['gate/fixtures/pin.txt'])
        self.assertEqual(result['notRun'], ['gate', 'units', 'comparison', 'reverify'])

    def test_tampered_input_during_the_run(self):
        status = self.fx.runner(self.out, units_mode='tamper').run()
        result, steps = self.receipt(status)
        self.assertEqual(status, 1)
        self.assertEqual(steps['units']['status'], 'passed')
        self.assertEqual(steps['comparison']['status'], 'passed')
        self.assertEqual(steps['reverify']['status'], 'failed')
        self.assertEqual(json.loads((self.out / 'manifest-after.json').read_text())['changed'],
                         ['gate/expected.json'])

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

    def test_the_comparison_script_must_take_the_baseline_and_architecture_explicitly(self):
        # The committed compare_ranked.py takes both from the caller, so it passes the preflight.
        source = (ROOT / 'research/pqb-ranked/measure/compare_ranked.py').read_text()
        self.assertEqual(pod.comparison_compatibility(source, sha256(self.fx.baseline), '89'), [])
        # A script that binds its own baseline and device (as before 2 December) is refused before compute.
        old = 'BASELINE_SHA = "%s"\nassert "A10G"\n' % ('0' * 64)
        self.assertTrue(pod.comparison_compatibility(old, 'a' * 64, '89'))
        (self.fx.inputs / 'comparison/compare_ranked.py').write_text(old)
        self.fx.write_manifest()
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


class CliTest(unittest.TestCase):
    def test_arguments_are_validated_before_the_marker(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'out'
            base = ['--inputs', tmp, '--manifest', tmp, '--manifest-sha256', 'a' * 64, '--baseline', tmp,
                    '--baseline-sha256', 'b' * 64, '--deadline', '1794400000', '--image-ref', IMAGE,
                    '--source-commit', COMMIT, str(out)]
            for flag, bad in (('--deadline', '+3600'), ('--image-ref', 'ghcr.io/x:latest'),
                              ('--baseline-sha256', 'B' * 64), ('--cuda-arch', '90')):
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


if __name__ == '__main__':
    unittest.main()
