"""Local rehearsal of the Phase 2 collection path (export_chunks.py -> exec-pod -> reassemble.py).

    python3 -I rehearse.py REPO WORKDIR CHUNK_BYTES [CHUNK_BYTES ...]

Builds a synthetic ~5 MB OUTDIR in run_in_pod.py's layout, runs export_chunks.py once per chunk
as a separate process (one exec-pod call each), stores each call's output in three capture forms,
reassembles each form with the reassemble.py CLI, then checks failure modes. Prints JSON.
"""
import base64, hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path

repo, work = Path(sys.argv[1]), Path(sys.argv[2])
sizes = [int(x) for x in sys.argv[3:]]
EXPORT = repo / 'ops/runpod-pqb-qualify/export_chunks.py'
REASM = repo / 'ops/runpod-pqb-qualify/reassemble.py'
sha = lambda b: hashlib.sha256(b).hexdigest()


def build(out):
    rnd = lambda n: os.urandom(n)
    files = {
        'units/round0/native.json.gz': rnd(4_600_000),       # incompressible, ~13x the 18 Nov 354 KB
        'units/round1/timing.tar.gz': rnd(400_000),          # ~5x the 18 Nov 73 KB
        'units/pinning/native.json.gz': rnd(60_000),
        'gate/result.json': json.dumps({'status': 'passed', 'cases': 14}).encode(),
        'comparison/samples/completion.json': json.dumps({'samples': 18}).encode(),
        'environment/nvidia-smi-q.txt': b'GPU 00000000:01:00.0\n    Product Name : NVIDIA GeForce RTX 4090\n' * 200,
        'environment/gpu.csv': b'NVIDIA GeForce RTX 4090, GPU-synthetic, 550.00, 8.9, 3120 MHz, 450.00 W\n',
        'logs/units.stdout.log': b'synthetic log line\n' * 5000,
        'logs/units.stderr.log': b'',
        'fetched-before.json': b'{}\n', 'fetched-after.json': b'{}\n', 'reverify.json': b'{"ok": true}\n',
        'result.json': json.dumps({'status': 'passed', 'synthetic': True, 'failedSteps': [], 'notRun': []}).encode(),
        'exit-code.txt': b'0\n',
    }
    for rel, data in files.items():
        p = out / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
    rows = ['%s  %s\n' % (sha(p.read_bytes()), p.relative_to(out).as_posix())
            for p in sorted(out.rglob('*')) if p.is_file() and p.name != 'SHA256SUMS']
    (out / 'SHA256SUMS').write_text(''.join(rows))
    return sum(p.stat().st_size for p in out.rglob('*') if p.is_file()), len(rows)


def exec_pod_json(stdout, duration_ms):
    """The exec-pod result text as the MCP tool returns it (pretty JSON, as seen on 2 Dec)."""
    return json.dumps(dict(durationMs=duration_ms, exitCode=0, stderr='', stdout=stdout, timedOut=False,
                           truncated=len(stdout.encode()) >= 1 << 20), indent=2)


def reassemble(out, captures, archive_sha=None):
    cmd = [sys.executable, '-I', str(REASM), '--out', str(out)]
    if archive_sha:
        cmd += ['--archive-sha256', archive_sha]
    t = time.perf_counter()
    done = subprocess.run(cmd + [str(c) for c in captures], capture_output=True, text=True)
    return dict(exit=done.returncode, seconds=round(time.perf_counter() - t, 3),
                stderr=done.stderr.strip()[-300:], summary=json.loads(done.stdout) if done.returncode == 0 else None)


report = dict(runs=[])
for size in sizes:
    base = work / ('cb-%d' % size)
    shutil.rmtree(base, ignore_errors=True)
    pod = base / 'pod' / 'result'
    pod.mkdir(parents=True)
    outdir_bytes, outdir_files = build(pod)
    calls, raws = [], []
    t0 = time.perf_counter()
    index, total = 0, None
    while total is None or index < total:
        t = time.perf_counter()
        done = subprocess.run([sys.executable, '-I', str(EXPORT), str(pod), '--chunk-bytes', str(size),
                               '--index', str(index)], capture_output=True, text=True)
        dt = time.perf_counter() - t
        assert done.returncode == 0, done.stderr
        if total is None:
            total = json.loads(done.stdout.splitlines()[0].split(' ', 1)[1])['total']
        calls.append(dict(index=index, seconds=round(dt, 4), stdoutBytes=len(done.stdout.encode())))
        raws.append((done.stdout, int(dt * 1000)))
        index += 1
    local_export = time.perf_counter() - t0
    archive_sha = (pod.parent / 'result.tar.gz.sha256').read_text().split()[0]   # the separate `cat` call
    archive_bytes = (pod.parent / 'result.tar.gz').stat().st_size

    forms = {}
    for form in ('raw', 'mcp-json', 'claude-code-spill'):
        d = base / ('captures-' + form)
        d.mkdir()
        paths = []
        for i, (stdout, ms) in enumerate(raws):
            if form == 'raw':      # operator saved stdout verbatim, inside wrapper noise
                text = ('[mcp__plugin_runpod_runpod__exec-pod id=synthetic index=%d]\nexitCode: 0\nstdout:\n%s'
                        '\nstderr: (empty)\ntruncated: false\n' % (i, stdout))
            elif form == 'mcp-json':
                text = exec_pod_json(stdout, ms)
            else:                  # Claude Code tool-results file for a result over 50,000 characters
                text = json.dumps({'text': exec_pod_json(stdout, ms)}, indent=2)
            p = d / ('capture-%03d.txt' % i)
            p.write_text(text)
            paths.append(p)
        forms[form] = dict(captureChars=[len(p.read_text()) for p in paths][:1] + [max(len(p.read_text()) for p in paths)],
                           over50kChars=sum(len(p.read_text()) > 50_000 for p in paths),
                           result=reassemble(base / ('local-' + form), paths, archive_sha))
    # Failure modes on the raw form.
    raw_paths = sorted((base / 'captures-raw').glob('capture-*.txt'))
    fail = {}
    fail['missing-chunk'] = reassemble(base / 'f-missing', raw_paths[:1] + raw_paths[2:], archive_sha)
    # Duplicate of chunk 1 with different bytes but a self-consistent chunk hash.
    m = re.search(r'QSB-CHUNK-BEGIN (\{.*\})\n(.*?)\nQSB-CHUNK-END', raw_paths[1].read_text(), re.S)
    header = json.loads(m.group(1))
    data = bytearray(base64.b64decode(''.join(m.group(2).split())))
    data[0] ^= 1
    header['chunkSha256'] = sha(bytes(data))
    dup = base / 'dup-different.txt'
    dup.write_text('QSB-CHUNK-BEGIN %s\n%s\nQSB-CHUNK-END %s\n' % (
        json.dumps(header, sort_keys=True), base64.b64encode(bytes(data)).decode(),
        json.dumps(dict(index=1, chunkSha256=header['chunkSha256']), sort_keys=True)))
    fail['duplicated-different-chunk'] = reassemble(base / 'f-dup', raw_paths + [dup], archive_sha)
    # Truncated capture, as exec-pod's cut at the output cap would leave it: END marker lost.
    trunc_dir = base / 'f-trunc-captures'
    trunc_dir.mkdir()
    tpaths = []
    for i, p in enumerate(raw_paths):
        q = trunc_dir / p.name
        text = p.read_text()
        q.write_text(text[:len(text) // 2] if i == 1 else text)
        tpaths.append(q)
    fail['truncated-chunk'] = reassemble(base / 'f-trunc', tpaths, archive_sha)
    # Truncated body but END marker kept (lines dropped from the middle).
    text = raw_paths[1].read_text().split('\n')
    q = trunc_dir / 'capture-001.txt'
    q.write_text('\n'.join(text[:5] + text[50:]))
    fail['truncated-body-markers-kept'] = reassemble(base / 'f-trunc2', tpaths, archive_sha)
    fail['wrong-archive-sha256'] = reassemble(base / 'f-wrongsha', raw_paths, '0' * 64)
    for k, v in fail.items():
        v['outCreated'] = (base / {'missing-chunk': 'f-missing', 'duplicated-different-chunk': 'f-dup',
                                   'truncated-chunk': 'f-trunc', 'truncated-body-markers-kept': 'f-trunc2',
                                   'wrong-archive-sha256': 'f-wrongsha'}[k]).exists()
    ok = forms['raw']['result']
    identical = ok['exit'] == 0 and all(
        (base / 'local-raw' / p.relative_to(pod)).read_bytes() == p.read_bytes() for p in pod.rglob('*') if p.is_file())
    secs = [c['seconds'] for c in calls]
    report['runs'].append(dict(
        chunkBytes=size, outdirBytes=outdir_bytes, outdirFiles=outdir_files, archiveBytes=archive_bytes,
        archiveSha256=archive_sha, chunks=total, firstCallSeconds=secs[0],
        laterCallSecondsMedian=sorted(secs[1:])[len(secs[1:]) // 2] if secs[1:] else None,
        laterCallSecondsMax=max(secs[1:]) if secs[1:] else None,
        stdoutBytesMax=max(c['stdoutBytes'] for c in calls), stdoutBytesTotal=sum(c['stdoutBytes'] for c in calls),
        localExportSeconds=round(local_export, 3), reassembledIdentical=identical, forms=forms, failureModes=fail))
print(json.dumps(report, indent=1))
