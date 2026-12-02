"""Verify upstream pqb's CUDA grinder on every visible GPU with public synthetic inputs.

usage: python3 driver.py PQB_CHECKOUT GRIND_BINARY OUT_DIR NGPU SECONDS REPS [VERIFY_LIMIT]

1. kat:   upstream's known-answer self-test (fleet.grinder_kat / kat_command / check_kat):
          every GPU must report exactly the precomputed hit set of every round problem.
2. bench: a throwaway lock's real packets (cloudcli._synthetic_packets). REPS interleaved
          repetitions of pin, round0, round1; every GPU grinds the same stage at once for
          SECONDS. Rounds use --queue with disjoint prefix ranges per GPU (exhaustive mode),
          pinning upstream's random draws. Rate per GPU from @batch lines after the first two
          (warm-up): sum(z) * tries_per_z / sum(wall_ms). Gate-hit count vs expectation.
          Hits re-derived with gpu.import_hits (first VERIFY_LIMIT per GPU per run).
Writes OUT_DIR/results.json and keeps every log and hit file.
"""
import json, math, os, subprocess, sys, time, traceback

repo, exe, out, ngpu, secs, reps = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), \
    float(sys.argv[5]), int(sys.argv[6])
limit = int(sys.argv[7]) if len(sys.argv) > 7 else 400
sys.path.insert(0, os.path.join(repo, 'pqb', 'src'))
from pqb import fleet, gpu, cloudcli  # noqa: E402

os.makedirs(out, exist_ok=True)
res = {'started': time.time(), 'ngpu': ngpu, 'seconds': secs, 'reps': reps,
       'verify_limit': limit, 'kat': None, 'bench': [], 'errors': []}


def save():
    with open(os.path.join(out, 'results.json'), 'w') as f:
        json.dump(res, f, indent=1, default=str)


def log(*a):
    print(time.strftime('%H:%M:%S'), *a, flush=True)


# ---- 1. known-answer self-test --------------------------------------------------------------
try:
    kd = os.path.join(out, 'kat')
    os.makedirs(kd, exist_ok=True)
    kats = fleet.grinder_kat()
    for name, data in fleet.kat_files(kats).items():
        p = os.path.join(kd, name)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'wb') as f:
            f.write(data)
    os.symlink(os.path.abspath(exe), os.path.join(kd, 'grind'))
    fleet.REMOTE = kd
    t0 = time.time()
    raw = subprocess.run(['bash', '-c', fleet.kat_command(ngpu, len(kats))],
                         capture_output=True, timeout=len(kats) * (fleet.KAT_SECONDS + 30) + 120).stdout
    with open(os.path.join(kd, 'raw.txt'), 'wb') as f:
        f.write(raw)
    try:
        fleet.check_kat(kats, ngpu, raw)
        ok, err = True, None
    except Exception as e:  # noqa: BLE001
        ok, err = False, str(e)
    res['kat'] = {'ok': ok, 'error': err, 'problems': len(kats),
                  'known_hits': [len(k['want']) for k in kats],
                  'tracks': [k['prob']['track'] for k in kats], 'gate_bits': fleet.KAT_GATE,
                  'seconds': round(time.time() - t0, 1)}
    log('kat', res['kat'])
except Exception:  # noqa: BLE001
    res['kat'] = {'ok': False, 'error': traceback.format_exc()}
    log('kat crashed', res['kat']['error'])
save()

# ---- 2. rates --------------------------------------------------------------------------------
_lock, packets = cloudcli._synthetic_packets(['pin', 'round0', 'round1'])
stages = []
for p in packets:
    prob = gpu.problem_from_packet(p)
    d = os.path.join(out, 'bench', prob['track'])
    os.makedirs(d, exist_ok=True)
    gpu.write_problem(prob, os.path.join(d, 'P.json'))
    with open(os.path.join(d, 'packet.json'), 'w') as f:
        json.dump(p, f, default=str)
    st = {'track': prob['track'], 'dir': d, 'packet': p, 'prob': prob,
          'tpz': prob['K'] * prob['npts'] * prob['nenc'] * prob['H']}
    if p['kind'] != 'pinning':
        led = fleet.RoundLedger(prob['n_slots'], prob['t'], chunks=1)
        st['prefixes'] = led.prefixes
    stages.append(st)
log('stages', [(s['track'], s['tpz'], s.get('prefixes')) for s in stages])


def run_stage(st, rep):
    d, procs = st['dir'], []
    for g in range(ngpu):
        h, lg = os.path.join(d, 'h.%d.%d.txt' % (rep, g)), os.path.join(d, 'log.%d.%d.txt' % (rep, g))
        args = [exe, '--problem', os.path.join(d, 'P.json'), '--hits', h, '--seconds', str(secs)]
        if 'prefixes' in st:
            # disjoint ranges, a different slice each repetition
            share = st['prefixes'] // (ngpu * reps)
            lo = (rep * ngpu + g) * share
            q, dn = os.path.join(d, 'q.%d.%d.txt' % (rep, g)), os.path.join(d, 'd.%d.%d.txt' % (rep, g))
            with open(q, 'w') as f:
                f.write('%d %d\n' % (lo, lo + share))
            args += ['--queue', q, '--done', dn]
        env = dict(os.environ, CUDA_VISIBLE_DEVICES=str(g))
        procs.append((g, h, lg, subprocess.Popen(args, stdout=open(lg, 'w'), stderr=subprocess.STDOUT, env=env)))
    rows = []
    for g, h, lg, pr in procs:
        try:
            rc = pr.wait(timeout=secs + 180)
        except subprocess.TimeoutExpired:
            pr.kill()
            rc = 'killed'
        batches, lost, other = [], [], []
        for ln in open(lg, errors='replace'):
            if ln.startswith('@batch'):
                batches.append(json.loads(ln[len('@batch'):]))
            elif ln.startswith('@lost'):
                lost.append(ln.strip())
        steady = batches[2:] if len(batches) > 4 else batches
        z = sum(int(b['z']) for b in steady)
        wall = sum(float(b['wall_ms']) for b in steady) / 1e3
        gpu_s = sum(float(b['gpu_ms']) for b in steady) / 1e3
        ztot = sum(int(b['z']) for b in batches)
        trials = ztot * st['tpz']
        nh = sum(1 for ln in open(h) if ln.strip()) if os.path.exists(h) else 0
        row = {'track': st['track'], 'rep': rep, 'gpu': g, 'rc': rc, 'batches': len(batches),
               'rate': (z * st['tpz'] / wall) if wall else None,
               'rate_gpu_ms': (z * st['tpz'] / gpu_s) if gpu_s else None,
               'trials': trials, 'hits': nh, 'expected_hits': trials / 2 ** 24, 'lost': lost}
        # re-derive hits with pqb itself
        try:
            if nh:
                _best, stats = gpu.import_hits(st['packet'], h, limit=limit)
                row['verified'] = stats['checked']
                row['full_solutions_in_checked'] = stats['full_solutions']
            else:
                row['verified'] = 0
        except Exception as e:  # noqa: BLE001
            row['verify_error'] = str(e)[:300]
        rows.append(row)
        log(st['track'], 'rep', rep, 'gpu', g, 'rate %.3fG' % ((row['rate'] or 0) / 1e9),
            'hits', nh, 'exp %.0f' % row['expected_hits'], 'verified', row.get('verified'),
            row.get('verify_error', ''), 'rc', rc)
    return rows


for rep in range(reps):
    for st in stages:
        try:
            res['bench'] += run_stage(st, rep)
        except Exception:  # noqa: BLE001
            res['errors'].append(traceback.format_exc())
            log('stage crashed', res['errors'][-1])
        save()

res['finished'] = time.time()
save()
log('DONE')
