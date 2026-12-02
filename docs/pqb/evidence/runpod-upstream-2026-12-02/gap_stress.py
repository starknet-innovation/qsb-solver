"""Stress test: adapted PQB grinder (emulation build) vs the independent reference, at 21-byte
(and, as a negative control, 20-byte) deletion-boundary spacing.

usage: python -I gap_stress.py REPO GAPDIR [--quick]
"""
import sys, json, random, time, re
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from math import comb
from pathlib import Path
W, G = Path(sys.argv[1]), Path(sys.argv[2])
QUICK = '--quick' in sys.argv
sys.path.insert(0, str(W / 'tests')); sys.path.insert(0, str(W / 'research/pqb-ranked/tests'))
import pqb_emulation as emu, reference
GATE = 4                       # ~12 gate hits per z-block: every subset's sighash is checked
WORK = G / 'work'; WORK.mkdir(exist_ok=True)

def variant(src, name, gate, shift_space=None):
    """Write a problem copy at another gate width; shift_space: re-place slots at that spacing."""
    lines = src.read_text().splitlines()
    out, base = [], None
    for ln in lines:
        p = ln.split()
        if p and p[0] == 'gate_bits':
            ln = 'gate_bits %d' % gate
        if p and p[0] == 'slot' and shift_space:
            if base is None: base = int(p[2])
            ln = 'slot %s %d' % (p[1], base + shift_space * int(p[1]))
        out.append(ln)
    path = WORK / (name + '.txt'); path.write_text('\n'.join(out) + '\n')
    return path

def bounds(prob, sub):
    return [prob['slot_offs'][s] - prob['slot_len'] * i for i, s in enumerate(sub)]

def geom(prob, sub):
    """max boundaries in a block window (o, o+63]; tight patterns seen."""
    b = bounds(prob, sub)
    per = defaultdict(int)
    for v in b:
        if v % 64: per[v // 64] += 1         # block o = 64q handles (o, o+63]; a boundary AT o is k0's
    mx = max(per.values()) if per else 0
    s = set(b); tags = set()
    for v in b:
        if v % 64 == 1 and v + 21 in s and v + 42 in s: tags.add('o+1,22,43')
        if v % 64 == 0 and v + 21 in s and v + 42 in s and v + 63 in s: tags.add('o,21,42,63')
        if v % 64 == 20 and v + 21 in s and v + 42 in s: tags.add('o+20,41,62')
    gaps = [y - x for x, y in zip(b, b[1:])]
    return mx, tags, min(gaps)

def run_case(binary, path, start, count, env=None):
    raw = path.read_bytes()
    code, log, hits = emu.run(binary, raw, ['--prefix-start', start, '--prefix-count', count], env)
    prob = reference.load(path)
    subs = reference.round_subsets_at(prob, start, count)
    if code != 0:
        return dict(status='exit%d' % code, err=log.strip().splitlines()[-1:], nsub=len(subs))
    rl = [x for x in log.splitlines() if x.startswith('@range ')]
    r = json.loads(rl[0][7:]) if len(rl) == 1 else {}
    r['batches'] = sum(1 for x in log.splitlines() if x.startswith('@batch '))
    want = reference.round_hits(prob, subs)
    bysub = lambda L: {k: sorted(v) for k, v in _group(L).items()}
    gw, gh = bysub(want), bysub(hits)
    bad = sorted(k for k in set(gw) | set(gh) if gw.get(k) != gh.get(k))
    g = [geom(prob, s) for s in subs]
    ok = (r.get('complete') and r.get('zblocks') == len(subs) and hits == want and r.get('hits') == len(want))
    four = {','.join(map(str, s)) for s, gg in zip(subs, g) if gg[0] >= 4}
    return dict(status='ok' if ok else 'MISMATCH', nsub=len(subs), want=len(want), got=len(hits),
                batches=r['batches'], maxblk=max(x[0] for x in g), n3=sum(x[0] == 3 for x in g),
                n4=len(four), tags=sorted(set().union(*[x[1] for x in g])), mingap=min(x[2] for x in g),
                bad=len(bad), bad_eq_four=(set(bad) == four), range=r)

def _group(lines):
    d = defaultdict(list)
    for ln in lines: d[ln.split()[0]].append(ln)
    return d

def find_run_prefix(prob, rng, run, residue, pos):
    """A prefix rank whose ranged completions include a subset with `run` consecutive slots at
    positions pos..pos+run-1 whose first boundary is = residue (mod 64)."""
    n, t, offs, sl = prob['n_slots'], prob['t'], prob['slot_offs'], prob['slot_len']
    cands = [s for s in range(pos, n - (t - pos)) if s + run - 1 < n - (t - pos - run) + 0
             and (offs[s] - sl * pos) % 64 == residue
             and all(offs[s + j + 1] - offs[s + j] == offs[s + 1] - offs[s] for j in range(run - 1))]
    if not cands: return None
    s = rng.choice(cands)
    before = sorted(rng.sample(range(0, s), pos)) if pos else []
    after_n = t - pos - run
    pool = list(range(s + run, n))
    if len(pool) < after_n: return None
    after = sorted(rng.sample(pool, after_n))
    sub = tuple(before + list(range(s, s + run)) + after)
    assert len(sub) == t and list(sub) == sorted(set(sub))
    return reference.subset_rank(sub[:-1], n - 1), sub

def cases_for(path, rng, nrand, nres):
    prob = reference.load(path)
    n, t = prob['n_slots'], prob['t']
    total = comb(n - 1, t - 1)
    cs = [('first', 0, 3, None), ('last', total - 150, 150, None)]
    for _ in range(nrand):
        cs.append(('random', rng.randrange(total - 4), rng.randint(1, 3), None))
    for r in range(64)[: nres]:                       # every boundary residue, runs of 4 (3 also covered)
        for pos in (0, rng.randint(1, t - 5), t - 4):  # run at the start, middle, ending at the completion
            f = find_run_prefix(prob, rng, 4, r, pos)
            if f: cs.append(('run4 r=%d pos=%d' % (r, pos), f[0], 1, None))
    for s0 in (0, n // 2 - t // 2, n - t):            # all t slots consecutive (prefix + completion)
        sub = tuple(range(s0, s0 + t)); cs.append(('allrun s0=%d' % s0, reference.subset_rank(sub[:-1], n - 1), 1, None))
    cs.append(('multibatch first', 0, 6 if QUICK else 14, {'QG_NZ_MAX': '256'}))
    f = find_run_prefix(prob, rng, 4, 0, t - 4)
    if f: cs.append(('multibatch run', max(0, f[0] - 12), 25, {'QG_NZ_MAX': '256'}))
    return cs

def main():
    t0 = time.time()
    rng = random.Random(20261202)
    import os
    src = lambda k, d: G / 'src' / os.environ.get(k, d)
    S21, S20, SCUR = src('SRC21', 'grind21.cu'), src('SRC20', 'grind20.cu'), src('SRCCUR', 'grind_6ad5b68.cu')
    print('sources:', S21.name, S20.name, SCUR.name)   # explicit copies: the worktree may move under us
    g21 = emu.build(S21); g20 = emu.build(S20); cur = emu.build(SCUR)
    old = W / 'research/pqb-ranked/tests/fixtures'
    probs = {
        'v1_round0': variant(G / 'fix/round0.txt', 'v1_round0_g%d' % GATE, GATE),
        'v1_round1': variant(G / 'fix/round1.txt', 'v1_round1_g%d' % GATE, GATE),
        'old_round0': variant(old / 'round0.txt', 'old_round0_g%d' % GATE, GATE),
        'old_round1': variant(old / 'round1.txt', 'old_round1_g%d' % GATE, GATE),
        'gap20_round0': variant(G / 'fix/round0.txt', 'gap20_round0_g%d' % GATE, GATE, shift_space=30),
    }
    plan = []
    nr, ns = (4, 8) if QUICK else (40, 64)
    for name in ('v1_round0', 'v1_round1'):
        plan += [('grind21', g21, name, c) for c in cases_for(probs[name], rng, nr, ns)]
    for name in ('old_round0', 'old_round1'):
        cs = cases_for(probs[name], rng, nr // 2, ns // 4)
        plan += [('grind21', g21, name, c) for c in cs] + [('unchanged', cur, name, c) for c in cs[:6]]
    plan += [('grind20', g20, 'gap20_round0', c) for c in cases_for(probs['gap20_round0'], rng, nr // 4, ns)]
    plan += [('unchanged', cur, 'v1_round0', ('refuse', 0, 1, None)), ('grind21', g21, 'gap20_round0', ('refuse', 0, 1, None))]
    with ProcessPoolExecutor(max_workers=12) as ex:
        futs = [(b, name, c, ex.submit(run_case, bin_, probs[name], c[1], c[2], c[3])) for b, bin_, name, c in plan]
        res = []
        for b, name, c, f in futs:
            r = f.result(); res.append((b, name, c[0], c[1], c[2], r))
    with open(G / os.environ.get('OUT', 'gap_stress_results.jsonl'), 'w') as f:
        for x in res: f.write(json.dumps(x[:5] + (x[5],), default=str) + '\n')
    agg = defaultdict(lambda: defaultdict(int))
    for b, name, kind, s, cnt, r in res:
        a = agg[(b, name)]
        a['ranges'] += 1; a['subsets'] += r['nsub']; a[r['status']] += 1
        if 'want' in r:
            a['hits_ref'] += r['want']; a['hits_got'] += r['got']; a['n3blk'] += r['n3']; a['n4blk'] += r['n4']
            a['bad_subsets'] += r['bad']; a['bad_eq_four_ranges'] += r['bad_eq_four']
            a['maxblk'] = max(a['maxblk'], r['maxblk']); a['mingap'] = min(a.get('mingap', 999), r['mingap'])
            a['multibatch'] += (r['batches'] or 0) > 1
            for tg in r['tags']: a['tag ' + tg] += 1
    for k, a in agg.items(): print(k, dict(a))
    for b, name, kind, s, cnt, r in res:
        if kind == 'refuse' or r['status'] != 'ok':
            if b == 'grind20' and r['status'] == 'MISMATCH': continue
            print('NOTE', b, name, kind, s, cnt, {k: r.get(k) for k in ('status', 'err', 'nsub', 'n4', 'bad')})
    print('elapsed %.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
