"""Ranked emulation of our grinder on current pqb v1 (e99da3d) round problems: unchanged (gap 22) vs gap-21 check."""
import sys, json
from math import comb
from pathlib import Path
W, FIX, SRC21 = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
sys.path.insert(0, str(W / 'tests')); sys.path.insert(0, str(W / 'research/pqb-ranked/tests'))
import pqb_emulation as emu, reference
cur = emu.build()
g21 = emu.build(SRC21)
SMALL = {'QG_NZ_MAX': '256'}
def rep(log):
    l = [x for x in log.splitlines() if x.startswith('@range ')]
    return json.loads(l[0][7:]) if len(l) == 1 else None
def rounds(binary, name, start, count, env=None):
    raw = (FIX / (name + '.txt')).read_bytes()
    code, log, hits = emu.run(binary, raw, ['--prefix-start', start, '--prefix-count', count], env)
    if code != 0:
        return ('exit', code, log.strip().splitlines()[-1] if log.strip() else '')
    r = rep(log); prob = reference.load(FIX / (name + '.txt'))
    subs = reference.round_subsets_at(prob, start, count)
    want = reference.round_hits(prob, subs)
    adj = sum(1 for s in subs if any(b - a == 1 for a, b in zip(s, s[1:])))
    ok = r and r['complete'] and r['zblocks'] == len(subs) and hits == want and r['hits'] == len(want)
    return ('ok' if ok else 'MISMATCH', len(subs), adj, len(want), len(hits))
cases = [('round0', 0, 3, None), ('round0', comb(108, 7) - 60, 60, None), ('round0', 12345678901, 9, SMALL),
         ('round1', 0, 2, None), ('round1', comb(100, 8) - 80, 80, None), ('round1', 98765432109, 7, SMALL)]
print('unchanged (22):', [rounds(cur, *c[:3], c[3]) for c in cases[:1] + cases[3:4]])
res = [(c[0], c[1], rounds(g21, *c[:3], c[3])) for c in cases]
for r in res: print('gap21', r)
all_ok = all(r[2][0] == 'ok' for r in res)
print('ALL_OK' if all_ok else 'FAIL')
# Added after the 2 December run, which printed ALL_OK: fail the process too.
sys.exit(0 if all_ok else 1)
