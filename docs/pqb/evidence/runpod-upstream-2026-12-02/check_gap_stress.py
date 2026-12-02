"""Strict pass/fail over a gap_stress.py results file (.jsonl or .jsonl.gz). Exits 1 on any
unexpected result, so automation need not read gap_stress.py's own NOTE lines.

usage: python3 -I check_gap_stress.py RESULTS [RESULTS ...]

Each row is [build, problem_set, kind, start, count, result]. Expectations:
- `refuse` cases exit 4 with "slots too close" (the kernel declines spacing it does not support);
- `grind20` is the 20-byte negative control: it must mismatch somewhere, and a range must
  mismatch exactly when it contains a block with four boundaries (`bad` > 0, `bad_eq_four`);
- every other case is a positive control: status `ok`, complete hit set (`got == want`), no
  bad subset and no block with four boundaries.
"""
import gzip, hashlib, json, sys
from collections import Counter

# The complete plan of a full (not --quick) gap_stress.py run: cases per (build, problem set, kind).
# A file with any other inventory, including a truncated one, fails.
EXPECTED = {
    ('grind21', 'v1_round0', 'range'): 239, ('grind21', 'v1_round1', 'range'): 207,
    ('grind21', 'old_round0', 'range'): 27, ('grind21', 'old_round1', 'range'): 28,
    ('grind21', 'gap20_round0', 'refuse'): 1,
    ('unchanged', 'old_round0', 'range'): 6, ('unchanged', 'old_round1', 'range'): 6,
    ('unchanged', 'v1_round0', 'refuse'): 1,
    ('grind20', 'gap20_round0', 'range'): 113,
}
# sha256 of the sorted case identities [build, problem set, kind, start, count] of that plan, one
# JSON array per line. Both retained result files have exactly these 628 distinct cases.
PLAN_CASES = 628
PLAN_SHA256 = '1ecf8562cc72772391728679f4c294efcd198831d50ea595bddf17820b75eb7a'


def rows(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


def check(path):
    problems, seen, control_mismatch, inventory, ids = [], Counter(), 0, Counter(), []
    for build, name, kind, start, count, r in rows(path):
        ids.append(json.dumps([build, name, kind, start, count]))
        inventory[(build, name, 'refuse' if kind == 'refuse' else 'range')] += 1
        seen[(build, 'refuse' if kind == 'refuse' else r.get('status'))] += 1
        where = f'{build} {name} {kind} {start}+{count}: {r.get("status")}'
        if kind == 'refuse':
            if r.get('status') != 'exit4' or 'slots too close' not in (r.get('err') or []):
                problems.append('refusal expected, got ' + where)
        elif build == 'grind20':
            if not r.get('bad_eq_four'):
                problems.append('control bad subsets are not exactly the four-boundary ones: ' + where)
            if r.get('status') == 'MISMATCH':
                control_mismatch += 1
                if not r.get('bad'):
                    problems.append('control mismatched without a four-boundary block: ' + where)
            elif r.get('status') != 'ok' or r.get('bad') or r.get('got') != r.get('want'):
                problems.append('control range unexpected: ' + where)
        elif (r.get('status') != 'ok' or r.get('got') != r.get('want') or r.get('bad')
              or r.get('n4') or not r.get('bad_eq_four')):
            problems.append('positive case failed: ' + where)
    if len(set(ids)) != len(ids):
        problems.append('%d duplicate case identities' % (len(ids) - len(set(ids))))
    plan = hashlib.sha256('\n'.join(sorted(ids)).encode()).hexdigest()
    if len(ids) != PLAN_CASES or plan != PLAN_SHA256:
        problems.append('case identities differ from the full plan (%d cases, sha256 %s)' % (len(ids), plan))
    if dict(inventory) != EXPECTED:
        problems.append('case inventory differs from the full plan: %s' % sorted(
            (k, inventory.get(k, 0), EXPECTED.get(k, 0)) for k in set(inventory) | set(EXPECTED)
            if inventory.get(k, 0) != EXPECTED.get(k, 0)))
    if not control_mismatch:
        problems.append('negative control never mismatched: the test did not reach the failure')
    if not any(k == 'refuse' for _, k in seen):
        problems.append('no refusal case ran')
    return problems, seen, control_mismatch


def main():
    if len(sys.argv) < 2:
        print('usage: check_gap_stress.py RESULTS [RESULTS ...]  (no results given)')
        print('FAIL')
        sys.exit(2)
    failed = False
    for path in sys.argv[1:]:
        problems, seen, mism = check(path)
        print(path, dict(sorted(seen.items())), 'control mismatches:', mism)
        for p in problems:
            print('  FAIL', p)
        failed |= bool(problems)
    print('FAIL' if failed else 'PASS')
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
