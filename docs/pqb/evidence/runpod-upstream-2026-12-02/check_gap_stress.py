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
import gzip, json, sys
from collections import Counter


def rows(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


def check(path):
    problems, seen, control_mismatch = [], Counter(), 0
    for build, name, kind, start, count, r in rows(path):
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
    if any(b == 'grind20' for b, _ in seen) and not control_mismatch:
        problems.append('negative control never mismatched: the test did not reach the failure')
    if not any(k == 'refuse' for _, k in seen):
        problems.append('no refusal case ran')
    return problems, seen, control_mismatch


def main():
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
