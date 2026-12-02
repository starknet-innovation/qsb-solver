"""Fetch the committed qualification inputs and tools into a pod, by commit and hash. Runs in the pod.

    python3 -I fetch_inputs.py --commit SHA40 --plan REPO_PATH --plan-commit SHA40 \
        --plan-sha256 HEX OUT

The candidate image has Python but no Git, and it is qualified unchanged, so the pod cannot clone.
This program downloads, from the fixed public repository starknet-innovation/qsb-solver over
https://raw.githubusercontent.com:

  1. the fetch plan at --plan-commit (the commit that added it, written by stage_inputs.py plan),
     and checks its SHA-256 against --plan-sha256 and that its sourceCommit is --commit;
  2. every file the plan lists, at --commit, and checks each SHA-256.

Only when everything matches does it create OUT (which must not exist), write each file
exclusively at its planned path, then OUT/plan.json (the plan bytes) and, last,
OUT/fetch-receipt.json (commits, plan path and hash, every file with its hash and URL). Any HTTP
error, mismatch or unsafe path exits non-zero before OUT is created: nothing is claimed.

Bootstrap: this file is itself listed in the plan. The operator first fetches it alone at --commit
and asserts its SHA-256 against the value in the committed plan (README.md gives the one-line
python3 -c), then runs it. Python stdlib only. No credentials are used or needed.
"""
import argparse
import hashlib
import json
import os
import re
import sys
import time
import urllib.request
from pathlib import Path, PurePosixPath

PLAN_FORMAT = 'qsb-pqb-runpod-fetch-plan-v1'
RECEIPT_FORMAT = 'qsb-pqb-runpod-fetch-receipt-v1'
REPOSITORY = 'starknet-innovation/qsb-solver'          # fixed: never a parameter
RAW = 'https://raw.githubusercontent.com/%s/%s/%s'
RESERVED = ('plan.json', 'fetch-receipt.json')
REQUIRED = ('tools/run_in_pod.py', 'tools/export_chunks.py', 'tools/fetch_inputs.py')
COMMIT = re.compile(r'[0-9a-f]{40}')
HEX64 = re.compile(r'[0-9a-f]{64}')
MAX_BYTES = 64 << 20
TIMEOUT_SECONDS = 60


class FetchError(Exception):
    pass


def safe_path(value, what='path'):
    if not isinstance(value, str) or not value or '\\' in value or '\0' in value:
        raise FetchError('unsafe %s: %r' % (what, value))
    if PurePosixPath(value).is_absolute() or any(p in ('', '.', '..') for p in value.split('/')):
        raise FetchError('unsafe %s: %r' % (what, value))
    return value


def raw_url(commit, path):
    return RAW % (REPOSITORY, commit, safe_path(path))


def http_fetch(url):
    """The bytes at url; any non-200 status, redirect off raw.githubusercontent.com or oversize body fails."""
    try:
        with urllib.request.urlopen(url, timeout=TIMEOUT_SECONDS) as response:
            if response.status != 200 or not response.geturl().startswith('https://raw.githubusercontent.com/'):
                raise FetchError('%s: HTTP %s from %s' % (url, response.status, response.geturl()))
            data = response.read(MAX_BYTES + 1)
    except FetchError:
        raise
    except Exception as error:  # noqa: BLE001  urllib raises several unrelated types
        raise FetchError('%s: %s: %s' % (url, type(error).__name__, error))
    if len(data) > MAX_BYTES:
        raise FetchError('%s: larger than %d bytes' % (url, MAX_BYTES))
    return data


def parse_plan(raw, commit):
    try:
        plan = json.loads(raw)
    except ValueError as error:
        raise FetchError('plan is not JSON: %s' % error)
    if not isinstance(plan, dict) or plan.get('format') != PLAN_FORMAT:
        raise FetchError('not a %s plan' % PLAN_FORMAT)
    if plan.get('repository') != REPOSITORY:
        raise FetchError('plan names repository %r, not %s' % (plan.get('repository'), REPOSITORY))
    if plan.get('sourceCommit') != commit:
        raise FetchError('plan sourceCommit %r is not --commit %s' % (plan.get('sourceCommit'), commit))
    files = plan.get('files')
    if not isinstance(files, list) or not files:
        raise FetchError('plan lists no files')
    paths = []
    for entry in files:
        if not isinstance(entry, dict) or set(entry) != {'path', 'repoPath', 'sha256'}:
            raise FetchError('invalid plan entry: %r' % (entry,))
        safe_path(entry['path'])
        safe_path(entry['repoPath'], 'repository path')
        if not isinstance(entry['sha256'], str) or not HEX64.fullmatch(entry['sha256']):
            raise FetchError('invalid SHA-256 for %s' % entry['path'])
        if entry['path'] in RESERVED:
            raise FetchError('reserved path in plan: ' + entry['path'])
        paths.append(entry['path'])
    if paths != sorted(set(paths)):
        raise FetchError('plan paths are not sorted and unique')
    prefixes = {'/'.join(p.split('/')[:i]) for p in paths for i in range(1, p.count('/') + 1)}
    if prefixes & set(paths):
        raise FetchError('a plan path is also a directory of another path')
    missing = sorted(set(REQUIRED) - set(paths))
    if missing:
        raise FetchError('plan does not list %s' % missing)
    return plan


def fetch(commit, plan_path, plan_commit, plan_sha256, out, fetcher=http_fetch, now=time.time):
    """Fetch, verify, then write OUT. Returns the receipt. Raises FetchError with OUT untouched."""
    for value, pattern, what in ((commit, COMMIT, '--commit'), (plan_commit, COMMIT, '--plan-commit'),
                                 (plan_sha256, HEX64, '--plan-sha256')):
        if not isinstance(value, str) or not pattern.fullmatch(value):
            raise FetchError('invalid ' + what)
    safe_path(plan_path, 'plan path')
    out = Path(out)
    if os.path.lexists(out):
        raise FetchError('%s exists: fetching is one-shot; never merge into an earlier fetch' % out)
    plan_url = raw_url(plan_commit, plan_path)
    raw = fetcher(plan_url)
    if hashlib.sha256(raw).hexdigest() != plan_sha256:
        raise FetchError('plan at %s does not have the expected SHA-256' % plan_url)
    plan = parse_plan(raw, commit)
    started = now()
    contents, rows = {}, []
    for entry in plan['files']:
        url = raw_url(commit, entry['repoPath'])
        data = fetcher(url)
        digest = hashlib.sha256(data).hexdigest()
        if digest != entry['sha256']:
            raise FetchError('%s at %s has SHA-256 %s, the plan says %s' % (entry['repoPath'], commit, digest,
                                                                           entry['sha256']))
        contents[entry['path']] = data
        rows.append(dict(path=entry['path'], repoPath=entry['repoPath'], sha256=digest, url=url))
    receipt = dict(format=RECEIPT_FORMAT, repository=REPOSITORY, sourceCommit=commit, planCommit=plan_commit,
                   planPath=plan_path, planSha256=plan_sha256, planUrl=plan_url, files=rows,
                   fetchedAt=started, completedAt=now(),
                   fetcherSha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    out.mkdir()                                    # FileExistsError if it appeared meanwhile
    for path, data in contents.items():
        target = out / path
        target.parent.mkdir(parents=True, exist_ok=True)
        write_new(target, data)
    write_new(out / 'plan.json', raw)
    write_new(out / 'fetch-receipt.json', (json.dumps(receipt, indent=1, sort_keys=True) + '\n').encode())
    return receipt


def write_new(path, data):
    with open(path, 'xb') as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())


def main(argv=None, fetcher=http_fetch):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--commit', required=True, help='commit A: every listed file is fetched at it')
    parser.add_argument('--plan', required=True, help='repository path of the committed fetch plan')
    parser.add_argument('--plan-commit', required=True, help='commit B, which contains the plan')
    parser.add_argument('--plan-sha256', required=True)
    parser.add_argument('out', type=Path)
    args = parser.parse_args(argv)
    try:
        receipt = fetch(args.commit, args.plan, args.plan_commit, args.plan_sha256, args.out, fetcher=fetcher)
    except (FetchError, OSError) as error:
        print('fetch failed: %s' % error, file=sys.stderr)
        return 1
    print(json.dumps(dict(status='fetched', out=str(args.out), sourceCommit=receipt['sourceCommit'],
                          files=len(receipt['files']),
                          receiptSha256=hashlib.sha256((args.out / 'fetch-receipt.json').read_bytes()).hexdigest())))
    return 0


if __name__ == '__main__':
    sys.exit(main())
