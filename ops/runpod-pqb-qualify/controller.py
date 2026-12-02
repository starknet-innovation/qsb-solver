#!/usr/bin/env python3
"""Local control plane for one-shot RunPod PQB pods: launch ledger, fixed-deadline deletion, cleanup.

The pod holds no provider credential, so it cannot delete itself. This controller runs on the
operator's machine, records each launch before the create call, deletes the pod at the fixed
deadline (or earlier on request) and verifies the deletion with a fresh GET (404) plus a complete
listing that no longer contains the pod id or its exact recorded name.

Stdlib only. See CONTROLLER.md for usage and for what it cannot protect against.

The API key is read from the environment variable RUNPOD_API_KEY at request time. It is never
written to the ledger, printed, put in argv or included in an error message.
"""
import argparse
import fcntl
import hashlib
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

# RunPod REST v2. Checked on 2026-12-02 against the official API reference:
#   https://docs.runpod.io/api-reference-v2/pods/list-pods       GET    /v2/pods
#   https://docs.runpod.io/api-reference-v2/pods/get-a-pod       GET    /v2/pods/{id}
#   https://docs.runpod.io/api-reference-v2/pods/terminate-a-pod DELETE /v2/pods/{id}
# Server "https://api.runpod.io", auth "Authorization: Bearer <api key>".
# DELETE: 204 (no body) on success; 404 "not found or not accessible"; 409 for cluster members;
#   401/403 auth; 429 rate limit. A terminated pod "no longer appears in listPods".
# GET /v2/pods/{id}: 200 pod, 404 not found. GET /v2/pods: {"pods": [...], "pagination":
#   {"nextCursor", "hasNextPage"}}, query cursor/limit (1-1000, default 1000); there is no name
#   filter, so the controller lists every page and matches names exactly itself.
# Queued creates (checked the same day, api-reference-v2 queued pods):
#   GET    /v2/queued-pods        {"queuedPods": [...], "pagination": {...}}, limit 1-100, every
#                                 status listed (QUEUED, DEPLOYED, FAILED, EXPIRED, CANCELLED);
#                                 a DEPLOYED item names the pod it created in `podId`.
#   DELETE /v2/queued-pods/{id}   cancel: it is never deployed; 204 even if already resolved. A pod
#                                 it already created is untouched (deleted as a pod instead).
# Tests replace API_BASE and the HTTP function; nothing in the tests reaches the network.
API_BASE = 'https://api.runpod.io/v2'
API_KEY_ENV = 'RUNPOD_API_KEY'
SCHEMA = 'qsb-runpod-pqb-launch/1'
REPO_ROOT = Path(__file__).resolve().parents[2]

OPEN_STATES = {'reserved', 'launched', 'unknown', 'cleanup-unverified'}
RESOLVED_STATES = {'deleted', 'absent'}
PENDING = 3                     # exit status: absent before the deadline, recheck required
RESOLVE_RESTARTS = 3
QUEUED_STATUSES = {'QUEUED', 'DEPLOYED', 'FAILED', 'EXPIRED', 'CANCELLED'}


def settled(entry):
    """Final: deleted, or found absent by a check made at or after the deadline. An earlier
    'absent' only means no pod was visible yet; an uncertain create can still appear, so the entry
    stays recheckable (and budgeted) until then."""
    if entry['state'] == 'deleted':
        return True
    return (entry['state'] == 'absent' and bool(entry.get('cleanup'))
            and entry['cleanup'].get('verifiedAt') is not None
            and entry['cleanup']['verifiedAt'] >= entry['deadline'])
LAUNCH_ID = re.compile(r'^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$')
POD_NAME = re.compile(r'^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$')
POD_ID = re.compile(r'^[A-Za-z0-9_-]{1,64}$')
IMAGE_REF = re.compile(r'^[^@\s]+@sha256:[0-9a-f]{64}$')
SECRET_KEY = re.compile(r'key|token|secret|password|passwd|auth|credential', re.I)
BODY_LIMIT = 16384
LIST_PAGE_LIMIT = 50
POLL_SECONDS = 30
BACKOFF_BASE = 5
BACKOFF_CAP = 60
DEFAULT_ATTEMPTS = 10


class Refused(Exception):
    """A precondition failed; nothing was changed."""


class Transient(Exception):
    """A network error, timeout, 429 or 5xx: retry with backoff."""


class Hard(Exception):
    """A response retrying will not fix (401, 403, 409, malformed body)."""


def key_fingerprint(key):
    """A non-secret identity for the API key: a salted, truncated SHA-256. RunPod documents no
    endpoint naming the team a key acts for, and /v2/account names the owner, so the account id
    alone cannot tell two team keys of one owner apart. The key itself is never stored."""
    return hashlib.sha256(b'qsb-runpod-controller-key-v1\0' + key.encode()).hexdigest()[:16]


def _failed(kind, message, evidence):
    error = kind(message)
    error.evidence = evidence                  # the failing response, redacted like any other
    return error


class MissingKey(Exception):
    pass


# ---------------------------------------------------------------- HTTP

class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):  # never forward the bearer token elsewhere
        return None


def urllib_http(method, url, headers, timeout=30):
    """Return (status, body text). HTTP error statuses are returned, transport errors raised."""
    opener = urllib.request.build_opener(_NoRedirect)
    request = urllib.request.Request(url, method=method, headers=headers)
    try:
        with opener.open(request, timeout=timeout) as response:
            return response.status, response.read().decode('utf-8', 'replace')
    except urllib.error.HTTPError as error:
        try:
            body = error.read().decode('utf-8', 'replace')
        except Exception:
            body = ''
        return error.code, body


class RunPodAPI:
    def __init__(self, http=urllib_http, base=None, env=None):
        self.http = http
        self.base = base or API_BASE
        self.env = os.environ if env is None else env

    def _key(self):
        key = self.env.get(API_KEY_ENV, '')
        if not key:
            raise MissingKey(f'{API_KEY_ENV} is not set')
        return key

    def scrub(self, text):
        key = self.env.get(API_KEY_ENV, '')
        text = str(text)
        return text.replace(key, '[REDACTED]') if key else text

    def request(self, method, path):
        key = self._key()
        headers = {'Authorization': 'Bearer ' + key, 'Accept': 'application/json',
                   'User-Agent': 'qsb-runpod-controller/1'}
        try:
            status, body = self.http(method, self.base + path, headers)
        except Exception as error:  # transport failure: never echo headers or the key
            raise Transient(f'{method} {path}: {type(error).__name__}: {self.scrub(error)}') from None
        return int(status), self.scrub(body or '')

    def evidence(self, method, path, status, body):
        return {'method': method, 'path': path, 'status': status, **redacted_body(body)}

    def delete_pod(self, pod_id):
        path = '/pods/' + urllib.parse.quote(pod_id, safe='')
        status, body = self.request('DELETE', path)
        record = self.evidence('DELETE', path, status, body)
        if status in (200, 202, 204, 404):
            return record
        raise _failed(Transient if status == 429 or status >= 500 else Hard,
                      f'DELETE {path}: HTTP {status}', record)

    def get_pod(self, pod_id):
        """Return (gone, evidence): gone is True only on 404."""
        path = '/pods/' + urllib.parse.quote(pod_id, safe='')
        status, body = self.request('GET', path)
        record = self.evidence('GET', path, status, body)
        if status == 404:
            return True, record
        if status == 200:
            return False, record
        raise _failed(Transient if status == 429 or status >= 500 else Hard,
                      f'GET {path}: HTTP {status}', record)

    def pod_name(self, pod_id):
        """(name, evidence) of a pod that exists; raises on 404 or any other failure."""
        pod, record = self.pod_record(pod_id)
        return pod['name'], record

    def pod_record(self, pod_id):
        """(pod body, evidence) of a pod that exists, with a string `name`; raises otherwise."""
        path = '/pods/' + urllib.parse.quote(pod_id, safe='')
        status, body = self.request('GET', path)
        record = self.evidence('GET', path, status, body)
        if status != 200:
            raise _failed(Transient if status == 429 or status >= 500 else Hard,
                          f'GET {path}: HTTP {status}', record)
        try:
            pod = json.loads(body)
            if not isinstance(pod, dict) or not isinstance(pod['name'], str):
                raise TypeError
        except (ValueError, KeyError, TypeError):
            raise _failed(Hard, f'GET {path}: malformed body', record) from None
        return pod, record

    def account_id(self):
        """The id of the account the key belongs to (GET /account; docs.runpod.io
        api-reference-v2/account/get-your-account, checked 2026-12-02). The email is not kept."""
        status, body = self.request('GET', '/account')
        if status == 429 or status >= 500:
            raise Transient(f'GET /account: HTTP {status}')
        if status != 200:
            raise Hard(f'GET /account: HTTP {status}')
        try:
            account = json.loads(body)['id']
            if not isinstance(account, str) or not account:
                raise TypeError
        except (ValueError, KeyError, TypeError):
            raise Hard('GET /account: malformed body') from None
        return account

    def _list_all(self, resource, key, limit, pages, item):
        """Every item on every page of a paginated listing, or raise: an incomplete or malformed
        listing never counts as clean. Each page's evidence is appended to `pages` as it arrives,
        so it survives a later failure. `item` turns one raw record into the kept fields, or
        raises TypeError for a record that cannot be trusted."""
        items, cursor = [], None
        for _ in range(LIST_PAGE_LIMIT):
            path = f'/{resource}?limit={limit}' + ('&cursor=' + urllib.parse.quote(cursor, safe='') if cursor else '')
            status, body = self.request('GET', path)
            pages.append(self.evidence('GET', path, status, body))
            if status == 429 or status >= 500:
                raise Transient(f'GET /{resource}: HTTP {status}')
            if status != 200:
                raise Hard(f'GET /{resource}: HTTP {status}')
            try:
                document = json.loads(body)
                page = document[key]
                pagination = document['pagination']
                # RunPod always returns pagination; without it a page cannot be known to be the last.
                if (not isinstance(page, list) or not isinstance(pagination, dict)
                        or not isinstance(pagination.get('hasNextPage'), bool)):
                    raise TypeError
                # A record without a usable id and name could be this launch's pod: never skip it.
                items.extend(item(record) for record in page)
            except (ValueError, KeyError, TypeError):
                raise Hard(f'GET /{resource}: malformed body') from None
            if not pagination.get('hasNextPage'):
                return items
            cursor = pagination.get('nextCursor')
            if not isinstance(cursor, str) or not cursor:
                raise Hard(f'GET /{resource}: hasNextPage without a non-empty string nextCursor')
        raise Transient(f'GET /{resource}: more than {LIST_PAGE_LIMIT} pages')

    def list_pods(self, pages=None):
        def item(p):
            if not isinstance(p, dict) or not _nonempty(p.get('id')) or not isinstance(p.get('name'), str):
                raise TypeError
            return {'id': p['id'], 'name': p['name'], 'status': p.get('status')}
        return self._list_all('pods', 'pods', 1000, [] if pages is None else pages, item)

    def list_queued_pods(self, pages=None):
        """Every queued create, whatever its status: QUEUED ones may still become a pod."""
        def item(q):
            if (not isinstance(q, dict) or not _nonempty(q.get('id')) or not isinstance(q.get('name'), str)
                    or q.get('status') not in QUEUED_STATUSES
                    or not (q.get('podId') is None or _nonempty(q.get('podId')))
                    or (q['status'] == 'DEPLOYED' and q.get('podId') is None)):
                raise TypeError
            return {'id': q['id'], 'name': q['name'], 'status': q['status'], 'podId': q.get('podId')}
        return self._list_all('queued-pods', 'queuedPods', 100, [] if pages is None else pages, item)

    def cancel_queued_pod(self, queued_id):
        path = '/queued-pods/' + urllib.parse.quote(queued_id, safe='')
        status, body = self.request('DELETE', path)
        record = self.evidence('DELETE', path, status, body)
        if status in (200, 202, 204, 404):
            return record
        raise _failed(Transient if status == 429 or status >= 500 else Hard,
                      f'DELETE {path}: HTTP {status}', record)


def _nonempty(value):
    return isinstance(value, str) and bool(value)


def _redact(value):
    if isinstance(value, dict):
        out = {}
        for k, v in value.items():
            if k == 'env' and isinstance(v, dict):
                out[k] = {name: '[redacted]' for name in v}
            elif SECRET_KEY.search(str(k)) and not isinstance(v, (dict, list)):
                out[k] = '[redacted]'
            else:
                out[k] = _redact(v)
        return out
    if isinstance(value, list):
        return [_redact(v) for v in value]
    return value


def redacted_body(body):
    """The response body for the ledger: pod env values and secret-named fields removed, capped."""
    digest = hashlib.sha256(body.encode()).hexdigest()
    try:
        text = json.dumps(_redact(json.loads(body)), sort_keys=True) if body.strip() else ''
    except ValueError:
        text = body
    result = {'body': text[:BODY_LIMIT], 'bodySha256': digest}
    if len(text) > BODY_LIMIT:
        result['bodyTruncated'] = True
    return result


# ---------------------------------------------------------------- ledger

def controller_sha256():
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def iso(epoch):
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(epoch))


def fsync_dir(directory):
    fd = os.open(directory, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _write_temp(directory, name, data):
    tmp = Path(directory) / f'.{name}.{os.getpid()}.tmp'
    with open(tmp, 'w') as stream:
        stream.write(json.dumps(data, indent=2, sort_keys=True) + '\n')
        stream.flush()
        os.fsync(stream.fileno())
    return tmp


class Ledger:
    """One JSON file per launch id; all mutations under a directory lock."""

    def __init__(self, directory, create=False):
        path = Path(directory).expanduser()
        resolved = path.resolve()
        if resolved == REPO_ROOT or REPO_ROOT in resolved.parents:
            raise Refused(f'ledger {resolved} is inside the repository checkout; keep receipts outside Git')
        if not path.is_dir():
            if not create:
                raise Refused(f'ledger directory {path} does not exist')
            path.mkdir(mode=0o700, parents=True)
        self.dir = path

    def path(self, launch_id):
        if not LAUNCH_ID.match(launch_id or ''):
            raise Refused('launch id must match ' + LAUNCH_ID.pattern)
        return self.dir / (launch_id + '.json')

    def lock(self):
        return _Lock(self.dir / '.ledger.lock')

    def load(self, launch_id):
        path = self.path(launch_id)
        if not path.exists():
            raise Refused(f'no ledger entry for launch id {launch_id}')
        return json.loads(path.read_text())

    def entries(self):
        return [json.loads(p.read_text()) for p in sorted(self.dir.glob('*.json'))]

    def create(self, entry):
        """Exclusive: os.link fails if the launch id was ever used; content is complete when visible."""
        final = self.path(entry['launchId'])
        tmp = _write_temp(self.dir, entry['launchId'], entry)
        try:
            os.link(tmp, final)
        except FileExistsError:
            raise Refused(f'launch id {entry["launchId"]} already exists in the ledger; never reuse one') from None
        finally:
            tmp.unlink()
        fsync_dir(self.dir)

    def save(self, entry):
        # Every save bumps the generation: cleanup commits only if nothing saved in between.
        entry['generation'] = entry.get('generation', 0) + 1
        final = self.path(entry['launchId'])
        tmp = _write_temp(self.dir, entry['launchId'], entry)
        os.replace(tmp, final)
        fsync_dir(self.dir)


class _Lock:
    def __init__(self, path):
        self.path = path

    def __enter__(self):
        self.fd = os.open(self.path, os.O_RDWR | os.O_CREAT, 0o600)
        fcntl.flock(self.fd, fcntl.LOCK_EX)
        return self

    def __exit__(self, *exc):
        fcntl.flock(self.fd, fcntl.LOCK_UN)
        os.close(self.fd)


def exposure_usd(entry, now):
    """Budget an entry still holds: its reservation while open (growing past the deadline), an
    upper-bound estimate from reservation to verified deletion once deleted, nothing if absent."""
    hourly = entry['hourlyUsd']
    if entry['state'] == 'absent' and settled(entry):
        return 0.0
    if entry['state'] == 'deleted':
        end = entry['cleanup']['verifiedAt']
        return max(0.0, hourly * (end - entry['reservedAt']) / 3600)
    return max(entry['reservedUsd'], hourly * (now - entry['reservedAt']) / 3600)


def event(entry, now, action, **details):
    entry.setdefault('events', []).append({'at': now, 'atIso': iso(now), 'action': action, **details})


# ---------------------------------------------------------------- controller

class Controller:
    def __init__(self, ledger, api=None, clock=time.time, sleep=time.sleep, out=None, err=None,
                 max_attempts=DEFAULT_ATTEMPTS):
        self.ledger = ledger
        self.api = api
        self.clock = clock
        self.sleep = sleep
        self.out = out or sys.stdout
        self.err = err or sys.stderr
        self.max_attempts = max_attempts

    def say(self, message):
        print(message, file=self.out, flush=True)

    def warn(self, message):
        print(message, file=self.err, flush=True)

    # -- reserve / attach / unknown

    def reserve(self, launch_id, pod_name, deadline, budget, hourly, image_ref):
        now = self.clock()
        if not IMAGE_REF.match(image_ref or ''):
            raise Refused('image reference must be by digest: ' + IMAGE_REF.pattern)
        if not POD_NAME.match(pod_name or ''):
            raise Refused('pod name must match ' + POD_NAME.pattern)
        if not (hourly > 0 and budget > 0):
            raise Refused('budget and hourly price must be positive')
        if deadline <= now:
            raise Refused(f'deadline {iso(deadline)} is not in the future (now {iso(now)})')
        reserved = hourly * (deadline - now) / 3600
        try:
            # Cleanup must use the account and key the pod is created with: another account's or
            # team's key sees an empty listing and 404s, which would read as a verified deletion.
            account = self.api.account_id()
            # A pod already carrying this name predates the launch: name matching would delete it.
            existing = sorted(p['id'] for p in self.api.list_pods() if p['name'] == pod_name)
            # So does a queued create with this name, whatever its status.
            existing += sorted('queued:' + q['id'] for q in self.api.list_queued_pods() if q['name'] == pod_name)
        except (Transient, Hard) as error:
            raise Refused(f'cannot read the RunPod account or pods for this key: {self.api.scrub(error)}') from None
        if existing:
            raise Refused(f'RunPod already has pod(s) or queued pod(s) {existing} named {pod_name}; choose a new name')
        with self.ledger.lock():
            others = self.ledger.entries()
            for other in others:
                if other['budgetUsd'] != budget:
                    raise Refused(f'ledger campaign cap is ${other["budgetUsd"]}, not ${budget}; '
                                  'use a new ledger directory for a new campaign')
                if other['podName'] == pod_name:
                    raise Refused(f'pod name {pod_name} is already recorded for launch {other["launchId"]}')
            held = sum(exposure_usd(other, now) for other in others)
            if held + reserved > budget:
                raise Refused(f'reservation ${reserved:.4f} plus ${held:.4f} already held by this ledger '
                              f'exceeds the ${budget} cap')
            entry = {
                'schema': SCHEMA, 'launchId': launch_id, 'podName': pod_name, 'imageRef': image_ref,
                'deadline': deadline, 'deadlineIso': iso(deadline),
                'budgetUsd': budget, 'hourlyUsd': hourly, 'reservedUsd': round(reserved, 6),
                'reservedAt': now, 'state': 'reserved', 'podId': None, 'discoveredPodIds': [],
                'cleanup': None, 'apiBase': self.api.base if self.api else API_BASE,
                'controllerSha256': controller_sha256(), 'accountId': account,
                'keyFingerprint': key_fingerprint(self.api._key()),
            }
            event(entry, now, 'reserve', heldByOthersUsd=round(held, 6))
            self.ledger.create(entry)
        self.say(f'reserved {launch_id} in RunPod account {account}: pod name {pod_name}, deadline {iso(deadline)}, '
                 f'${reserved:.4f} of ${budget} (${held:.4f} held by earlier entries)')
        return 0

    def attach(self, launch_id, pod_id):
        if not POD_ID.match(pod_id or ''):
            raise Refused('pod id must match ' + POD_ID.pattern)
        entry = self.ledger.load(launch_id)
        # Cleanup deletes the attached id unconditionally, so it must be this launch's pod: same
        # key and account as the reservation, and the reserved name at RunPod.
        if key_fingerprint(self.api._key()) != entry['keyFingerprint']:
            raise Refused('this API key is not the one the launch was reserved with')
        try:
            account = self.api.account_id()
            pod, evidence = self.api.pod_record(pod_id)
            name = pod['name']
        except (Transient, Hard) as error:
            raise Refused(f'cannot confirm pod {pod_id} at RunPod: {self.api.scrub(error)}; nothing '
                          f'attached. A pod named {entry["podName"]} is still found by name during cleanup') from None
        if account != entry['accountId']:
            raise Refused(f'this key belongs to account {account}, not {entry["accountId"]}')
        if name != entry['podName']:
            raise Refused(f'pod {pod_id} is named {name!r}, not the reserved {entry["podName"]!r}; '
                          'nothing attached (check the id)')
        # RunPod reports the image reference the pod was created with (`image`), not the bytes it
        # pulled. A reference by digest is content-addressed, so equality binds the pod to the
        # reserved image; a mismatch still attaches (cleanup must target the pod) but fails.
        image = pod.get('image')
        image_ok = image == entry['imageRef']
        now = self.clock()
        with self.ledger.lock():
            entry = self.ledger.load(launch_id)
            if entry['podId']:
                raise Refused(f'launch {launch_id} is already attached to pod {entry["podId"]}')
            if entry['state'] not in ('reserved', 'unknown', 'absent'):
                raise Refused(f'launch {launch_id} is {entry["state"]}; cannot attach')
            previous = entry['state']
            entry.update(podId=pod_id, state='launched', attachedAt=now, podImage=image,
                         podImageMatchesReserve=image_ok)
            event(entry, now, 'attach', podId=pod_id, previousState=previous, verifiedPod=evidence,
                  podImage=image, podImageMatchesReserve=image_ok)
            self.ledger.save(entry)
        if not image_ok:
            self.warn(f'IMAGE MISMATCH: pod {pod_id} reports image {image!r}, not the reserved '
                      f'{entry["imageRef"]}. It is attached so cleanup deletes it: run delete now and do not '
                      'run anything in it.')
            return 1
        if now >= entry['deadline']:
            self.warn(f'WARNING: attached after the deadline {iso(entry["deadline"])}; delete it now')
        self.say(f'attached {launch_id} to pod {pod_id}; start the watcher now (see CONTROLLER.md)')
        return 0

    def unknown(self, launch_id):
        now = self.clock()
        with self.ledger.lock():
            entry = self.ledger.load(launch_id)
            if entry['state'] != 'reserved':
                raise Refused(f'launch {launch_id} is {entry["state"]}; only a reserved launch can become unknown')
            entry['state'] = 'unknown'
            event(entry, now, 'unknown')
            self.ledger.save(entry)
        self.say(f'{launch_id} marked unknown: it stays counted against the budget. Do not retry the '
                 'create; run reconcile.')
        return 0

    # -- cleanup

    def _attempt(self, entry, known, record):
        """One pass. Returns verified; raises Transient or Hard. `record` is filled as each provider
        call completes, so a pass that fails part-way still leaves the evidence of what it did."""
        name = entry['podName']
        record.update(accountId=None, podIds=None, listBefore=[], queuedBefore=[], queuedCancels=[],
                      deletes=[], gets=[], listAfter=[], queuedAfter=[], remainingInList=None,
                      remainingQueued=None)
        try:
            if key_fingerprint(self.api._key()) != entry['keyFingerprint']:
                raise Hard('this API key is not the one the launch was reserved with (fingerprint '
                           f'{key_fingerprint(self.api._key())}, expected {entry["keyFingerprint"]}); '
                           'a key for another team or account cannot verify that pod is gone')
            account = record['accountId'] = self.api.account_id()
            if account != entry['accountId']:
                raise Hard(f'this key belongs to RunPod account {account}, but the launch was reserved in '
                           f'{entry["accountId"]}; its listing and 404s say nothing about that pod')
            # Queued creates first: a QUEUED one with this name is cancelled so it can never become
            # a pod, and a DEPLOYED one names the pod it made, which is then a target like any other.
            queued = [q for q in self.api.list_queued_pods(record['queuedBefore']) if q['name'] == name]
            for q in queued:
                if q['podId']:
                    known.add(q['podId'])
            for q in queued:
                if q['status'] == 'QUEUED':
                    record['queuedCancels'].append(self.api.cancel_queued_pod(q['id']))
            pods = self.api.list_pods(record['listBefore'])
            for pod in pods:
                if pod['name'] == name:
                    known.add(pod['id'])
            record['podIds'] = sorted(known)
            for pod_id in sorted(known):
                record['deletes'].append(self.api.delete_pod(pod_id))
            all_gone = True
            for pod_id in sorted(known):
                gone, evidence = self.api.get_pod(pod_id)
                record['gets'].append(evidence)
                all_gone = all_gone and gone
            pods_after = self.api.list_pods(record['listAfter'])
            queued_after = self.api.list_queued_pods(record['queuedAfter'])
        except (Transient, Hard) as error:
            record['failedCall'] = getattr(error, 'evidence', None)
            raise
        remaining = record['remainingInList'] = sorted(
            {p['id'] for p in pods_after if p['id'] in known or p['name'] == name})
        # Still queued (the cancel has not taken), or deployed into a pod this pass did not target:
        # either can become or be a billing pod, so the pass is not verified.
        pending = record['remainingQueued'] = sorted(
            q['id'] for q in queued_after if q['name'] == name
            and (q['status'] == 'QUEUED' or (q['podId'] and q['podId'] not in known)))
        for q in queued_after:
            if q['name'] == name and q['podId']:
                known.add(q['podId'])
        return all_gone and not remaining and not pending

    def resolve(self, launch_id, reason):
        """Delete every pod this entry owns (its id and exact-name matches) and verify.

        Returns 0 when settled, 3 when found absent before the deadline (pending: recheck at or
        after it), 1 when cleanup is unverified."""
        entry = self.ledger.load(launch_id)
        if settled(entry):
            self.say(f'{launch_id} already {entry["state"]}')
            return 0
        for _restart in range(RESOLVE_RESTARTS):
            seen = entry.get('generation', 0)
            known = set(entry.get('discoveredPodIds') or [])
            if entry['podId']:
                known.add(entry['podId'])
            started, errors, record, verified, attempts = self.clock(), [], None, False, 0
            for attempt in range(self.max_attempts):
                attempts = attempt + 1
                record = {}
                try:
                    verified = self._attempt(entry, known, record)
                    if verified:
                        break
                    errors.append({'attempt': attempts, 'at': self.clock(), 'error': 'not yet verified',
                                   'remainingInList': record['remainingInList']})
                except Transient as error:
                    errors.append({'attempt': attempts, 'at': self.clock(), 'error': self.api.scrub(error),
                                   'partial': record})
                except Hard as error:
                    errors.append({'attempt': attempts, 'at': self.clock(), 'error': self.api.scrub(error),
                                   'hard': True, 'partial': record})
                    break
                if attempt + 1 < self.max_attempts:
                    self.sleep(min(BACKOFF_BASE * 2 ** attempt, BACKOFF_CAP))
            now = self.clock()
            cleanup = {'reason': reason, 'startedAt': started, 'attempts': attempts, 'errors': errors,
                       'lastAttempt': record, 'verified': verified,
                       # The controller that made these provider calls, which may differ from the
                       # one that reserved the launch (recorded at reserve time).
                       'controllerSha256': controller_sha256(),
                       'controllerMatchesReserve': controller_sha256() == entry.get('controllerSha256'),
                       'verifiedAt': now if verified else None,
                       'verifiedAtIso': iso(now) if verified else None}
            with self.ledger.lock():
                current = self.ledger.load(launch_id)
                if current.get('generation', 0) != seen and settled(current):
                    # Another cleanup settled the entry while these calls ran. Its result is newer
                    # and final: keep it, and keep this pass's receipt in the history only.
                    current.setdefault('cleanupHistory', []).append(cleanup)
                    event(current, now, 'cleanup-superseded', previousGeneration=seen,
                          currentGeneration=current.get('generation', 0), state=current['state'],
                          verified=verified, attempts=attempts)
                    self.ledger.save(current)
                    self.say(f'{launch_id} already {current["state"]} by a concurrent cleanup; '
                             'this pass is kept as a superseded receipt')
                    return 0
                if current.get('generation', 0) != seen:
                    # attach or another cleanup saved the entry while these API calls ran (a new pod
                    # id, newly discovered pods, a new state): this result may not cover them.
                    # Record it, then clean up again from the current entry.
                    event(current, now, 'cleanup-restarted', previousGeneration=seen,
                          currentGeneration=current.get('generation', 0), state=current['state'],
                          podId=current['podId'], discoveredPodIds=current.get('discoveredPodIds'))
                    self.ledger.save(current)
                    entry = current
                    continue
                entry = current
                entry['discoveredPodIds'] = sorted(known)
                if verified:
                    state = 'deleted' if known else 'absent'
                else:
                    state = 'cleanup-unverified'
                # Every receipt is kept; `cleanup` only points at the latest one.
                entry.setdefault('cleanupHistory', []).append(cleanup)
                if settled(entry) and not verified:
                    event(entry, now, 'cleanup-attempt-after-resolution', attempts=attempts)
                else:
                    entry['state'] = state
                    entry['cleanup'] = cleanup
                    event(entry, now, 'cleanup', state=state, reason=reason, attempts=attempts)
                self.ledger.save(entry)
                final = entry['state']
            break
        else:
            self.warn(f'CLEANUP UNVERIFIED for {launch_id}: the entry kept changing during cleanup. '
                      'Run reconcile again.')
            return 1
        if final == 'deleted' or settled(entry):
            if known:
                how = f'pods {sorted(known)} deleted; verified by GET 404 and a complete listing'
            else:
                how = (f'no pod named {entry["podName"]} exists; verified by a complete listing only '
                       '(no pod id to GET)')
            self.say(f'{launch_id} {final}: {how} at {iso(now)}')
            return 0
        if final == 'absent':
            self.warn(f'PENDING {launch_id}: no pod named {entry["podName"]} at {iso(now)}, verified by a '
                      f'complete listing only. This is before the deadline {iso(entry["deadline"])}, so a '
                      'create may still appear: not settled. Run reconcile again at or after the deadline.')
            return PENDING
        self.warn(f'CLEANUP UNVERIFIED for {launch_id} (pod name {entry["podName"]}, ids {sorted(known)}). '
                  'It may still be billing. Delete it in the RunPod console now, then run reconcile.')
        return 1

    def delete(self, launch_id):
        entry = self.ledger.load(launch_id)
        if settled(entry):
            self.say(f'{launch_id} already {entry["state"]}')
            return 0
        return self.resolve(launch_id, 'operator-delete')

    def watch(self, launch_id, until=None):
        """Block until the fixed deadline (or `until`, which may only be earlier), then clean up."""
        entry = self.ledger.load(launch_id)
        deadline = entry['deadline'] if until is None else min(until, entry['deadline'])
        self.say(f'watching {launch_id}: deletion at {iso(deadline)}')
        while True:
            entry = self.ledger.load(launch_id)
            if entry['state'] == 'deleted':
                self.say(f'{launch_id} already {entry["state"]}; watcher exiting')
                return 0
            now = self.clock()
            if now >= deadline:
                break
            self.sleep(min(POLL_SECONDS, deadline - now))
        return self.resolve(launch_id, 'deadline')

    def reconcile(self, launch_id=None):
        entries = [self.ledger.load(launch_id)] if launch_id else self.ledger.entries()
        codes = [self.resolve(entry['launchId'], 'reconcile') for entry in entries if not settled(entry)]
        code = 1 if 1 in codes else PENDING if PENDING in codes else 0
        now = self.clock()
        held = sum(exposure_usd(e, now) for e in self.ledger.entries())
        status = {0: 'all settled', 1: 'UNRESOLVED entries remain',
                  PENDING: 'PENDING: absent before the deadline; reconcile again at or after it'}[code]
        self.say(f'reconcile: {status}; estimated exposure ${held:.4f} (estimate, not provider billing)')
        return code


# ---------------------------------------------------------------- CLI

def parser():
    p = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = p.add_subparsers(dest='command', required=True)

    def add(name, help_text):
        s = sub.add_parser(name, help=help_text)
        s.add_argument('--ledger', required=True, help='ledger directory outside the Git checkout')
        return s

    s = add('reserve', 'record a launch before the create call')
    s.add_argument('--launch-id', required=True)
    s.add_argument('--pod-name', required=True)
    s.add_argument('--deadline', required=True, type=int, help='absolute UNIX epoch seconds')
    s.add_argument('--budget-usd', required=True, type=float, help='campaign cap for this ledger')
    s.add_argument('--hourly-usd', required=True, type=float)
    s.add_argument('--image-ref', required=True, help='the image the pod is created with, REGISTRY/NAME@sha256:HEX')
    s = add('attach', 'record the pod id the create call returned')
    s.add_argument('--launch-id', required=True)
    s.add_argument('--pod-id', required=True)
    s = add('unknown', 'record a create whose outcome is uncertain')
    s.add_argument('--launch-id', required=True)
    for name, help_text in (('watch', 'delete at the fixed deadline and verify'),
                            ('delete', 'delete now and verify')):
        s = add(name, help_text)
        s.add_argument('--launch-id', required=True)
        s.add_argument('--max-attempts', type=int, default=DEFAULT_ATTEMPTS)
        if name == 'watch':
            s.add_argument('--now', type=int, default=None,
                           help='testing only: act at this epoch instead, if earlier; never extends the deadline')
    s = add('reconcile', 'resolve every open ledger entry (or one)')
    s.add_argument('--launch-id')
    s.add_argument('--max-attempts', type=int, default=DEFAULT_ATTEMPTS)
    return p


def main(argv=None, http=None, base=None, env=None, clock=time.time, sleep=time.sleep, out=None, err=None):
    out = out or sys.stdout
    err = err or sys.stderr
    args = parser().parse_args(argv)
    api = RunPodAPI(http=http or urllib_http, base=base, env=env)
    try:
        ledger = Ledger(args.ledger, create=args.command == 'reserve')
        attempts = getattr(args, 'max_attempts', DEFAULT_ATTEMPTS)
        if attempts < 1:
            raise Refused('--max-attempts must be at least 1')
        control = Controller(ledger, api=api, clock=clock, sleep=sleep, out=out, err=err, max_attempts=attempts)
        if args.command in ('reserve', 'attach', 'watch', 'delete', 'reconcile'):
            api._key()  # fail before blocking for hours, not at the deadline
        if args.command == 'reserve':
            return control.reserve(args.launch_id, args.pod_name, args.deadline, args.budget_usd, args.hourly_usd,
                                   args.image_ref)
        if args.command == 'attach':
            return control.attach(args.launch_id, args.pod_id)
        if args.command == 'unknown':
            return control.unknown(args.launch_id)
        if args.command == 'watch':
            return control.watch(args.launch_id, until=args.now)
        if args.command == 'delete':
            return control.delete(args.launch_id)
        return control.reconcile(args.launch_id)
    except (Refused, MissingKey) as error:
        print(f'refused: {api.scrub(error)}', file=err, flush=True)
        return 2


if __name__ == '__main__':
    sys.exit(main())
