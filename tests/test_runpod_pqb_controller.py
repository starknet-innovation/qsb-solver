"""The local RunPod launch controller against an in-memory fake API. No network, no RunPod calls."""
import importlib.util
import io
import json
import tempfile
import unittest
import urllib.parse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('runpod_controller', ROOT / 'ops/runpod-pqb-qualify/controller.py')
ctl = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ctl)

KEY = 'rpa_TESTKEY_0123456789abcdef'
BASE = 'https://fake.invalid/v2'
T0 = 1_800_000_000
IMAGE = 'ghcr.io/example/qsb-solver@sha256:' + '7e' * 32


class FakeRunPod:
    """Pods by id; `script` maps (method, kind) to a list of overrides consumed one per call:
    an int status, an Exception to raise, or None for normal behaviour."""

    def __init__(self, pods=(), page_size=1000):
        self.pods = {p['id']: dict(p) for p in pods}
        self.script = {}
        self.calls = []
        self.page_size = page_size
        self.sticky_get_200 = set()
        self.account = 'acct-launch'
        self.on_list = None             # called before answering a listing (to simulate races)
        self.queued = {}                # queued creates by id
        self.cancel_ignored = set()     # queued ids whose cancel answers 204 but changes nothing

    def queued_call(self, method, parsed):
        kind = 'qlist' if parsed.path == '/queued-pods' else 'queued'
        queue = self.script.get((method, kind))
        if queue:
            override = queue.pop(0)
            if isinstance(override, tuple):
                return override
            if isinstance(override, int):
                return override, json.dumps({'error': 'scripted'})
        if kind == 'qlist':
            return 200, json.dumps({'queuedPods': [self.queued[i] for i in sorted(self.queued)],
                                    'pagination': {'nextCursor': None, 'hasNextPage': False}})
        queued_id = urllib.parse.unquote(parsed.path.rsplit('/', 1)[1])
        assert method == 'DELETE'
        if queued_id not in self.queued:
            return 404, json.dumps({'error': 'not found'})
        if self.queued[queued_id]['status'] == 'QUEUED' and queued_id not in self.cancel_ignored:
            self.queued[queued_id]['status'] = 'CANCELLED'
        return 204, ''

    def __call__(self, method, url, headers):
        assert url.startswith(BASE), url
        assert headers['Authorization'] == 'Bearer ' + KEY
        parsed = urllib.parse.urlparse(url[len(BASE):])
        self.calls.append((method, parsed.path))
        if parsed.path == '/account':
            return 200, json.dumps({'id': self.account, 'email': 'someone@example.invalid'})
        if parsed.path == '/queued-pods' or parsed.path.startswith('/queued-pods/'):
            return self.queued_call(method, parsed)
        kind = 'list' if parsed.path == '/pods' else 'pod'
        if kind == 'list' and self.on_list:
            hook, self.on_list = self.on_list, None
            hook()
        queue = self.script.get((method, kind))
        if queue:
            override = queue.pop(0)
            if isinstance(override, Exception):
                raise override
            if isinstance(override, tuple):
                return override
            if isinstance(override, int):
                return override, json.dumps({'error': 'scripted', 'echo': KEY})
        if kind == 'list':
            query = urllib.parse.parse_qs(parsed.query)
            start = int(query.get('cursor', ['0'])[0])
            ids = sorted(self.pods)
            page = [self.pods[i] for i in ids[start:start + self.page_size]]
            more = start + self.page_size < len(ids)
            return 200, json.dumps({'pods': page, 'pagination': {
                'nextCursor': str(start + self.page_size) if more else None, 'hasNextPage': more}})
        pod_id = urllib.parse.unquote(parsed.path.rsplit('/', 1)[1])
        if method == 'DELETE':
            if pod_id not in self.pods:
                return 404, json.dumps({'error': 'not found'})
            if pod_id not in self.sticky_get_200:
                del self.pods[pod_id]
            return 204, ''
        if pod_id in self.pods:
            return 200, json.dumps({**self.pods[pod_id], 'env': {'SOMETHING': KEY}})
        return 404, json.dumps({'error': 'not found'})


class Clock:
    def __init__(self, now=T0):
        self.now = now
        self.sleeps = []

    def __call__(self):
        return self.now

    def sleep(self, seconds):
        self.sleeps.append(seconds)
        self.now += seconds


class ControllerTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.ledger = Path(self.tmp.name) / 'ledger'
        self.clock = Clock()
        self.api = FakeRunPod([{'id': 'other1', 'name': 'someone-elses-pod', 'status': 'RUNNING'}])
        self.out, self.err = io.StringIO(), io.StringIO()

    def tearDown(self):
        self.tmp.cleanup()

    def run_cli(self, *argv):
        return ctl.main(list(argv[:1]) + ['--ledger', str(self.ledger)] + list(argv[1:]), http=self.api,
                        base=BASE, env={ctl.API_KEY_ENV: KEY}, clock=self.clock, sleep=self.clock.sleep,
                        out=self.out, err=self.err)

    def entry(self, launch_id='l1'):
        return json.loads((self.ledger / f'{launch_id}.json').read_text())

    def reserve(self, launch_id='l1', name='qsb-pqb-l1', minutes=90, budget='5', hourly='0.89'):
        return self.run_cli('reserve', '--launch-id', launch_id, '--pod-name', name,
                            '--deadline', str(T0 + minutes * 60), '--budget-usd', budget, '--hourly-usd', hourly,
                            '--image-ref', IMAGE)

    def launch(self, launch_id='l1', name='qsb-pqb-l1', pod_id='pod1', **kw):
        self.assertEqual(self.reserve(launch_id, name, **kw), 0)
        self.api.pods[pod_id] = {'id': pod_id, 'name': name, 'status': 'RUNNING', 'image': IMAGE}
        self.assertEqual(self.run_cli('attach', '--launch-id', launch_id, '--pod-id', pod_id), 0)

    # -- reserve

    def test_reserve_records_reservation(self):
        self.assertEqual(self.reserve(), 0)
        entry = self.entry()
        self.assertEqual(entry['state'], 'reserved')
        self.assertAlmostEqual(entry['reservedUsd'], 0.89 * 1.5)
        # Only the account identity and the name check: no pod is touched.
        self.assertEqual([c for c in self.api.calls if c[1] not in ('/pods', '/queued-pods')],
                         [('GET', '/account')])
        self.assertEqual({m for m, p in self.api.calls if p == '/queued-pods'}, {'GET'})
        self.assertEqual({m for m, p in self.api.calls if p == '/pods'}, {'GET'})
        self.assertEqual(self.entry()['keyFingerprint'], ctl.key_fingerprint(KEY))
        self.assertNotIn(KEY, json.dumps(self.entry()))

    def test_reserve_over_budget_refused(self):
        self.assertEqual(self.reserve(minutes=600, budget='5', hourly='0.89'), 2)
        self.assertFalse((self.ledger / 'l1.json').exists())
        self.assertIn('exceeds', self.err.getvalue())

    def test_open_entries_count_against_campaign_cap(self):
        self.assertEqual(self.reserve('l1', 'n1', minutes=180, budget='5', hourly='0.89'), 0)  # 2.67
        self.assertEqual(self.run_cli('unknown', '--launch-id', 'l1'), 0)
        self.assertEqual(self.reserve('l2', 'n2', minutes=180, budget='5', hourly='0.89'), 2)
        self.assertEqual(self.reserve('l2', 'n2', minutes=90, budget='5', hourly='0.89'), 0)
        self.assertEqual(self.reserve('l3', 'n3', minutes=90, budget='6', hourly='0.89'), 2)  # cap mismatch

    def test_past_deadline_refused(self):
        self.assertEqual(self.run_cli('reserve', '--launch-id', 'l1', '--pod-name', 'n', '--deadline', str(T0),
                                      '--budget-usd', '5', '--hourly-usd', '1', '--image-ref', IMAGE), 2)
        self.assertIn('not in the future', self.err.getvalue())

    def test_duplicate_launch_id_refused(self):
        self.assertEqual(self.reserve('l1', 'n1'), 0)
        before = (self.ledger / 'l1.json').read_bytes()
        self.assertEqual(self.reserve('l1', 'n2'), 2)
        self.assertIn('already exists', self.err.getvalue())
        self.assertEqual((self.ledger / 'l1.json').read_bytes(), before)

    def test_duplicate_pod_name_refused(self):
        self.assertEqual(self.reserve('l1', 'same'), 0)
        self.assertEqual(self.reserve('l2', 'same'), 2)

    def test_ledger_inside_repository_refused(self):
        code = ctl.main(['reserve', '--ledger', str(ROOT / 'ops/runpod-pqb-qualify/ledger'), '--launch-id', 'x',
                         '--pod-name', 'n', '--deadline', str(T0 + 60), '--budget-usd', '5', '--hourly-usd', '1', '--image-ref', IMAGE],
                        http=self.api, base=BASE, env={ctl.API_KEY_ENV: KEY}, clock=self.clock,
                        out=self.out, err=self.err)
        self.assertEqual(code, 2)
        self.assertFalse((ROOT / 'ops/runpod-pqb-qualify/ledger').exists())

    # -- attach / unknown

    def test_attach_twice_refused(self):
        self.launch()
        self.assertEqual(self.run_cli('attach', '--launch-id', 'l1', '--pod-id', 'pod2'), 2)
        self.assertEqual(self.entry()['podId'], 'pod1')
        self.assertEqual(self.entry()['state'], 'launched')

    def test_unknown_only_from_reserved(self):
        self.launch()
        self.assertEqual(self.run_cli('unknown', '--launch-id', 'l1'), 2)

    # -- watch / delete

    def test_watch_deletes_at_deadline_and_verifies(self):
        self.launch()
        self.assertEqual(self.run_cli('watch', '--launch-id', 'l1'), 0)
        self.assertGreaterEqual(self.clock.now, T0 + 90 * 60)
        self.assertNotIn('pod1', self.api.pods)
        self.assertIn('other1', self.api.pods)
        entry = self.entry()
        self.assertEqual(entry['state'], 'deleted')
        last = entry['cleanup']['lastAttempt']
        self.assertEqual(last['gets'][0]['status'], 404)
        self.assertEqual(last['deletes'][0]['status'], 204)
        self.assertEqual(last['remainingInList'], [])
        self.assertGreaterEqual(entry['cleanup']['verifiedAt'], entry['deadline'])
        first_delete = self.api.calls.index(('DELETE', '/pods/pod1'))
        self.assertGreater(first_delete, 0)

    def test_watch_now_cannot_extend_deadline(self):
        self.launch()
        self.assertEqual(self.run_cli('watch', '--launch-id', 'l1', '--now', str(T0 + 10 ** 6)), 0)
        self.assertLessEqual(self.entry()['cleanup']['startedAt'], T0 + 90 * 60)

    def test_watch_with_now_acts_early(self):
        self.launch()
        self.assertEqual(self.run_cli('watch', '--launch-id', 'l1', '--now', str(T0)), 0)
        self.assertEqual(self.clock.now, T0)
        self.assertEqual(self.entry()['state'], 'deleted')

    def test_watch_exits_when_already_deleted(self):
        self.launch()
        self.assertEqual(self.run_cli('delete', '--launch-id', 'l1'), 0)
        calls = len(self.api.calls)
        self.assertEqual(self.run_cli('watch', '--launch-id', 'l1'), 0)
        self.assertEqual(len(self.api.calls), calls)

    def test_delete_succeeds(self):
        self.launch()
        self.assertEqual(self.run_cli('delete', '--launch-id', 'l1'), 0)
        self.assertEqual(self.clock.now, T0)
        self.assertEqual(self.entry()['state'], 'deleted')
        self.assertEqual(self.entry()['cleanup']['reason'], 'operator-delete')
        self.assertEqual(self.api.pods, {'other1': {'id': 'other1', 'name': 'someone-elses-pod', 'status': 'RUNNING'}})

    def test_delete_ok_but_get_still_200_is_not_verified(self):
        self.launch()
        self.api.sticky_get_200.add('pod1')
        code = ctl.main(['delete', '--ledger', str(self.ledger), '--launch-id', 'l1', '--max-attempts', '3'],
                        http=self.api, base=BASE, env={ctl.API_KEY_ENV: KEY}, clock=self.clock,
                        sleep=self.clock.sleep, out=self.out, err=self.err)
        self.assertEqual(code, 1)
        entry = self.entry()
        self.assertEqual(entry['state'], 'cleanup-unverified')
        self.assertEqual(entry['cleanup']['attempts'], 3)
        self.assertEqual(entry['cleanup']['lastAttempt']['gets'][0]['status'], 200)
        self.assertIn('CLEANUP UNVERIFIED', self.err.getvalue())
        body = json.loads(entry['cleanup']['lastAttempt']['gets'][0]['body'])
        self.assertEqual(body['env'], {'SOMETHING': '[redacted]'})
        self.assertNotIn(KEY, (self.ledger / 'l1.json').read_text())

    def test_transient_errors_then_success(self):
        self.launch()
        self.api.script[('DELETE', 'pod')] = [OSError('connection reset'), 503]
        self.api.script[('GET', 'list')] = [ConnectionError('dns'), None, None, 429]
        self.assertEqual(self.run_cli('delete', '--launch-id', 'l1'), 0)
        entry = self.entry()
        self.assertEqual(entry['state'], 'deleted')
        self.assertGreater(entry['cleanup']['attempts'], 1)
        self.assertEqual(self.clock.sleeps[:2], [5, 10])

    def test_persistent_errors_record_cleanup_unverified(self):
        self.launch()
        self.api.script[('GET', 'list')] = [TimeoutError('timed out')] * 100
        self.assertEqual(self.run_cli('delete', '--launch-id', 'l1'), 1)
        entry = self.entry()
        self.assertEqual(entry['state'], 'cleanup-unverified')
        self.assertEqual(entry['cleanup']['attempts'], ctl.DEFAULT_ATTEMPTS)
        self.assertTrue(all(s <= ctl.BACKOFF_CAP for s in self.clock.sleeps))
        self.assertIn('pod1', self.api.pods)
        # A later reconcile, once the network recovers, resolves it.
        self.api.script.clear()
        self.assertEqual(self.run_cli('reconcile'), 0)
        self.assertEqual(self.entry()['state'], 'deleted')

    def test_auth_failure_is_hard(self):
        self.launch()
        self.api.script[('GET', 'list')] = [401]
        self.assertEqual(self.run_cli('delete', '--launch-id', 'l1'), 1)
        self.assertEqual(self.entry()['cleanup']['attempts'], 1)

    def test_missing_key_refused_before_waiting(self):
        self.launch()
        code = ctl.main(['watch', '--ledger', str(self.ledger), '--launch-id', 'l1'], http=self.api, base=BASE,
                        env={}, clock=self.clock, sleep=self.clock.sleep, out=self.out, err=self.err)
        self.assertEqual(code, 2)
        self.assertEqual(self.clock.now, T0)

    def test_listing_follows_pages(self):
        self.api.page_size = 1
        for i in range(4):
            self.api.pods[f'x{i}'] = {'id': f'x{i}', 'name': f'unrelated-{i}', 'status': 'RUNNING'}
        self.launch(pod_id='zz9')
        self.assertEqual(self.run_cli('delete', '--launch-id', 'l1'), 0)
        self.assertGreaterEqual(len(self.entry()['cleanup']['lastAttempt']['listBefore']), 5)

    # -- reconcile

    def test_reconcile_finds_unknown_launch_by_exact_name_and_ignores_others(self):
        self.assertEqual(self.reserve('l1', 'qsb-pqb-l1'), 0)
        self.assertEqual(self.run_cli('unknown', '--launch-id', 'l1'), 0)
        self.api.pods.update({
            'podX': {'id': 'podX', 'name': 'qsb-pqb-l1', 'status': 'RUNNING'},
            'near1': {'id': 'near1', 'name': 'qsb-pqb-l1-copy', 'status': 'RUNNING'},
            'near2': {'id': 'near2', 'name': 'QSB-PQB-L1', 'status': 'RUNNING'},
        })
        self.assertEqual(self.run_cli('reconcile'), 0)
        self.assertEqual(sorted(self.api.pods), ['near1', 'near2', 'other1'])
        entry = self.entry()
        self.assertEqual(entry['state'], 'deleted')
        self.assertEqual(entry['discoveredPodIds'], ['podX'])
        deleted = {path for method, path in self.api.calls if method == 'DELETE'}
        self.assertEqual(deleted, {'/pods/podX'})

    def test_reconcile_reserved_without_pod_is_absent(self):
        self.assertEqual(self.reserve('l1', 'never-created'), 0)
        # Before the deadline an absence is pending, not success.
        self.assertEqual(self.run_cli('reconcile', '--launch-id', 'l1'), ctl.PENDING)
        self.assertIn('PENDING', self.out.getvalue())
        self.assertNotIn('all settled', self.out.getvalue())
        self.assertEqual(self.entry()['state'], 'absent')
        self.assertFalse(any(m == 'DELETE' for m, _ in self.api.calls))
        self.assertEqual(self.entry()['cleanup']['lastAttempt']['gets'], [])
        self.assertIn('complete listing only', self.err.getvalue())   # no GET 404 is claimed
        self.assertNotIn('GET 404', self.out.getvalue() + self.err.getvalue())
        # Before the deadline an early 'absent' keeps its reservation: a create may still appear.
        self.assertEqual(self.reserve('l2', 'n2', minutes=330), 2)
        # Rechecked after the deadline, it is final and releases the reservation.
        self.clock.now = T0 + 91 * 60
        self.assertEqual(self.run_cli('reconcile', '--launch-id', 'l1'), 0)
        self.assertTrue(ctl.settled(self.entry()))
        self.clock.now = T0
        self.assertEqual(self.reserve('l2', 'n2', minutes=330), 0)

    def test_pod_that_appears_after_an_early_absent_is_still_deleted(self):
        self.assertEqual(self.reserve('l1', 'qsb-pqb-l1'), 0)
        self.assertEqual(self.run_cli('unknown', '--launch-id', 'l1'), 0)
        self.assertEqual(self.run_cli('reconcile'), ctl.PENDING)
        self.assertEqual(self.entry()['state'], 'absent')
        # The uncertain create lands later, and nobody attaches it.
        self.api.pods['late1'] = {'id': 'late1', 'name': 'qsb-pqb-l1', 'status': 'RUNNING'}
        self.assertEqual(self.run_cli('reconcile'), 0)
        self.assertEqual(self.entry()['state'], 'deleted')
        self.assertNotIn('late1', self.api.pods)
        # The watcher does not exit on an early absent either: it rechecks at the deadline.
        self.assertEqual(self.reserve('l2', 'qsb-pqb-l2'), 0)
        self.assertEqual(self.run_cli('reconcile', '--launch-id', 'l2'), ctl.PENDING)
        self.api.pods['late2'] = {'id': 'late2', 'name': 'qsb-pqb-l2', 'status': 'RUNNING'}
        self.assertEqual(self.run_cli('watch', '--launch-id', 'l2'), 0)
        self.assertEqual(self.entry('l2')['state'], 'deleted')
        self.assertNotIn('late2', self.api.pods)

    def test_cleanup_records_the_controller_that_ran_it(self):
        self.launch()
        self.assertEqual(self.run_cli('delete', '--launch-id', 'l1'), 0)
        cleanup = self.entry()['cleanup']
        self.assertEqual(cleanup['controllerSha256'], ctl.controller_sha256())
        self.assertTrue(cleanup['controllerMatchesReserve'])

    def test_reconcile_unresolved_exits_non_zero(self):
        self.launch()
        self.api.sticky_get_200.add('pod1')
        code = ctl.main(['reconcile', '--ledger', str(self.ledger), '--max-attempts', '2'], http=self.api,
                        base=BASE, env={ctl.API_KEY_ENV: KEY}, clock=self.clock, sleep=self.clock.sleep,
                        out=self.out, err=self.err)
        self.assertEqual(code, 1)
        self.assertIn('UNRESOLVED', self.out.getvalue())

    # -- secrets

    def test_api_key_never_in_ledger_or_output(self):
        self.launch()
        self.api.script[('DELETE', 'pod')] = [500, RuntimeError('boom ' + KEY)]
        self.assertEqual(self.run_cli('delete', '--launch-id', 'l1'), 0)
        self.launch('l2', 'n2', 'pod2')
        self.api.script[('GET', 'list')] = [403]
        self.assertEqual(self.run_cli('delete', '--launch-id', 'l2'), 1)
        self.assertEqual(self.run_cli('reserve', '--launch-id', 'bad id!', '--pod-name', 'n', '--deadline',
                                      str(T0 + 60), '--budget-usd', '5', '--hourly-usd', '1', '--image-ref', IMAGE), 2)
        text = ''.join(p.read_text() for p in self.ledger.iterdir() if p.is_file())
        self.assertNotIn(KEY, text)
        self.assertNotIn(KEY, self.out.getvalue() + self.err.getvalue())
        self.assertIn('[REDACTED]', text)

    # -- account binding, kept receipts and races

    def test_reserve_records_the_account_and_cleanup_refuses_another(self):
        self.launch()
        self.assertEqual(self.entry()['accountId'], 'acct-launch')
        self.assertNotIn('someone@example.invalid', json.dumps(self.entry()))   # email not kept
        self.api.account = 'acct-other'                 # the operator switched keys
        code = ctl.main(['delete', '--ledger', str(self.ledger), '--launch-id', 'l1', '--max-attempts', '2'],
                        http=self.api, base=BASE, env={ctl.API_KEY_ENV: KEY}, clock=self.clock,
                        sleep=self.clock.sleep, out=self.out, err=self.err)
        self.assertEqual(code, 1)
        self.assertEqual(self.entry()['state'], 'cleanup-unverified')
        self.assertIn('pod1', self.api.pods)            # nothing was claimed or deleted
        self.assertFalse(any(m == 'DELETE' for m, _ in self.api.calls))
        self.api.account = 'acct-launch'
        self.assertEqual(self.run_cli('reconcile'), 0)
        self.assertEqual(self.entry()['state'], 'deleted')

    def test_every_cleanup_receipt_is_kept(self):
        self.launch()
        self.api.sticky_get_200.add('pod1')
        ctl.main(['delete', '--ledger', str(self.ledger), '--launch-id', 'l1', '--max-attempts', '1'],
                 http=self.api, base=BASE, env={ctl.API_KEY_ENV: KEY}, clock=self.clock,
                 sleep=self.clock.sleep, out=self.out, err=self.err)
        first = self.entry()['cleanup']
        self.api.sticky_get_200.clear()
        self.assertEqual(self.run_cli('reconcile'), 0)
        entry = self.entry()
        self.assertEqual(len(entry['cleanupHistory']), 2)
        self.assertEqual(entry['cleanupHistory'][0], first)            # the failed receipt survives
        self.assertFalse(entry['cleanupHistory'][0]['verified'])
        self.assertEqual(entry['cleanup'], entry['cleanupHistory'][-1])

    def test_attach_during_cleanup_restarts_it_with_the_attached_pod(self):
        self.assertEqual(self.reserve(), 0)
        self.assertEqual(self.run_cli('unknown', '--launch-id', 'l1'), 0)
        self.clock.now = T0 + 91 * 60                   # past the deadline: an absence would settle

        def late_create():
            # The create lands late; attach records it while cleanup is listing.
            self.api.pods['podZ'] = {'id': 'podZ', 'name': 'qsb-pqb-l1', 'status': 'RUNNING', 'image': IMAGE}
            ctl.main(['attach', '--ledger', str(self.ledger), '--launch-id', 'l1', '--pod-id', 'podZ'],
                     http=self.api, base=BASE, env={ctl.API_KEY_ENV: KEY}, clock=self.clock,
                     sleep=self.clock.sleep, out=io.StringIO(), err=io.StringIO())
        self.api.on_list = late_create
        self.assertEqual(self.run_cli('reconcile'), 0)
        entry = self.entry()
        self.assertEqual(entry['state'], 'deleted')
        self.assertNotIn('podZ', self.api.pods)
        self.assertIn('cleanup-restarted', [e['action'] for e in entry['events']])


    def test_partial_cleanup_keeps_the_evidence_it_gathered(self):
        self.launch()
        self.api.pods['dup1'] = {'id': 'dup1', 'name': 'qsb-pqb-l1', 'status': 'RUNNING'}
        # DELETE of the first pod succeeds; the second is refused (403, a hard stop).
        self.api.script[('DELETE', 'pod')] = [None, 403]
        code = ctl.main(['delete', '--ledger', str(self.ledger), '--launch-id', 'l1'], http=self.api,
                        base=BASE, env={ctl.API_KEY_ENV: KEY}, clock=self.clock, sleep=self.clock.sleep,
                        out=self.out, err=self.err)
        self.assertEqual(code, 1)
        cleanup = self.entry()['cleanup']
        last = cleanup['lastAttempt']
        self.assertEqual(last['accountId'], 'acct-launch')
        self.assertTrue(last['listBefore'])                     # the listing before the failure
        self.assertEqual([d['status'] for d in last['deletes']], [204])   # the DELETE that succeeded
        self.assertEqual(last['failedCall']['status'], 403)     # and the one that failed
        self.assertEqual(cleanup['errors'][-1]['partial'], last)
        self.assertNotIn(KEY, json.dumps(self.entry()))

    # -- third Codex review: ownership, concurrency, team keys, pagination

    def test_reserve_refuses_a_name_that_already_exists_at_runpod(self):
        self.api.pods['theirs'] = {'id': 'theirs', 'name': 'qsb-pqb-l1', 'status': 'RUNNING'}
        self.assertEqual(self.reserve(), 2)
        self.assertIn('already has pod', self.err.getvalue())
        self.assertFalse(list(self.ledger.glob('*.json')))           # nothing reserved
        self.assertIn('theirs', self.api.pods)

    def test_cleanup_refuses_a_different_key_even_in_the_same_account(self):
        self.launch()
        code = ctl.main(['delete', '--ledger', str(self.ledger), '--launch-id', 'l1', '--max-attempts', '2'],
                        http=lambda m, u, h: self.api(m, u, {**h, 'Authorization': 'Bearer ' + KEY}),
                        base=BASE, env={ctl.API_KEY_ENV: 'team-b-key'}, clock=self.clock,
                        sleep=self.clock.sleep, out=self.out, err=self.err)
        self.assertEqual(code, 1)
        self.assertEqual(self.entry()['state'], 'cleanup-unverified')
        self.assertIn('pod1', self.api.pods)
        self.assertFalse(any(m == 'DELETE' for m, _ in self.api.calls))
        self.assertNotIn('team-b-key', json.dumps(self.entry()))

    def test_discovered_pods_saved_concurrently_restart_cleanup(self):
        self.launch()
        self.clock.now = T0 + 91 * 60

        def other_cleanup_saves_a_discovery():
            # Another cleanup on the same entry records a newly found pod without changing
            # state or podId; this pass's listings predate it.
            ledger = ctl.Ledger(self.ledger)
            with ledger.lock():
                entry = ledger.load('l1')
                entry['discoveredPodIds'] = sorted(set(entry['discoveredPodIds']) | {'hidden'})
                ledger.save(entry)
            self.api.pods['hidden'] = {'id': 'hidden', 'name': 'other-name', 'status': 'RUNNING'}
        self.api.on_list = other_cleanup_saves_a_discovery
        self.assertEqual(self.run_cli('delete', '--launch-id', 'l1'), 0)
        entry = self.entry()
        self.assertIn('cleanup-restarted', [e['action'] for e in entry['events']])
        self.assertEqual(entry['state'], 'deleted')
        self.assertNotIn('hidden', self.api.pods)                    # the restart deleted it too
        self.assertIn('hidden', entry['discoveredPodIds'])

    def test_listing_without_pagination_is_not_complete(self):
        self.launch()
        for body in ({'pods': []}, {'pods': [], 'pagination': None},
                     {'pods': [], 'pagination': {'nextCursor': None}},
                     {'pods': [], 'pagination': {'hasNextPage': 'false'}}):
            with self.subTest(body=body):
                self.api.script[('GET', 'list')] = [(200, json.dumps(body))]
                code = ctl.main(['delete', '--ledger', str(self.ledger), '--launch-id', 'l1',
                                 '--max-attempts', '1'], http=self.api, base=BASE,
                                env={ctl.API_KEY_ENV: KEY}, clock=self.clock, sleep=self.clock.sleep,
                                out=self.out, err=self.err)
                self.assertEqual(code, 1)
                self.assertEqual(self.entry()['state'], 'cleanup-unverified')
                self.assertIn('pod1', self.api.pods)

    # -- fourth Codex review: attach binding, cursor shape

    def test_attach_refuses_an_id_that_is_not_the_reserved_pod(self):
        self.assertEqual(self.reserve(), 0)
        self.api.pods['unrelated'] = {'id': 'unrelated', 'name': 'someone-elses-job', 'status': 'RUNNING'}
        self.assertEqual(self.run_cli('attach', '--launch-id', 'l1', '--pod-id', 'unrelated'), 2)
        self.assertIn('not the reserved', self.err.getvalue())
        self.assertEqual(self.run_cli('attach', '--launch-id', 'l1', '--pod-id', 'missing1'), 2)
        self.assertIsNone(self.entry()['podId'])
        self.assertEqual(self.entry()['state'], 'reserved')
        # Cleanup therefore never targets the unrelated pod.
        self.clock.now = T0 + 91 * 60
        self.assertEqual(self.run_cli('reconcile'), 0)
        self.assertIn('unrelated', self.api.pods)

    def test_non_string_cursor_is_a_hard_failure_not_a_crash(self):
        self.launch()
        for cursor in (7, ['x'], {'a': 1}, ''):
            with self.subTest(cursor=cursor):
                self.api.script[('GET', 'list')] = [
                    (200, json.dumps({'pods': [], 'pagination': {'hasNextPage': True, 'nextCursor': cursor}}))]
                code = ctl.main(['delete', '--ledger', str(self.ledger), '--launch-id', 'l1',
                                 '--max-attempts', '1'], http=self.api, base=BASE,
                                env={ctl.API_KEY_ENV: KEY}, clock=self.clock, sleep=self.clock.sleep,
                                out=self.out, err=self.err)
                self.assertEqual(code, 1)
                self.assertEqual(self.entry()['state'], 'cleanup-unverified')

    # -- fifth Codex review: record validation, superseded results, queued creates

    def delete_once(self):
        return ctl.main(['delete', '--ledger', str(self.ledger), '--launch-id', 'l1', '--max-attempts', '1'],
                        http=self.api, base=BASE, env={ctl.API_KEY_ENV: KEY}, clock=self.clock,
                        sleep=self.clock.sleep, out=self.out, err=self.err)

    def test_malformed_pod_records_are_a_hard_failure(self):
        self.launch()
        for record in ('pod1', None, {'name': 'qsb-pqb-l1'}, {'id': '', 'name': 'x'}, {'id': 7, 'name': 'x'},
                       {'id': 'podx'}, {'id': 'podx', 'name': None}):
            with self.subTest(record=record):
                self.api.script[('GET', 'list')] = [
                    (200, json.dumps({'pods': [record], 'pagination': {'hasNextPage': False}}))]
                self.assertEqual(self.delete_once(), 1)
                self.assertEqual(self.entry()['state'], 'cleanup-unverified')
                self.assertIn('malformed', self.entry()['cleanup']['errors'][-1]['error'])
        self.assertIn('pod1', self.api.pods)      # nothing was deleted on a malformed listing

    def test_a_newer_settled_result_is_not_overwritten(self):
        self.launch()

        def concurrent_cleanup():
            # Another process deletes and verifies while this pass is still calling the API; this
            # pass then fails every GET.
            self.assertEqual(ctl.main(['delete', '--ledger', str(self.ledger), '--launch-id', 'l1'],
                                      http=self.api, base=BASE, env={ctl.API_KEY_ENV: KEY}, clock=self.clock,
                                      sleep=self.clock.sleep, out=io.StringIO(), err=io.StringIO()), 0)
            self.api.script[('GET', 'pod')] = [500] * 5
        self.api.on_list = concurrent_cleanup
        self.assertEqual(self.run_cli('reconcile', '--max-attempts', '1'), 0)
        entry = self.entry()
        self.assertEqual(entry['state'], 'deleted')
        self.assertEqual(entry['cleanup']['reason'], 'operator-delete')
        self.assertTrue(entry['cleanup']['verified'])
        self.assertEqual([c['reason'] for c in entry['cleanupHistory']], ['operator-delete', 'reconcile'])
        self.assertFalse(entry['cleanupHistory'][-1]['verified'])
        self.assertIn('cleanup-superseded', [e['action'] for e in entry['events']])

    def test_queued_create_with_the_name_is_cancelled(self):
        self.assertEqual(self.reserve(), 0)
        self.api.queued['q1'] = {'id': 'q1', 'name': 'qsb-pqb-l1', 'status': 'QUEUED', 'podId': None}
        self.api.queued['q2'] = {'id': 'q2', 'name': 'someone-else', 'status': 'QUEUED', 'podId': None}
        self.clock.now = T0 + 91 * 60
        self.assertEqual(self.run_cli('reconcile'), 0)
        self.assertEqual(self.api.queued['q1']['status'], 'CANCELLED')
        self.assertEqual(self.api.queued['q2']['status'], 'QUEUED')      # never touched
        self.assertNotIn(('DELETE', '/queued-pods/q2'), self.api.calls)
        last = self.entry()['cleanup']['lastAttempt']
        self.assertEqual([c['path'] for c in last['queuedCancels']], ['/queued-pods/q1'])
        self.assertEqual(last['remainingQueued'], [])

    def test_a_queued_create_still_queued_is_unverified(self):
        self.assertEqual(self.reserve(), 0)
        self.api.queued['q1'] = {'id': 'q1', 'name': 'qsb-pqb-l1', 'status': 'QUEUED', 'podId': None}
        self.api.cancel_ignored.add('q1')
        self.clock.now = T0 + 91 * 60
        self.assertEqual(self.run_cli('reconcile', '--max-attempts', '2'), 1)
        self.assertEqual(self.entry()['state'], 'cleanup-unverified')
        self.assertEqual(self.entry()['cleanup']['lastAttempt']['remainingQueued'], ['q1'])

    def test_a_deployed_queued_create_names_a_pod_to_delete(self):
        self.assertEqual(self.reserve(), 0)
        # The pod it made carries another name, so only the queued record ties it to the launch.
        self.api.pods['podq'] = {'id': 'podq', 'name': 'renamed', 'status': 'RUNNING'}
        self.api.queued['q1'] = {'id': 'q1', 'name': 'qsb-pqb-l1', 'status': 'DEPLOYED', 'podId': 'podq'}
        self.clock.now = T0 + 91 * 60
        self.assertEqual(self.run_cli('reconcile'), 0)
        self.assertNotIn('podq', self.api.pods)
        self.assertEqual(self.entry()['state'], 'deleted')
        self.assertEqual(self.entry()['discoveredPodIds'], ['podq'])
        self.assertIn('other1', self.api.pods)

    def test_malformed_queued_records_are_a_hard_failure(self):
        self.launch()
        for record in ({'id': 'q1', 'name': 'qsb-pqb-l1', 'status': 'MAYBE'},
                       {'id': 'q1', 'name': 'qsb-pqb-l1', 'status': 'DEPLOYED', 'podId': None},
                       {'id': 'q1', 'status': 'QUEUED'}, 'q1'):
            with self.subTest(record=record):
                self.api.script[('GET', 'qlist')] = [
                    (200, json.dumps({'queuedPods': [record], 'pagination': {'hasNextPage': False}}))]
                self.assertEqual(self.delete_once(), 1)
                self.assertEqual(self.entry()['state'], 'cleanup-unverified')
        self.api.script[('GET', 'qlist')] = [404]
        self.assertEqual(self.delete_once(), 1)
        self.assertIn('pod1', self.api.pods)

    def test_reserve_refuses_a_name_already_queued(self):
        self.api.queued['q1'] = {'id': 'q1', 'name': 'qsb-pqb-l1', 'status': 'EXPIRED', 'podId': None}
        self.assertEqual(self.reserve(), 2)
        self.assertIn('queued:q1', self.err.getvalue())
        self.assertFalse((self.ledger / 'l1.json').exists())


    # -- Phase 2: image binding

    def test_reserve_requires_an_image_by_digest(self):
        for ref in ('ghcr.io/example/qsb-solver:latest', 'ghcr.io/x@sha256:' + 'AB' * 32, ''):
            with self.subTest(ref=ref):
                self.assertEqual(self.run_cli('reserve', '--launch-id', 'l1', '--pod-name', 'n',
                                              '--deadline', str(T0 + 3600), '--budget-usd', '5',
                                              '--hourly-usd', '1', '--image-ref', ref), 2)
        self.assertFalse((self.ledger / 'l1.json').exists())

    def test_attach_records_the_pod_image_and_flags_a_mismatch(self):
        self.launch()
        self.assertEqual(self.entry()['imageRef'], IMAGE)
        self.assertEqual(self.entry()['podImage'], IMAGE)
        self.assertTrue(self.entry()['podImageMatchesReserve'])
        for launch_id, image in (('l2', 'ghcr.io/example/qsb-solver@sha256:' + '00' * 32), ('l3', None)):
            with self.subTest(image=image):
                name = 'qsb-pqb-' + launch_id
                self.assertEqual(self.reserve(launch_id, name, budget='5', hourly='0.1'), 0)
                pod = {'id': 'p' + launch_id, 'name': name, 'status': 'RUNNING'}
                if image:
                    pod['image'] = image
                self.api.pods['p' + launch_id] = pod
                self.assertEqual(self.run_cli('attach', '--launch-id', launch_id, '--pod-id', 'p' + launch_id), 1)
                self.assertIn('IMAGE MISMATCH', self.err.getvalue())
                entry = self.entry(launch_id)
                # Attached anyway, so cleanup deletes it.
                self.assertEqual((entry['podId'], entry['state']), ('p' + launch_id, 'launched'))
                self.assertFalse(entry['podImageMatchesReserve'])
                self.assertEqual(self.run_cli('delete', '--launch-id', launch_id), 0)
                self.assertNotIn('p' + launch_id, self.api.pods)

if __name__ == '__main__':
    unittest.main()
