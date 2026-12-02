# Local RunPod launch controller

`controller.py` is the local control plane for a one-shot qualification pod. The pod holds no
provider credential, so it cannot delete itself; this controller, running on the operator's
machine, persists the launch identity before the create call, deletes the pod at the fixed
deadline (or earlier on request) and verifies the deletion. **It authorizes nothing**: a launch
still needs its own go-ahead under the [sm89 plan](../../docs/pqb/sm89-rtx4090-runpod-qualification-plan.md)
and `AGENTS.md`.

Stdlib Python only. API: RunPod REST v2 (`https://api.runpod.io/v2`, `GET /pods`,
`GET /pods/{id}`, `DELETE /pods/{id}`, `GET /queued-pods`, `DELETE /queued-pods/{id}`), checked against docs.runpod.io on 2026-12-02; see the
comment at the top of `controller.py`.

## Ledger and secrets

- `--ledger DIR` is required on every command and must be **outside the Git checkout** (refused
  otherwise). One `<launch-id>.json` per launch, created exclusively (a launch id is never reused)
  and updated atomically (temp file, fsync, rename, directory fsync) under a directory lock.
- `--budget-usd` is the campaign cap for the whole ledger: a new reservation is refused if it plus
  everything the ledger already holds exceeds it. Open entries (`reserved`, `launched`, `unknown`,
  `cleanup-unverified`) hold their full reservation, growing at the hourly price past the
  deadline; `deleted` entries hold `hourly × (verified deletion − reservation)`; `absent` entries
  hold nothing once settled (see below), and their full reservation until then. These are estimates, not provider billing. Every entry in one ledger must use the
  same cap; start a new ledger for a new campaign.
- `RUNPOD_API_KEY` is read from the environment at request time. It is never written to the
  ledger, printed or put in argv; error text and response bodies are scrubbed, and recorded pod
  bodies have `env` values and secret-named fields replaced. Redirects are not followed.
- **Account and key binding.** `reserve` records the id of the RunPod account the key belongs to
  (`GET /v2/account`; the email is not kept) and a non-secret key fingerprint (a salted,
  truncated SHA-256; the key itself is never stored). Every cleanup pass checks both, and any
  other key makes the cleanup `cleanup-unverified` without a DELETE. Another account's or team's
  key would see an empty listing and 404s, which must not read as a verified deletion; RunPod
  names no team for a key, and `/v2/account` names the owner, so the key itself is the binding.
  Use the same key from `reserve` to the last `reconcile`.
- **Name ownership.** `reserve` lists the account's pods and queued creates and refuses a name
  that already exists in either, so name matching during cleanup can only find pods created for
  this launch.
- **Strict listings.** A listing page without a `pagination` object and a Boolean `hasNextPage`
  is malformed, never a complete last page. So is a page with any record that lacks a non-empty
  string `id` and a string `name` (and, for a queued create, a known `status`, with a `podId`
  when it is `DEPLOYED`): such a record could be this launch's pod, so it is never skipped.
- **Queued creates.** A create may be queued instead of placed. Cleanup lists every queued
  create (all statuses) before the pods: one with the reserved name that is still `QUEUED` is
  cancelled (`DELETE /queued-pods/{id}`), and the pod a `DEPLOYED` one names (`podId`) becomes a
  target even if that pod carries another name. A later listing must show no `QUEUED` create
  with the name and no deployed pod this pass did not target, or the pass is unverified.
- **Receipts are kept.** Every cleanup pass is appended to `cleanupHistory`; `cleanup` is the
  latest. A failed attempt's evidence survives a later successful one.
- **Concurrent changes.** Every ledger save bumps the entry's `generation`. If it changes while
  cleanup is calling the API (an `attach`, or another cleanup recording newly found pods), the
  result is not committed: `cleanup-restarted` is recorded and cleanup runs again from the
  current entry. If another cleanup has already *settled* the entry (deleted, or absent after the
  deadline), its newer result is kept: this pass's receipt is only appended to
  `cleanupHistory`, with a `cleanup-superseded` event.

## Sequence

```sh
L=~/qsb-private/runpod-ledger/sm89-phase3         # outside the checkout
C=ops/runpod-pqb-qualify/controller.py
DEADLINE=$(( $(date +%s) + 90*60 ))                # fixed; never extended
ID=sm89-p3-$(date -u +%Y%m%dT%H%M%SZ)
export RUNPOD_API_KEY=...   # first: every command below uses it; this shell only, never the pod

# 1. Before the create call. Price from a fresh get-gpu-type read.
python3 $C reserve --ledger $L --launch-id $ID --pod-name qsb-pqb-$ID \
    --deadline $DEADLINE --budget-usd 5 --hourly-usd 0.89 \
    --image-ref ghcr.io/starknet-innovation/qsb-solver@sha256:<64 hex>

# 2. Create the pod (RunPod MCP create-pod), named exactly qsb-pqb-$ID, image by digest.
#    - Returned a pod id:      python3 $C attach  --ledger $L --launch-id $ID --pod-id POD_ID
#    - Error/timeout/unclear:  python3 $C unknown --ledger $L --launch-id $ID
#      then reconcile (step 5). Never retry the create.

# 3. Immediately start the watcher in the background (macOS: caffeinate keeps the machine awake).
nohup caffeinate -i python3 $C watch --ledger $L --launch-id $ID > "$L/$ID.watch.log" 2>&1 &
#    Linux: nohup systemd-inhibit python3 $C watch ... &   (or plain nohup)

# 4. On completion or failure, delete early (the watcher then exits on its next poll):
python3 $C delete --ledger $L --launch-id $ID

# 5. Before anything else happens, and after any doubt:
python3 $C reconcile --ledger $L            # exit 0 only when every entry is settled
```

The watcher may also be started right after `reserve`: at the deadline it looks the pod up by
its exact recorded name, so it still deletes a pod whose `attach` never happened.

## Commands and exit codes

| Command | Effect |
|---|---|
| `reserve` | Needs `RUNPOD_API_KEY`. Reads the account (`GET /v2/account`) and lists pods (read-only); refuses an image reference not by digest (`REGISTRY/NAME@sha256:HEX`, recorded as `imageRef`), a pod name that already exists, a past deadline, an over-cap reservation, a reused launch id or pod name. Records the account id and key fingerprint. State `reserved`. |
| `attach` | Needs the reservation's key. Reads the pod (`GET /v2/pods/{id}`) and refuses unless it exists in the same account with exactly the reserved name, so a mistyped id is never a deletion target. Records the pod id once (`launched`) and the pod's `image` as RunPod reports it; if that is not exactly the reserved `--image-ref`, it still attaches (so cleanup deletes the pod) but prints `IMAGE MISMATCH` and exits 1: delete it and run nothing in it. Refuses a second attach. Allowed from `reserved`, `unknown` or `absent`. |
| `unknown` | `reserved` → `unknown`; still counted against the cap until reconciled. |
| `watch` | Polls the ledger every 30 s until the deadline, then cleans up. Exits 0 early if the entry is already resolved. `--now EPOCH` is for testing only and can only bring the action earlier. Refuses to start without `RUNPOD_API_KEY`. |
| `delete` | Cleans up now. |
| `reconcile` | Cleans up every open entry (or `--launch-id`). |

Cleanup, for one entry: list every page of queued creates and cancel any still-`QUEUED` one whose
name **exactly** equals the recorded pod name; then list every page of pods. The targets are the
recorded pod id, any pod with exactly that name, and any pod a `DEPLOYED` queued create with that
name produced (all fixed by the name chosen before launch, so no other pod in the account is ever
touched). `DELETE` each target (204 or 404 accepted), then a fresh `GET` must return 404 for each,
a second complete pod listing must contain neither the ids nor the name, and a second queued
listing must show nothing with that name still queued or deployed into an untargeted pod.
Network errors, timeouts, 429 and 5xx are retried with backoff (5, 10, 20, 40, then 60 s;
`--max-attempts`, default 10, about 6 minutes in all); 401/403/409 or a malformed listing stops
at once. The outcome is `deleted` (verified, with the last attempt's raw status codes and
redacted bodies), `absent` (no pod by id or name existed, verified by a complete listing; there is no id to GET) or
`cleanup-unverified`, which prints `CLEANUP UNVERIFIED` and exits 1.

Exit codes: 0 settled or recorded; 1 cleanup unverified or entries unresolved; 2 refused (nothing
changed); 3 pending: absent before the deadline, so not settled; run `reconcile` again at or after
the deadline.

## What it cannot protect against

State this plainly in every receipt: the controller is a process on the operator's machine.

- **Sleep, shutdown, network loss or a killed process.** While the watcher is not running or
  cannot reach RunPod, nothing deletes the pod and it keeps billing. After wake/restart, a
  still-running watcher acts within one poll; a killed one must be restarted (`watch` again) or
  replaced by `delete`/`reconcile`. `caffeinate -i` prevents idle sleep only, not lid-close sleep
  on battery or a shutdown.
- **No provider-side deadline.** Unlike the AWS controller's Scheduler-invoked cleanup, nothing
  runs in RunPod's control plane. The in-pod runner's deadline stops compute, not billing.
- **Unverified cleanup is not cleanup.** After `CLEANUP UNVERIFIED`, delete the pod in the RunPod
  console or MCP and run `reconcile` until it exits 0.
- **Uncertain creates.** A pod created under a different name than the one reserved cannot be
  found (unless a queued create with the reserved name records it). `absent` means no pod by that id or name existed at that check. An `absent` found before
  the deadline is not final: a create still in flight can appear later, so `reconcile`, `delete`
  and `watch` recheck it, and it keeps its reservation. It settles only when a check at or after
  the deadline still finds nothing.
- **Controller identity.** Each cleanup records the SHA-256 of the controller that made the
  provider calls and whether it matches the one recorded at `reserve`. A mismatch is recorded,
  not refused: cleanup always runs.
- **Concurrent reconcile during a create.** `reconcile` on a just-reserved entry deletes a pod
  that is being created under that name. Run it before a new create or after `attach`.
- **Billing.** Exposure figures are estimates from the recorded hourly price; check the balance
  before and after. Volumes and templates are not tracked because the plan creates none.
