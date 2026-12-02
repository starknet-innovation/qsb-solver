# Run book: sm89 Phase 3 on one RTX 4090 (RunPod)

Status: **DRAFT, HOLD.** This run book authorizes nothing. It is the concrete public-input test
plan and result-collection path that `AGENTS.md` requires before paid hardware is allocated, for
the [sm89 plan](sm89-rtx4090-runpod-qualification-plan.md). Every command below is taken from the
committed tools in [`ops/runpod-pqb-qualify/`](../../ops/runpod-pqb-qualify/README.md); flags are
quoted from their `argparse` definitions (file:line given). Anything those tools do not support is
listed under [Gaps found](#gaps-found) rather than invented here.

Candidate under qualification (Phase 1, [evidence](evidence/sm89-phase1-2026-12-02/README.md)):

| Item | Value |
|---|---|
| Image | `ghcr.io/starknet-innovation/qsb-solver@sha256:745f28e0a189bdf0e326eb65c236f748a0dfe0b1e5b2d2c0e38713aad3e8ecad` |
| Image source commit (`binding.json` `solverCommit`) | `e62f9fb9b813031e5fac78ae82195e234cc3ba90` (tag `evidence/pqb-sm89-validation-e62f9fb`) |
| Candidate `grind` | `f66c5244c161920efc71e38ea39069548853a02d1845774890b2e6a419a7e393`, `cudaArchitecture` `89` |
| `binding.json` / `oci-identity.json` SHA-256 | `1edbbac9…292d0c` / `7fc6d23a…ddf2a` (Phase 1 `qualified/SHA256SUMS`) |
| Baseline (v0.2.0 sm86 `grind`) | `c41083a84dd82e9b93778bbc77e6e2c133dd90a0e1327dad239ac14d2b254e07` from image `sha256:bcc69b5d…6f78` |

Placeholders used throughout: `A` (inputs commit), `B` (plan commit), `P` (plan SHA-256), `F`
(SHA-256 of `tools/fetch_inputs.py` in the plan), `RUN` (repository directory of this run),
`DEADLINE` (epoch seconds), `POD_ID`, `H` (archive SHA-256). Record each value as you obtain it.

## 0. Timing budget (read first)

The deadline is one fixed epoch, used by both the controller and the runner. It is never extended.

| Constraint | Source | Seconds |
|---|---|---|
| Controller deadline from reservation | plan, Phase 3 | 5,400 (90 min) |
| Runner refuses to start with less than | `run_in_pod.py` `START_MIN_REMAINING` = 210 (environment step: 2 × 60 s nvidia-smi, 60 s architecture guard, 30 s hashing) + 180 + 3,200 + 270 | 3,860 |
| plus the collection margin | `run_in_pod.py:58` `DEFAULT_COLLECT_MARGIN` | 600 |
| **Runner must start no later than** | `DEADLINE − 4,460` | **≈ 15.5 min after `DEADLINE` is computed** |
| Units step outer bound | `run_in_pod.py:53` | 3,100 |
| Comparison ends by | `DEADLINE − 600 − 90` (`run_in_pod.py:442-443`) | — |
| Export, verify and delete | the 600 s collection margin | 600 |

Reserve, create, image pull, bootstrap and fetch must all fit in those first ~15.5 minutes. If the
pod is not ready to start the runner by `DEADLINE − 4,460`, abort (see [Abort branches](#9-abort-and-failure-branches)): the
runner would refuse anyway, and the run is not restarted with a longer deadline.

## 1. Preconditions and authorizations

Each authorization is a separate go-ahead (plan, [Authorizations](sm89-rtx4090-runpod-qualification-plan.md#authorizations)).

| Step of this run book | Needs | Proof it is in place |
|---|---|---|
| §2 staging (commits A/B, push of a non-merged branch, tags) | The repository's normal review: the user's explicit go-ahead to push that branch and tags | Push output; `git ls-remote origin refs/tags/evidence/pqb-sm89-*` |
| §3 local rehearsal | None (local, public data only) | Rehearsal outputs retained |
| §4–§7 launch, in-pod run, collection, deletion | **Authorization 4**: RunPod spend, one RTX 4090, Secure Cloud, **$5 cap, 90-minute deadline** | Written go-ahead in the session, quoted in the Phase 4 record |
| §8 consumer replay | Authorization 3, done: [starknet-innovation/qsb-app#175](https://github.com/starknet-innovation/qsb-app/pull/175) (review only, not merged); the replay needs no qsb-app change | qsb-app commit recorded |
| Anything after (tag, descriptor, enrollment) | Authorization 5 | Out of scope here |

Already done: authorization 1 (Phase 0 merged, #23/#24) and authorization 2 (validation push,
Phase 1, #25).

Checklist before §4 (all must hold; record each):

- [ ] The tools at `A` are the reviewed versions (the Phase 2 PR that changes `export_chunks.py`,
      `reassemble.py` and their tests is merged, and `A`'s branch is cut from that `main`).
- [ ] `python3 -m unittest tests.test_runpod_pqb_qualify tests.test_runpod_pqb_controller -v`
      passes at `A`.
- [ ] §3 rehearsal passed and its outputs are retained.
- [x] qsb-app replay branch exists (authorization 3, [starknet-innovation/qsb-app#175](https://github.com/starknet-innovation/qsb-app/pull/175)); it shows the replay needs no app change.
- [ ] `RUNPOD_API_KEY` is set **only** in the local controller shell. It never enters the pod,
      an `exec-pod` `env`, the ledger, the repository or a log (CONTROLLER.md, "Ledger and secrets").
- [ ] The machine is on mains power, will stay awake (`caffeinate -i`), and the operator stays
      present until `reconcile` exits 0.
- [ ] No other experiment or unresolved cleanup is open: `python3 $C reconcile --ledger $L` exits
      0 for any existing ledger (`AGENTS.md`: unresolved cleanup takes priority).

## 2. Staging: commits A and B on a non-merged branch

Why a **dedicated, never-merged branch** (e.g. `codex/pqb-sm89-inputs-<date>`): commit A holds the
v0.2.0 `grind` binary (several MB, the same bytes the public v0.2.0 image already distributes,
MIT-licensed, `vendor/pqb/LICENSE`) and a per-run fetch plan. Neither belongs in `main`'s history.
The pod fetches by commit SHA from `raw.githubusercontent.com`, so the branch only has to exist and
stay reachable.

Why the **tags**: every receipt binds to the SHAs of A and B. If the branch were squash-merged or
deleted, those commits would become unreachable and could be garbage-collected, and the fetch
plan, receipts and Phase 4 re-verification (`git show A:…`) would point at nothing. An
`evidence/…` tag keeps them reachable (same reason as `evidence/pqb-sm89-validation-e62f9fb`).

Run from the repository root (all `stage_inputs.py` paths are repository paths, `--repo` default `.`,
`stage_inputs.py:158`). `SCRATCH` is any directory **outside** the checkout.

```sh
DATE=$(date -u +%Y-%m-%d)
git fetch origin
git switch -c codex/pqb-sm89-inputs-$DATE origin/main        # main with the reviewed Phase 2 tools
RUN=ops/runpod-pqb-qualify/runs/$DATE-sm89
mkdir -p $RUN/baseline

# 2a. Candidate identity, copied unchanged from the Phase 1 evidence.
cp docs/pqb/evidence/sm89-phase1-2026-12-02/qualified/binding.json      $RUN/binding.json
cp docs/pqb/evidence/sm89-phase1-2026-12-02/qualified/oci-identity.json $RUN/oci-identity.json
shasum -a 256 $RUN/binding.json $RUN/oci-identity.json
#   must print 1edbbac9d62180cef08eaf15355d081351d0416d14e2db27fb51760f5b292d0c and
#              7fc6d23a77d5c29d4f449562bbe8320f44d4a5e70e56349471497ea6f4dddf2a

# 2b. Baseline: extract the v0.2.0 grind by digest (extract_baseline.py:310-322, 3 positional args).
skopeo copy --all --preserve-digests \
  docker://ghcr.io/starknet-innovation/qsb-solver@sha256:bcc69b5d33ac7ddbabd5a8822081acef275c02cf0232f93bd04fab0865a16f78 \
  oci:$SCRATCH/v020-layout
python3 -I ops/runpod-pqb-qualify/extract_baseline.py $SCRATCH/v020-layout \
  $RUN/baseline/grind $RUN/baseline-extract.json
#   proof: exit 0; receipt "status": "extracted", "sha256": "c41083a8…4e07"

# 2c. Gate inventory over the working tree (stage_inputs.py:155-161).
python3 ops/runpod-pqb-qualify/stage_inputs.py gate-sums \
  --binding $RUN/binding.json --oci-identity $RUN/oci-identity.json $RUN/gate-SHA256SUMS

git add $RUN
git commit -m "PQB sm89 Phase 3 inputs: candidate identity, gate sums, v0.2.0 baseline"
A=$(git rev-parse HEAD)
```

Commit B, the fetch plan generated from A (`stage_inputs.py:156-164`; it reads `git show A:path`,
never the working tree, and refuses a stale `gate-SHA256SUMS` or a baseline whose bytes at A are
not `c41083a8…`):

```sh
python3 ops/runpod-pqb-qualify/stage_inputs.py plan --commit $A \
  --binding $RUN/binding.json --oci-identity $RUN/oci-identity.json \
  --gate-sums $RUN/gate-SHA256SUMS --baseline $RUN/baseline/grind \
  $RUN/fetch-plan.json
#   stderr: "plan-sha256 P"
P=$(shasum -a 256 $RUN/fetch-plan.json | cut -d' ' -f1)      # must equal the stderr value
F=$(python3 -c 'import json,sys;print([f["sha256"] for f in json.load(open(sys.argv[1]))["files"] if f["path"]=="tools/fetch_inputs.py"][0])' $RUN/fetch-plan.json)
git add $RUN/fetch-plan.json
git commit -m "PQB sm89 Phase 3 fetch plan for $A"
B=$(git rev-parse HEAD)

# Only with the go-ahead to push (section 1):
git push -u origin HEAD
git tag evidence/pqb-sm89-inputs-${A:0:7} $A
git tag evidence/pqb-sm89-plan-${B:0:7} $B
git push origin evidence/pqb-sm89-inputs-${A:0:7} evidence/pqb-sm89-plan-${B:0:7}
```

Proof for this step: `A`, `B`, `P`, `F` recorded; the plan lists `inputs/baseline/grind`,
`inputs/comparison/compare_ranked.py`, `inputs/gate/*` (14-case `expected.json`, five fixtures,
`binding.json`, `oci-identity.json`, `SHA256SUMS`) and `tools/{run_in_pod,export_chunks,fetch_inputs}.py`;
`git ls-remote origin` shows both tags; and the public plan hashes to `P`:

```sh
curl -fsS https://raw.githubusercontent.com/starknet-innovation/qsb-solver/$B/$RUN/fetch-plan.json | shasum -a 256
```

Also confirm `F` equals `git show $A:ops/runpod-pqb-qualify/fetch_inputs.py | shasum -a 256`, and
the same for `run_in_pod.py` and `export_chunks.py` against their plan entries.

## 3. Local rehearsal (no GPU, no spend)

Run in a fresh scratch directory `R` outside the checkout. This exercises exactly the bootstrap,
fetch, self-binding and collection code the pod will run.

```sh
R=$SCRATCH/rehearsal-$DATE && mkdir $R

# 3a. Bootstrap one-liner, byte-identical to the pod's (README "Operator procedure" step 3).
python3 -I -c 'import hashlib,sys,urllib.request as u;c,h,o=sys.argv[1:4];b=u.urlopen("https://raw.githubusercontent.com/starknet-innovation/qsb-solver/%s/ops/runpod-pqb-qualify/fetch_inputs.py"%c,timeout=60).read();d=hashlib.sha256(b).hexdigest();(d==h) or sys.exit("fetch_inputs.py hash mismatch: "+d);f=open(o,"xb");f.write(b);f.close()' $A $F $R/fetch_inputs.py

# 3b. Fetch (fetch_inputs.py:160-176).
python3 -I $R/fetch_inputs.py --commit $A --plan $RUN/fetch-plan.json --plan-commit $B \
  --plan-sha256 $P $R/qsb
#   proof: exit 0, {"status": "fetched", "sourceCommit": A, "files": N, "receiptSha256": …}
```

3c. Runner pre-compute checks. Run the fetched runner with every pod flag
(`run_in_pod.py:554-577`):

```sh
python3 -I $R/qsb/tools/run_in_pod.py --fetch-receipt $R/qsb/fetch-receipt.json \
  --plan-sha256 $P --source-commit $A --inputs $R/qsb/inputs \
  --baseline $R/qsb/inputs/baseline/grind \
  --baseline-sha256 c41083a84dd82e9b93778bbc77e6e2c133dd90a0e1327dad239ac14d2b254e07 \
  --deadline $(( $(date +%s) + 5400 )) \
  --image-ref ghcr.io/starknet-innovation/qsb-solver@sha256:745f28e0a189bdf0e326eb65c236f748a0dfe0b1e5b2d2c0e38713aad3e8ecad \
  --cuda-arch 89 $R/result
```

What this proves locally: argument validation, the one-shot marker, the self-binding
(`bind_source`: receipt, plan hash, controller path and hash, every fetched file;
`run_in_pod.py:253-296`), the runtime-environment refusal list and the start-time check. Expected
outcome: exit 1; `$R/result/fetched-before.json` `"status": "passed"`;
`result.json` step `environment` `failed` with an `nvidia-smi … failed` error; `gate`, `units`,
`comparison` `not-run`; `reverify` `not-run` (no worker hashes recorded).

What **cannot** run locally: `nvidia-smi`, the installed image at `/opt/qsb-pqb`
(binding/receipt/worker hashes, `binding.json` equality with the gate), the baseline-vs-candidate
check past the GPU check, the 14-case gate, the units and the comparison. Those are covered only by
the CI dry runs (`tests/test_runpod_pqb_qualify.py`, emulated) and by the paid run itself.

3d. Collection rehearsal on that real (failed) result, then on ~5 MB as the plan requires
(`export_chunks.py:136-147`, `reassemble.py:139-153`):

```sh
python3 -I $R/qsb/tools/export_chunks.py $R/result --index 0 --chunk-bytes 393216 > $R/capture-0.txt   # header gives "total"
cat $R/result.tar.gz.sha256                                                        # H
TOTAL=...                                                                          # "total" from capture-0's header
# Not `seq 1 $((TOTAL-1))`: BSD/macOS seq counts down for TOTAL=1 and asks for index 1.
i=1; while [ $i -lt $TOTAL ]; do python3 -I $R/qsb/tools/export_chunks.py $R/result --index $i --chunk-bytes 393216 > $R/capture-$i.txt; i=$((i+1)); done
python3 -I ops/runpod-pqb-qualify/reassemble.py --out $R/collected --archive-sha256 $H $R/capture-*.txt

# ~5 MB incompressible stand-in: export_chunks only needs SHA256SUMS and exit-code.txt (export_chunks.py:44-63).
mkdir $R/big && head -c 5000000 /dev/urandom > $R/big/blob.bin && echo 0 > $R/big/exit-code.txt
(cd $R/big && shasum -a 256 blob.bin exit-code.txt > SHA256SUMS)
#   then the same export loop (13 chunks at 393,216 bytes) and reassemble.
```

Proof: `reassemble.py` exits 0 and prints `archiveSha256` = `H`, `files`, `resultStatus`. Record
wall time. A local loop does not measure `exec-pod` round trips (see Gaps).

## 4. Launch

In the controller shell (CONTROLLER.md "Sequence"; flags from `controller.py:725-757`). Keep `L`
outside the checkout (refused otherwise) and put **nothing else ending in `.json`** in it:
`Ledger.entries()` reads every `*.json` there as a ledger entry. Keep MCP captures in a separate
directory `CAP`.

```sh
L=~/qsb-private/runpod-ledger/sm89-phase3
CAP=~/qsb-private/runpod-captures/sm89-phase3-$DATE && mkdir -p $CAP
C=ops/runpod-pqb-qualify/controller.py
export RUNPOD_API_KEY=...            # this shell only
# The launch and the deadline watcher must run reviewed code: a clean checkout of the reviewed
# main commit, with the controller byte-identical to that commit. Any failure here: stop.
git fetch -q origin && test "$(git rev-parse HEAD)" = "$(git rev-parse origin/main)" \
  && test -z "$(git status --porcelain)" && git show HEAD:$C | cmp -s - $C \
  || { echo 'controller checkout is not clean origin/main: stop' >&2; false; }
git rev-parse HEAD > $CAP/controller-commit.txt; shasum -a 256 $C >> $CAP/controller-commit.txt
```

4a. Read fresh, via RunPod MCP, and save each response in `$CAP`:
- `get-balance` → balance before.
- `get-gpu-type` `{"id": "NVIDIA GeForce RTX 4090", "include": ["AVAILABILITY"], "product": ["POD"], "cloud": "SECURE", "minCudaVersion": "12.8"}` → Secure Cloud hourly price `HOURLY` and stock. No stock: stop here (nothing reserved).
- `list-pods` and `list-queued-pods` → confirm nothing named like this launch exists.

4b. Reserve, then create immediately:

```sh
DEADLINE=$(( $(date +%s) + 90*60 ))  # fixed; never extended
ID=sm89-p3-$(date -u +%Y%m%dT%H%M%SZ)
python3 $C reserve --ledger $L --launch-id $ID --pod-name qsb-pqb-$ID \
  --deadline $DEADLINE --budget-usd 5 --hourly-usd $HOURLY \
  --image-ref ghcr.io/starknet-innovation/qsb-solver@sha256:745f28e0a189bdf0e326eb65c236f748a0dfe0b1e5b2d2c0e38713aad3e8ecad
#   proof: exit 0, "reserved … in RunPod account …, deadline …, $X of $5"
nohup caffeinate -i python3 $C watch --ledger $L --launch-id $ID > "$L/$ID.watch.log" 2>&1 &
#   starting the watcher right after reserve is allowed (CONTROLLER.md): it deletes by exact name at the deadline
```

The pod must be created **with the same key** as the controller's. An OAuth MCP session acts in
the account or team profile chosen at sign-in, and `/v2/account` names only the owner, so an
account-id comparison cannot tell two teams of one owner apart; a pod created in another team is
invisible to `attach` and the watcher (empty listings and 404s, CONTROLLER.md "Account and key
binding") and would bill past the deadline. So, for this launch:
- connect the RunPod MCP server with the key as a bearer header, not OAuth (runpod-mcp README,
  "Connect to the hosted server": `--header "Authorization: Bearer $RUNPOD_API_KEY"`), in the
  same shell that exported `RUNPOD_API_KEY`;
- MCP `get-account` → its `id` must equal the account id `reserve` printed (and `accountId` in
  `$L/$ID.json`); save the response in `$CAP`.

If either fails: **do not create**; run `python3 $C delete --ledger $L --launch-id $ID` (no pod
exists, so it records `absent`), fix the connection, and start again with a new launch id. After
the create, `attach` reads the pod with the controller's key: a 404 there means the pod is not
where the controller can see it. Then delete it at once with MCP `delete-pod` on the returned id,
confirm with `get-pod` (404) and `list-pods`, and record that in `$CAP`.

4c. `create-pod` (MCP). Call `describe-tool` for `create-pod` first and fill the body from that
schema; the committed tools do not define this body (see Gaps). Required content:
- name exactly `qsb-pqb-$ID`;
- image `ghcr.io/starknet-innovation/qsb-solver@sha256:745f28e0a189bdf0e326eb65c236f748a0dfe0b1e5b2d2c0e38713aad3e8ecad` (by digest, never the tag);
- one GPU `NVIDIA GeForce RTX 4090`, Secure Cloud, minimum CUDA `12.8`;
- start command overridden to idle (`sleep infinity`), replacing the image's `CMD python3 aws_entrypoint.py`;
- no volume, no network volume, no template, no ports needed, **no env and no secrets**;
- a container disk large enough for the image (record the value).

Exactly one create call. Then:

```sh
# returned a pod id:
python3 $C attach --ledger $L --launch-id $ID --pod-id $POD_ID      # proof: "attached … to pod …"
# error, timeout or unclear result: never retry the create
python3 $C unknown --ledger $L --launch-id $ID                      # then go to section 9
```

Save the create response and a `get-pod` of `POD_ID` (image name, GPU, data center, machine, cost
per hour) in `$CAP`.

## 5. In the pod (`exec-pod`)

Every call below is the MCP `exec-pod` tool with two arguments: `id` = `POD_ID` (required; the
API is `POST /v2/pods/{id}/exec`) and `body` = the JSON object shown. For example 5a is
`exec-pod {"id": "POD_ID", "body": {"command": ["nvidia-smi", …], "timeoutSeconds": 20}}`. It
reaches only pods in the MCP session's own account (checked in 4b).

`exec-pod` runs one argv per call (no shell unless `["sh","-c",…]`), waits at most 25 s
(`timeoutSeconds` 1–25), caps stdout/stderr at 1 MiB each, and a command that outlives the wait
**keeps running**. Right after the create it may answer 404 for ~10 s, then 409 while the
container starts: retry the *read* calls below every ~10 s. Never pass `env`.

5a. Readiness (read-only): `{"command": ["nvidia-smi", "--query-gpu=name,compute_cap,driver_version", "--format=csv"], "timeoutSeconds": 20}` → expect `NVIDIA GeForce RTX 4090, 8.9`, driver ≥ 570.
Also `{"command": ["sh", "-c", "command -v setsid && python3 -V && ls /opt/qsb-pqb"]}`: it must
exit 0. A non-zero exit (no `setsid`, no Python or no worker) means the runner cannot be started
as below: stop (section 9) before fetching anything.

5b. Bootstrap `fetch_inputs.py`, checked against `F` before it is saved (no shell needed):

```json
{"command": ["python3", "-I", "-c", "import hashlib,sys,urllib.request as u;c,h,o=sys.argv[1:4];b=u.urlopen(\"https://raw.githubusercontent.com/starknet-innovation/qsb-solver/%s/ops/runpod-pqb-qualify/fetch_inputs.py\"%c,timeout=60).read();d=hashlib.sha256(b).hexdigest();(d==h) or sys.exit(\"fetch_inputs.py hash mismatch: \"+d);f=open(o,\"xb\");f.write(b);f.close()", "A", "F", "/root/fetch_inputs.py"], "timeoutSeconds": 25}
```

Proof: exit code 0, empty stderr.

5c. Fetch. It downloads ~30 files including the baseline binary and may exceed 25 s, so start it
detached with its exit status in a file:

```json
{"command": ["sh", "-c", "(python3 -I /root/fetch_inputs.py --commit A --plan RUN/fetch-plan.json --plan-commit B --plan-sha256 P /root/qsb > /root/fetch.log 2>&1; echo $? > /root/fetch.exit) < /dev/null > /dev/null 2>&1 &"], "timeoutSeconds": 10}
```

Poll `{"command": ["sh", "-c", "cat /root/fetch.exit /root/fetch.log"]}` until `fetch.exit` is `0`
and the log shows `"status": "fetched"` with `sourceCommit` A and its `receiptSha256`. Any other
exit: `/root/qsb` does not exist; stop (section 9).

5d. Make the baseline executable (the fetcher writes files non-executable; mode is not hashed)
and start the runner **detached in its own session**. The runner installs its own SIGHUP and
SIGTERM handlers that turn either signal into a failed run (`run_in_pod.py:498-504`), so `nohup`
alone does not protect it; `setsid` puts it outside the `exec-pod` session:

```json
{"command": ["sh", "-c", "chmod 0755 /root/qsb/inputs/baseline/grind && setsid nohup python3 -I /root/qsb/tools/run_in_pod.py --fetch-receipt /root/qsb/fetch-receipt.json --plan-sha256 P --source-commit A --inputs /root/qsb/inputs --baseline /root/qsb/inputs/baseline/grind --baseline-sha256 c41083a84dd82e9b93778bbc77e6e2c133dd90a0e1327dad239ac14d2b254e07 --deadline DEADLINE --image-ref ghcr.io/starknet-innovation/qsb-solver@sha256:745f28e0a189bdf0e326eb65c236f748a0dfe0b1e5b2d2c0e38713aad3e8ecad --cuda-arch 89 /root/result > /root/run.log 2>&1 < /dev/null & pid=$!; sleep 3; if kill -0 $pid 2>/dev/null && tr '\\0' '\\n' < /proc/$pid/cmdline | grep -q '/tools/run_in_pod.py$'; then echo started $pid; else echo 'runner is not running' >&2; cat /root/run.log >&2; exit 1; fi"], "timeoutSeconds": 15}
```

`--deadline` is the same `DEADLINE` epoch as the controller's. `--collect-margin` is left at its
600 s default (minimum 300, `run_in_pod.py:575`). Record the call time; it must be before
`DEADLINE − 4,460`.

5e. Poll every few minutes (read-only; no shell needed):

```json
{"command": ["python3", "-I", "-c", "import json,os,pathlib as p;r=p.Path('/root/result');print('exit-code:',(r/'exit-code.txt').read_text().strip() if (r/'exit-code.txt').exists() else None);j=json.loads((r/'result.json').read_text()) if (r/'result.json').exists() else {};print(j.get('status'),[(s['name'],s['status']) for s in j.get('steps',[])]);me=str(os.getpid());a=lambda d:[x for x in open('/proc/%s/cmdline'%d,'rb').read().split(b'\\0') if x];print('alive:',any(any(x.endswith(b'/tools/run_in_pod.py') for x in a(d)) for d in os.listdir('/proc') if d.isdigit() and d!=me and os.path.exists('/proc/%s/cmdline'%d)));print(p.Path('/root/run.log').read_text()[-1500:])"], "timeoutSeconds": 20}
```

`alive` counts only another process with an argv element ending in `/tools/run_in_pod.py`: the
poller excludes its own pid, and its `-c` source is one argument that does not end that way.
Done when `exit-code.txt` exists (then `SHA256SUMS` exists too). Runner exit codes
(README "CLI"): 0 every step passed; 1 a step failed (receipts retained); 2 `OUTDIR` existed or
arguments invalid (no `exit-code.txt`; read `/root/run.log`). `alive: False` with no
`exit-code.txt` means the runner died without finalizing: go to section 9.

## 6. Collection

Each chunk is one call (`export_chunks.py:136-147`: positional `outdir`, `--index` required,
`--chunk-bytes` default 49,152, range 1,024–524,288). Use `--chunk-bytes 393216` for every index
(about 532 KB printed per call, half of exec-pod's 1 MiB stdout cap; see the README's export procedure).

1. `{"command": ["python3", "-I", "/root/qsb/tools/export_chunks.py", "/root/result", "--index", "0", "--chunk-bytes", "393216"], "timeoutSeconds": 25}`
   The first call verifies `SHA256SUMS`, writes `/root/result.tar.gz` and its `.sha256` once.
   Header `QSB-CHUNK-BEGIN {…"total": T…}`. Keep the result as it arrives (exec-pod JSON or Claude Code's saved tool-result file) as `$CAP/capture-0.txt`.
2. `{"command": ["cat", "/root/result.tar.gz.sha256"]}` → `H`, saved separately.
3. Indices `1 … T−1`, each kept the same way as `$CAP/capture-<i>.txt`. An `export refused` (exit 2)
   on a partial archive is never overwritten; inspect by hand.
4. Locally:

```sh
python3 -I ops/runpod-pqb-qualify/reassemble.py --out $CAP/result --archive-sha256 $H $CAP/capture-*.txt
#   proof: exit 0; JSON with archiveSha256 = H, files, resultStatus, failedSteps, notRun.
#   Keeps $CAP/result.tar.gz; refuses missing, corrupt, duplicate-different or foreign chunks.
```

Record the number of chunks and the wall time from step 1 to reassembly.

The runner's environment step already runs the worker's own guard on the installed sm89 binding
(`logs/architecture-guard.*`, `workerArchitectureGuard` in `result.json`). Optional, after
collection and before deletion: the cross-direction check, that an sm86 binding is refused on
this GPU (not part of the hashed result):

```json
{"command": ["python3", "-I", "-c", "import sys;sys.path.insert(0,'/opt/qsb-pqb');import pqb_handler as h\ntry:\n h.require_architecture({'cudaArchitecture':'86'});print('sm86 ACCEPTED')\nexcept h.ArchitectureRefused as e:print('sm86 REFUSED:',e)\nprint('sm89 accepted:',h.require_architecture({'cudaArchitecture':'89'}))"], "timeoutSeconds": 25}
```

Expect `sm86 REFUSED: … binary is sm_86, visible GPUs report compute capability 8.9` and
`sm89 accepted: 89`. Save the output in `$CAP`.

## 7. Deletion

```sh
python3 $C delete --ledger $L --launch-id $ID
#   proof: exit 0, state "deleted": DELETE 204/404, fresh GET 404, listings without the id or name
python3 $C reconcile --ledger $L
#   must exit 0 ("all settled") before anything else; 3 = pending (rerun at/after DEADLINE); 1 = unverified
```

Then via MCP, saved in `$CAP`: `get-pod POD_ID` → 404; `list-pods` and `list-queued-pods` → no pod
or queued create named `qsb-pqb-$ID` (and, as the plan states, `list-pods` empty if no other pods
belong to the account); `get-balance` → balance after. The balance difference is an estimate, not
an invoice. Stop the watcher if it has not exited on its own (it exits 0 once the entry is deleted).
Copy `$L/$ID.json` and `$L/$ID.watch.log` into `$CAP` (the API key is never in them).

## 8. Phase 4 checks and pass criteria

Local, no cloud. On the reassembled `$CAP/result`:

| Check | Where | Required |
|---|---|---|
| Archive and file hashes | `reassemble.py` exit 0 | `H` matches; `SHA256SUMS` matches every file |
| Overall | `result.json` | `status` `passed`, `failedSteps` `[]`, `notRun` `[]`, no `testOverrides` |
| Source binding | `result.json` `source` | `sourceCommit` = A, `planSha256` = P, `controllerSha256` = `git show A:ops/runpod-pqb-qualify/run_in_pod.py \| shasum -a 256` |
| Fetched tree | `fetched-before.json`, `fetched-after.json` | both `passed` |
| GPU | `environment/gpu.csv`, `nvidia-smi-q.txt` | one `NVIDIA GeForce RTX 4090`, compute capability `8.9` |
| Binaries | `environment/binaries.json` | `candidateSha256` `f66c5244…e393`, `baselineSha256` `c41083a8…4e07`, `imageDigestMatchesGateIdentity` `true` |
| Installed image | `environment/binding.json`, `build-receipt.json` | byte-equal to the Phase 1 `qualified/` files |
| 14-case gate | `gate/result.json` | `correctnessPassed` true, 14/14 cases pass, `nativeDevice` true |
| Three units | `units/result.json` and `units/{pinning,round0,round1}/result.json` | all `passed`; gate re-run before each; no lost batch; emitted candidates retained; binary `f66c5244…` and solver commit `e62f9fb…` in each unit |
| Comparison | `comparison/samples/completion.json` | `passed`, 18 samples (3 pairs × 3 stages × baseline/candidate) |
| Reverify | `reverify.json` | `workerUnchanged` and `baselineUnchanged` true |
| Cleanup | §7 receipts | `reconcile` exit 0, `get-pod` 404 |

Consumer replay: qsb-app's CPU verifier, at a recorded qsb-app commit, replays all three unit
outputs and re-derives every emitted candidate, as `consumer.json` did on 18 November, with a held
descriptor naming `e62f9fb…` as both `solverCommit` and `kernelCommit`. No qsb-app change is needed:
the replay modules bind outputs only to `kernelCommit`, and `PICK2_KERNELS` only governs serving
([starknet-innovation/qsb-app#175](https://github.com/starknet-innovation/qsb-app/pull/175)).

Run it with `scripts/check_pqb_runpod.py`, the RunPod variant of `check_pqb_final.py`, on a clean
qsb-app checkout, with the receipts outside both checkouts and outside `$CAP/result`. It reads the
retained archive `$CAP/result.tar.gz` itself, checked against `H` (captured separately in §6 step 2),
never the extracted directory, whose own `SHA256SUMS` could be resealed. `$A` and `$P` are the
inputs commit and fetch-plan hash recorded in §2, `$RUN` the run directory from §2. Run from the
root of this repository (fetched with full history and tags, so `$A` and `e62f9fb…` resolve):

```sh
APP=~/qsb-private/qsb-app-replay                           # clean qsb-app checkout, outside this repo
git -C ~/ws/qsb-app worktree add --detach $APP origin/main && (cd $APP && npm ci --ignore-scripts)
APP_COMMIT=$(git -C $APP rev-parse HEAD)                   # record it; `git -C $APP status --porcelain` must be empty
WORK=~/qsb-private/runpod-replay/sm89-phase3-$DATE && mkdir -p $WORK    # receipts, outside both checkouts and $CAP/result
python3 scripts/check_pqb_runpod.py proposal --commit e62f9fb9b813031e5fac78ae82195e234cc3ba90 \
    --build-artifacts docs/pqb/evidence/sm89-phase1-2026-12-02/qualified $WORK/proposal.json
git show $A:$RUN/gate-SHA256SUMS > $WORK/gate-SHA256SUMS
python3 scripts/check_pqb_runpod.py check $APP $APP_COMMIT $CAP/result.tar.gz $H \
    $WORK/proposal.json $WORK/consumer --build-artifacts docs/pqb/evidence/sm89-phase1-2026-12-02/qualified \
    --native-gate-checksums $WORK/gate-SHA256SUMS --native-gate-commit $A --plan-sha256 $P
```

A local dry run on relabelled 18 November outputs is in
[`sm89-phase4-replay-dryrun-2026-12-02`](evidence/sm89-phase4-replay-dryrun-2026-12-02/README.md).
Record the qsb-app commit, the command and `consumer/result.json`.

Pass criteria (plan, unchanged): all 14 gate cases exact before each unit and three complete
units with no failure, lost batch or deadline miss; qsb-app replays and verifies every output; the
architecture guard refuses a mismatched GPU (CI emulation, plus the optional §6 pod check); the
complete receipts are retained and hash-verified; cleanup independently confirmed.
**Performance has no pass threshold**; comparison figures are component results.

Then write the `docs/pqb/` record: what ran, which checks passed, failed or were not executed,
deviations (from `result.json` `deviations` plus any from this run book), timings labelled as
component or whole-unit, cost (reservation estimate and balance delta) and cleanup, next gap.

## 9. Retention, abort and failure branches

**Retain** (all of it; nothing aggregated away):
- `$CAP/result.tar.gz` and the extracted `$CAP/result/` (includes `environment/nvidia-smi-q.txt`:
  GPU UUID, driver, VBIOS, clocks, power limit; `gpu.csv` with `name,uuid,driver_version,compute_cap,clocks.max.sm,power.limit`;
  `runtime-environment.json`; `identity.json` with `RUNPOD_POD_ID`/`RUNPOD_DC_ID`; logs and invocations);
- every raw `capture-*.txt`, `H`, the reassembly output;
- `create-pod` response, `get-pod` before deletion (image name, data center, machine), price read,
  balances before and after, post-deletion `get-pod` 404 and listings;
- the ledger entry and watch log; the controller commit and `controller.py` SHA-256;
- A, B, P, F, both tags, the `fetch_inputs.py` stdout (`receiptSha256`), the start time of the runner;
- the optional guard check output; the qsb-app replay commit and receipt.

**Abort and failure branches.** Cleanup always outranks evidence.

| Situation | Action |
|---|---|
| No stock / price above what the $5 cap allows | Stop before `reserve`. Nothing to clean. |
| `reserve` refuses (exit 2) | Nothing changed; fix the cause (name exists, cap, deadline). Do not create. |
| `create-pod` errors, times out or is unclear | `unknown`; **never retry**. `reconcile` (exit 3 = pending; rerun at/after `DEADLINE` until 0). A second attempt needs a new launch id and name, fits the same $5 ledger only if the cap still allows it, and needs the operator's explicit decision under authorization 4. |
| `attach` exits 1 with `IMAGE MISMATCH` | The pod **is** attached (`launched`). Run nothing in it: `python3 $C delete --ledger $L --launch-id $ID` now, then `reconcile` to exit 0. |
| `attach` refuses (exit 2): pod not found (404) or not readable with the controller's key | Nothing attached, and the controller cannot see this pod, so its watcher will not delete it. Delete it **now** through the same MCP session that created it (`delete-pod` on the returned id), confirm with MCP `get-pod` (404) and `list-pods`, record both in `$CAP`, then `python3 $C reconcile`. Do not wait for the deadline. |
| `attach` refuses (exit 2): pod readable but named differently | Nothing attached; a pod with the reserved name, if any, is still deleted by exact name. Check the id with MCP `get-pod`; delete the misnamed pod now through MCP and confirm (404, `list-pods`), then `reconcile`. |
| Pod not ready, bootstrap or fetch fails, or runner cannot start by `DEADLINE − 4,460` | `delete`, `reconcile` to 0. Retain outputs and `fetch.log`. No restart with a longer deadline. |
| Runner exit 2 (no marker) | Capture `/root/run.log` via `exec-pod`, then `delete`, `reconcile`. |
| Runner exit 1 | Still collect (§6): failed runs keep their receipts. Then delete, reconcile. Report the failed step. |
| Runner died without `exit-code.txt` | `export_chunks.py` refuses an unfinished directory. Capture `result.json`, `run.log` and the step logs with `cat` (unhashed), mark collection incomplete, delete, reconcile. |
| Export or reassembly fails | Re-request only the missing or corrupt indices (same `--chunk-bytes`). Stop collection when the collection margin is spent; delete by the deadline regardless. Report evidence as incomplete. |
| `CLEANUP UNVERIFIED` (exit 1) | Delete pod `POD_ID` (the ledger's recorded id) in the console or MCP `delete-pod`, then `reconcile` until exit 0. No other work meanwhile. |
| Watcher stopped (sleep, crash) | Run `delete` or restart `watch` immediately; `reconcile` to 0. |

## Gaps found

1. **No defined `create-pod` body.** No committed tool or document fixes the RunPod create body
   (field names for the image, GPU type, Secure Cloud, minimum CUDA version, idle start command,
   container disk, no volume). The plan names `gpu.minCudaVersion`, which is unverified here. The
   operator must read `describe-tool create-pod` and record the exact body sent.
2. **Detached start vs the runner's signal handlers.** README step 5 starts the runner with
   `nohup … &`, but `run_in_pod.py:498-504` replaces SIGHUP (and SIGTERM) with a handler that
   fails the run, cancelling `nohup`'s protection. This run book uses `setsid` so the runner is in
   its own session; `setsid` presence in the image is checked in §5a but has not been tested in the
   candidate image, and no test covers detached start.
3. **No committed status/poll tool.** Polling (§5e) and the detached fetch (§5c) are ad-hoc
   one-liners, not committed tools; they are read-only and their output is not part of the hashed
   result.
4. **Capture path partly closed.** `reassemble.py` now reads chunks inside the exec-pod JSON and
   Claude Code's saved tool-result files, and at 393216-byte chunks every full chunk is saved to
   a file rather than entering the conversation. Still open: the saved-file format was inferred
   from another RunPod tool, not seen for exec-pod; the small last chunk arrives inline and is
   saved by hand. Corruption is detected by the hashes, not prevented.
5. **`exec-pod` round-trip time is unmeasured.** The plan asks for a collection rehearsal "on a CPU
   pod or locally" with transfer time; locally only seconds of compute are measured. A CPU-pod
   rehearsal would be spend that authorization 4 (one RTX 4090) does not cover.
6. **Architecture guard: closed for the shipped direction.** The runner's environment step runs
   the installed worker's `pqb_handler.require_architecture` on its sm89 binding in a child
   process and refuses unless it prints `89` (logs retained under `SHA256SUMS`). Still ad hoc:
   the sm86-refused direction on this GPU (§6 optional check, outside `SHA256SUMS`).
7. **Image binding: closed as far as the provider allows.** `reserve --image-ref` records the
   digest reference; `attach` reads the pod's `image` from RunPod and fails (`IMAGE MISMATCH`,
   exit 1, pod still attached for cleanup) unless it is exactly that reference. In the pod,
   `--image-ref` must equal the gate `oci-identity.json` digest or the run fails. RunPod reports
   the configured reference, not the pulled bytes; a by-digest pull is content-addressed, and
   `binding.json` binds the installed files.
8. **Start-time window.** With a 90-minute deadline the runner must start within about 15.5 minutes
   of reservation (§0). Image pull time on RunPod for this image is unmeasured.
9. **Consumer replay command.** No command in this repository yet runs the qsb-app replay on
   RunPod output. `scripts/check_pqb_final.py` expects the AWS archive layout, an A10G and an
   AWS-shaped proposal; a RunPod variant is needed. qsb-app itself needs no change.

## Plan statements that differ from the tools

- Plan Phase 2 Retention lists "the controller commit". Two controllers exist: the in-pod runner
  (bound to A via `controllerSha256`) and the local deadline controller (`controllerSha256` in the
  ledger). Record both (§9).
- Plan Phase 3 "Hard deadline: 90 minutes from creation"; the controller fixes `DEADLINE` before
  `reserve`, so it is at most 90 minutes from creation.
- Runner README "Operator procedure" step 2 omitted `--baseline`, and step 5 relied on `nohup`;
  both are corrected in the README alongside this run book.

---
Reminder: this is a draft for human review. It authorizes no push, launch, spend, publication or
enrollment.
