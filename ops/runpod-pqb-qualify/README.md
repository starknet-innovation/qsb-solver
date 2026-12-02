# RunPod in-pod PQB qualification

**Nothing in this directory authorizes a launch, a registry push, spending, publication or
enrollment.** Each needs its own go-ahead under the
[sm89 plan](../../docs/pqb/sm89-rtx4090-runpod-qualification-plan.md) and `AGENTS.md`. These
tools only run inside a pod
that an authorized session already created, and locally afterwards.

A RunPod pod is itself a container, with no Docker on the host, so the
`ops/aws-gpu-execution/host-pqb-*.sh` wrappers cannot run there. `run_in_pod.py` runs the same
committed programs directly, as separate `python3` processes.

The candidate image (`worker/pqb/Dockerfile`, target `aws`) has Python but no Git and contains
neither the runner nor the gate inputs. It is qualified unchanged, because it is the image that
would ship. The pod therefore downloads the runner and inputs over HTTPS from this public
repository, at one exact commit, each file checked against a committed, hash-pinned fetch plan.

See [CONTROLLER.md](CONTROLLER.md) for the pod deadline controller.

## Files

| File | Where | Role |
|---|---|---|
| `extract_baseline.py` | local | Extracts `/opt/qsb-pqb/grind` from the v0.2.0 OCI archive or layout by reading the layers (no Docker), refusing unless the image, platform and config digests and the file's SHA-256 are the pinned v0.2.0 values. Writes the binary and a receipt. |
| `stage_inputs.py` | local | `gate-sums`: writes the gate `SHA256SUMS` for the committed `binding.json`/`oci-identity.json`. `plan`: reads every input and tool from commit A with `git show` and writes the fetch plan. |
| `fetch_inputs.py` | pod | Downloads the plan and every listed file from `starknet-innovation/qsb-solver` at commit A, checks every hash, writes the fetched tree and `fetch-receipt.json`. Stdlib only. |
| `run_in_pod.py` | pod | The one-shot runner, run from the fetched tree. Binds itself to the plan before any compute. |
| `export_chunks.py` | pod | Prints one hashed base64 chunk of the finished result per `exec-pod` call. |
| `reassemble.py` | local | Verifies every chunk, the archive and `SHA256SUMS`; extracts. |

## What the runner runs

Stops at the first failure. The image under test is installed at `/opt/qsb-pqb` (fixed:
`qualify_image.py` and `compare_ranked.py` import it from there).

1. **environment**: first binds the controller to its commit (see [Self-binding](#self-binding)),
   before `nvidia-smi` or any child process. Then refuses unless the fixed deadline leaves 3,860 s (210 s for this step's own nvidia-smi
   queries, architecture guard and hashing, then the gate, units and comparison) plus the collection margin
   (default 600 s). Records `nvidia-smi -q`, the `name,uuid,driver_version,compute_cap,clocks.max.sm,power.limit`
   query, the installed `binding.json`/`build-receipt.json`, every worker file hash and the baseline
   hash. Requires exactly one GPU whose compute capability and name match `--cuda-arch`
   (`89` = RTX 4090, `86` = A10G), binary/binding/receipt agreement, the gate binding equal to
   the installed one, `--image-ref` equal to the gate `oci-identity.json` digest, the worker's own
   architecture guard (`pqb_handler.require_architecture` on the installed binding, run as a child)
   accepting this GPU, the baseline SHA-256 and the 14-case `expected.json`. It also refuses a `compare_ranked.py` that would fail late (different
   `BASELINE_SHA`, or an A10G device check on sm89).
2. **gate**: `gate/run_measure.py BUNDLE gate/result.json --correctness-only`, with the 120 s runner
   budget and 180 s outer bound of `host-pqb-measure.sh`'s correctness profile. All 14 cases must
   pass on a named native device.
3. **units**: `gate/qualify_all.py gate units DEADLINE ARCH` (3,100 s outer bound, 3,200 s minimum,
   as `host-pqb-final-image.sh all`). `qualify_image.py` re-runs the 14-case gate before each unit.
   The deadline passed to it keeps the comparison and collection reservations.
4. **comparison**: `comparison/compare_ranked.py gate BASELINE comparison/samples DEADLINE`, as
   `host-pqb-ranked-comparison.sh`: 3 interleaved pairs per stage, 18 samples required.
5. **reverify**: the fetched tree against the plan, every worker file and the baseline again. Runs after a failure too,
   whenever step 1 recorded the worker hashes.

Children get `PYTHONDONTWRITEBYTECODE=1`, no `QG_*`/`QSB_MEASURE_*` overrides and no
credential-like variables (names matching key/token/secret/password/auth; the names, never the
values, are recorded). Each runs in its own session and its process group is killed on timeout.
No deadline is ever extended. Ambient runtime settings (`CUDA_*`, `NVIDIA_*`, `LD_*`, `OMP_*`,
`MALLOC_*`, `__NV*`, `__GL*`) are recorded with their values in
`environment/runtime-environment.json`. Those that skew timing or inject code
(`CUDA_LAUNCH_BLOCKING`, `CUDA_INJECTION64_PATH`, `CUDA_DEVICE_WAITS_ON_EXCEPTION`,
`CUDA_ENABLE_COREDUMP_ON_EXCEPTION`, `LD_PRELOAD`, `LD_AUDIT`) refuse the run before any compute
unless empty or `0`.

### CLI

```
python3 -I FETCHED/tools/run_in_pod.py --fetch-receipt FETCHED/fetch-receipt.json \
    --plan-sha256 HEX --source-commit HEX40 --inputs FETCHED/inputs \
    --baseline FILE --baseline-sha256 HEX --deadline EPOCH \
    --image-ref REGISTRY/NAME@sha256:HEX [--cuda-arch 86|89] [--collect-margin SECONDS] OUTDIR
```

Exit 0 only if every step passed; 1 after the marker otherwise; 2 if `OUTDIR` exists (nothing is
written into it) or arguments are invalid (checked before the marker).

### Output (`OUTDIR`, the one-shot marker)

```
result.json            overall status, per-step status/details/error, notRun, failedSteps, deviations,
                       source (fetch receipt, its SHA-256, plan SHA-256, controller path and SHA-256)
exit-code.txt
SHA256SUMS             every other file in OUTDIR
fetched-before.json    fetched-after.json    reverify.json
environment/           fetch-receipt.json fetch-plan.json identity.json nvidia-smi-q.txt gpu.csv
                       binding.json build-receipt.json worker-files.json binaries.json
gate/                  run_measure result.json [failed-invocations/]
units/                 qualify_all result.json, pinning/ round0/ round1/ (native logs, small-cases/)
comparison/samples/    compare_ranked samples and completion.json
logs/                  <step>.stdout.log <step>.stderr.log <step>.invocation.json
```

Native logs stay as written, because the unit receipts hash them; the export archive compresses them.

## Inputs and fetch plan

Public and synthetic only. No wallet, key, seed, funded output or provider credential belongs in
the pod. The baseline is the previous release's `grind`, bound by SHA-256.

### Baseline (v0.2.0 sm86 `grind`)

Pinned in `extract_baseline.py` from
[`qualification.json`](../../docs/pqb/evidence/adoption-2026-11-18/qualification.json):
image `identity.imageDigest` `sha256:bcc69b5d…6f78` (also `publication-readback.json` `image`),
`identity.platformDigest`, `identity.configDigest`, and `grinderSha256`
`c41083a84dd82e9b93778bbc77e6e2c133dd90a0e1327dad239ac14d2b254e07` (also the build receipt's
`binarySha256` in every unit result of `virginia/native.json.gz`). Path `/opt/qsb-pqb/grind`
(`worker/pqb/Dockerfile`, runtime stage).

It reaches the pod through the same fetch plan as every other input: it is committed at A and
listed as `inputs/baseline/grind`. The pod needs no registry access or second download source.

1. Locally, from the signed release archive (both parts concatenated; its SHA-256 should be
   `a490824d…`, recorded in the receipt) or from
   `skopeo copy --all --preserve-digests docker://ghcr.io/starknet-innovation/qsb-solver@sha256:bcc69b5d… oci:DIR`:

   ```
   python3 -I ops/runpod-pqb-qualify/extract_baseline.py LAYOUT RUN/baseline/grind RUN/baseline-extract.json
   ```
   Commit both with commit A. The binary is the MIT-licensed adapted pqb grinder
   (`vendor/pqb/LICENSE`, `THIRD_PARTY_NOTICES.md`) statically linked with the CUDA runtime, the
   same bytes the public v0.2.0 image already distributes; reviewers confirm committing it is
   acceptable.
2. Add `--baseline RUN/baseline/grind` to `stage_inputs.py plan`. It refuses unless those bytes at
   A hash to the pinned `c41083a8…`.
3. In the pod, after the fetch, `chmod 0755 /root/qsb/inputs/baseline/grind` (the fetcher writes
   files non-executable; the mode is not part of any hash), then pass
   `--baseline /root/qsb/inputs/baseline/grind --baseline-sha256 c41083a84dd82e9b93778bbc77e6e2c133dd90a0e1327dad239ac14d2b254e07`.
   The runner hashes it in `environment` and again in `reverify`.

The plan (`qsb-pqb-runpod-fetch-plan-v1`) is `{format, repository, sourceCommit, files: [{path,
repoPath, sha256}]}`: every file of the fetched tree, sorted by `path`, unique, with no `..`,
absolute or empty components. `sourceCommit` (A) is the commit every file is fetched at. A file
cannot contain the hash of the commit that adds it, so the plan is committed in a later commit (B)
and fetched from there; its SHA-256 is what binds it.

```
FETCHED/
  plan.json  fetch-receipt.json         written by fetch_inputs.py
  inputs/gate/                          qualify_*.py run_*.py reference.py expected.json contract.json
                                        fixtures/*.txt binding.json oci-identity.json SHA256SUMS
  inputs/comparison/compare_ranked.py
  inputs/baseline/grind                 only with stage_inputs.py plan --baseline
  tools/run_in_pod.py  tools/export_chunks.py  tools/fetch_inputs.py
```

### Self-binding

`run_in_pod.py` trusts the operator's `--plan-sha256` and `--source-commit`, not the pod-written
receipt. Before any compute it refuses unless:

- `fetch-receipt.json` exists, is for `starknet-innovation/qsb-solver` at `--source-commit`, and
  records `--plan-sha256`; `plan.json` beside it hashes to `--plan-sha256` and names the same
  commit; the receipt lists exactly the plan's files and hashes;
- the running file (`__file__`) resolves to `FETCHED/tools/run_in_pod.py` and its SHA-256 is the
  plan's entry for it;
- `--inputs` is `FETCHED/inputs`;
- every file under `FETCHED` (inputs and tools, except `plan.json` and the receipt) equals the plan:
  nothing missing, unlisted or changed. This replaces the former `--manifest`/`--manifest-sha256`:
  the plan is that manifest, extended to the tools, and its hash is the single operator input.

`reverify` repeats the last check. The receipt, the plan and the controller hash go into
`result.json`. This proves which bytes an unmodified run executed. It cannot stop someone who edits
the controller to skip the checks; that is caught only by independently comparing the retained
receipt and logs with the commit.

## Operator procedure

Nothing below authorizes the launch, the spend or the export; see the first paragraph.
`RUN` is a new directory such as `ops/runpod-pqb-qualify/runs/<date>-sm89`. The complete,
step-by-step sm89 sequence (staging branch and tags, local rehearsal, launch, polling, collection,
deletion, abort branches and known gaps) is the
[Phase 3 run book](../../docs/pqb/sm89-phase3-runbook.md).

1. **Locally, commit A.** Put the CI build's `binding.json` and `oci-identity.json` in `RUN`, then:

   ```
   python3 ops/runpod-pqb-qualify/stage_inputs.py gate-sums --binding RUN/binding.json \
       --oci-identity RUN/oci-identity.json RUN/gate-SHA256SUMS
   git add RUN && git commit && git push          # A = git rev-parse HEAD
   ```
2. **Locally, commit B.** Write the plan from commit A (it reads `git show A:path`, never the
   working tree, and refuses a stale `gate-SHA256SUMS`), commit and push it:

   ```
   python3 ops/runpod-pqb-qualify/stage_inputs.py plan --commit A --binding RUN/binding.json \
       --oci-identity RUN/oci-identity.json --gate-sums RUN/gate-SHA256SUMS \
       --baseline RUN/baseline/grind RUN/fetch-plan.json
   # prints plan-sha256 P on stderr; check: sha256sum RUN/fetch-plan.json
   git add RUN/fetch-plan.json && git commit && git push   # B = git rev-parse HEAD
   ```
   Record A, B, P and F, the `sha256` of `tools/fetch_inputs.py` in the plan:
   `python3 -c 'import json,sys;print([f["sha256"] for f in json.load(open(sys.argv[1]))["files"] if f["path"]=="tools/fetch_inputs.py"][0])' RUN/fetch-plan.json`
3. **Pod, bootstrap** (one `exec-pod` call). Download `fetch_inputs.py` at A and check F before
   saving it. The check is an explicit comparison that exits non-zero, not an `assert`, so `-O` or
   `PYTHONOPTIMIZE` cannot remove it, and `-I` ignores the environment and user site:

```
python3 -I -c 'import hashlib,sys,urllib.request as u;c,h,o=sys.argv[1:4];b=u.urlopen("https://raw.githubusercontent.com/starknet-innovation/qsb-solver/%s/ops/runpod-pqb-qualify/fetch_inputs.py"%c,timeout=60).read();d=hashlib.sha256(b).hexdigest();(d==h) or sys.exit("fetch_inputs.py hash mismatch: "+d);f=open(o,"xb");f.write(b);f.close()' A F /root/fetch_inputs.py
```
4. **Pod, fetch** (one call). Exits non-zero, without creating `/root/qsb`, on any HTTP error or
   mismatch:

   ```
   python3 -I /root/fetch_inputs.py --commit A --plan RUN/fetch-plan.json --plan-commit B \
       --plan-sha256 P /root/qsb
   ```
5. **Pod, run**, detached so that it outlives the `exec-pod` call (its output goes to `OUTDIR`).
   The runner turns SIGHUP and SIGTERM into a failed run (it installs its own handlers, which
   override `nohup`), so start it in its own session with `setsid` (inside `["sh", "-c", …]`):

   ```
   setsid nohup python3 -I /root/qsb/tools/run_in_pod.py --fetch-receipt /root/qsb/fetch-receipt.json \
       --plan-sha256 P --source-commit A --inputs /root/qsb/inputs --baseline BASELINE \
       --baseline-sha256 HEX --deadline EPOCH --image-ref REF@sha256:HEX --cuda-arch 89 \
       /root/result > /root/run.log 2>&1 < /dev/null &
   ```
6. **Export** with `/root/qsb/tools/export_chunks.py` as below, once `/root/result/exit-code.txt`
   exists, then delete the pod and verify the deletion (CONTROLLER.md).

## Export procedure

`exec-pod` allows one command per call, waits at most 25 s, and caps stdout at 1 MiB (cut with
`truncated=true` beyond that; docs.runpod.io, run-a-command-in-a-pod, read 2 December 2026).
Use `--chunk-bytes 393216` for every index: each call prints about 532 KB, half the cap, and 14
calls carry a 5 MB result instead of 105 at the default.

1. `python3 -I /root/qsb/tools/export_chunks.py OUTDIR --index 0 --chunk-bytes 393216`.
   The first call verifies `SHA256SUMS` and writes `OUTDIR.tar.gz` and `OUTDIR.tar.gz.sha256` once,
   deterministically. Its header line gives `total`.
2. `cat OUTDIR.tar.gz.sha256` once, separately.
3. Indices `1 … total-1`, same `--chunk-bytes`. Keep each call's result as it arrives: the
   exec-pod JSON, or the file Claude Code saves a large tool result to (its `tool-results`
   folder). `reassemble.py` finds chunks inside JSON strings too; every hash check still applies.
   A small last chunk arrives inline and must be saved by hand; the hashes catch copying errors.
4. Locally: `python3 reassemble.py --out NEW_DIR --archive-sha256 HEX capture-*.txt`. It refuses a
   missing, corrupted or foreign chunk, keeps `NEW_DIR.tar.gz`, extracts by hand (regular files and
   directories only) and checks `SHA256SUMS`.

A stale `OUTDIR.tar.gz.partial` (interrupted call) is never overwritten: inspect and remove it by
hand. Local rehearsal, 2 December 2026 (5.06 MB incompressible archive): 13 chunks at 393216,
export about 0.06 s per call, reassembly about 0.2 s, byte-identical result; missing, conflicting,
truncated and wrong-archive-hash captures all refused. Estimated over exec-pod from the 2 December
session's call timings: about 46 s typical, 2.2 min slow, within the 600 s collection margin
(at the 49152 default: 5.7 min typical, 16 min slow). No real exec-pod transfer has been timed.
Record: [`docs/pqb/evidence/sm89-phase2-2026-12-02/`](../../docs/pqb/evidence/sm89-phase2-2026-12-02/).

## Deviations from the AWS harness (recorded in `result.json`)

| AWS host harness | RunPod pod | Mitigation |
|---|---|---|
| `--network none` | Network available | Used only to fetch the committed inputs by commit and hash; credential-like variables removed from children |
| Controller from a clean checkout of the reviewed commit | No Git; controller fetched over HTTPS | Runner refuses unless its own file is the fetched, plan-hashed `tools/run_in_pod.py` at `--source-commit` |
| Read-only root, dropped capabilities | Writable root | Fetched tree, worker files and baseline hashed before and after |
| Image from an attested OCI archive | Pulled from a registry by digest | `--image-ref` must equal `oci-identity.json`'s digest (enforced); the controller fails `attach` unless RunPod reports that image; installed files checked against `binding.json` |
| Committed AWS controller collection | Chunked `exec-pod` | Chunk, archive and `SHA256SUMS` hashes |
| Dedicated EC2 host | Shared provider host | GPU UUID, driver, VBIOS, clocks and power limit recorded |

`imageDigestMatchesGateIdentity` is enforced: the environment step fails unless `--image-ref`'s
digest equals the gate `oci-identity.json` digest. The validation push copies the archive with
`--preserve-digests` and checks the registry digest, so a re-encoded manifest fails before any
pod exists.

## Tests

`python3 -m unittest tests.test_runpod_pqb_qualify -v`. Every runner test goes through the plan, a
fake in-memory fetch (no network) and the self-binding checks. The gate runs the real
`run_measure.py --correctness-only` on the CPU-emulated grinder (with an explicit, recorded
emulation override); the units step runs the real `qualify_all.py` with a stand-in unit runner;
the comparison and `nvidia-smi` are stand-ins. None of it is GPU evidence.
