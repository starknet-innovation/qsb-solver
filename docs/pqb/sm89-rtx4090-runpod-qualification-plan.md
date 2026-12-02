# Plan: qualify an sm89 PQB worker on RTX 4090 (RunPod)

Status: **DRAFT, HOLD.** Nothing here authorizes a build push, a launch, spending, publication or
enrollment. Each of these needs its own go-ahead (see [Authorizations](#authorizations)).

## Goal

Produce an sm89 build of the current PQB worker and qualify it natively on an RTX 4090. The
evidence must meet the same bar as the [sm86 v0.2.0 qualification](ASSESSMENT.md):

- exact correctness on the independent public cases;
- three complete production units;
- consumer replay;
- matched timings.

The kernel source does not change. `research/pqb-ranked/grind.cu` is the v0.2.0 kernel, and
`worker/pqb/build.py` already accepts `CUDA_ARCH=89`. What changes is the compiled artifact
(`-arch=sm_89`), its identities, the runtime host and the collection path.

### Scope limits, stated up front

- **This qualifies an artifact; it does not make it deployable.** AWS Batch is the only enrolled
  transport, and its capacity catalog allows A10G hosts only. The RunPod transport was retired on
  1 October 2026. An sm89 binary also does not run on an A10G (sm_86). Serving this artifact
  would need its own decision, either to revive a RunPod transport or to target sm89 hardware on
  AWS (L4, `g6`). That decision is out of scope here.
- **RunPod differs from the AWS host harness.** A pod is itself a container, so the
  `ops/aws-gpu-execution/host-pqb-*.sh` wrappers cannot run unchanged: they need Docker on the
  host, `--network none`, a read-only root filesystem and dropped capabilities. The differences
  are listed under [Deviations](#deviations-from-the-aws-qualification) and must be recorded in
  the result.

## Phase 0: source changes (local, no cloud)

The sm86 assumption is hard-coded in the build-verification, descriptor and qualification code.
Parameterize each place by architecture, keep `86` as the default, and keep every v0.2.0 check
byte-for-byte valid:

| File | Hard-coded today |
|---|---|
| `.github/workflows/pqb-qualify.yml` | `CUDA_ARCH=86`, artifact `pqb-qualified-sm86` |
| `scripts/verify_pqb_build.py` | `cudaArchitecture != '86'`, flags `-arch=sm_86` |
| `scripts/pqb_descriptor.py` | `cudaArchitecture != '86'`, flags `-arch=sm_86`, target `aws-sm86` |
| `research/pqb-ranked/measure/qualify_image.py` | receipt `cudaArchitecture != '86'` |
| `research/pqb-ranked/measure/run_full_unit.py` | receipt `cudaArchitecture != '86'`; native device credited only for `A10G` |
| `research/pqb-ranked/measure/compare_ranked.py` | baseline `BASELINE_SHA` (v0.1.0) and device `A10G` |

The expected architecture, and for the comparison the baseline SHA-256, come from the caller,
never from the artifact being checked. Without arguments each script keeps its 18 November
behaviour.

Also add:

1. **An architecture guard in the worker.** Before any work, the worker refuses to run when the
   GPU's compute capability does not match the binary's `cudaArchitecture`. An sm89 image must
   fail closed on an A10G, and vice versa. Add tests for both directions.
2. **A RunPod in-pod runner** (`ops/runpod-pqb-qualify/`). It runs the existing
   `run_measure.py --correctness-only`, `qualify_all.py` and the ranked comparison directly inside
   the pod. It keeps the one-shot result marker, the fixed deadline and the fail-closed exit
   statuses. It writes one result directory with `SHA256SUMS`, and it exits non-zero unless every
   check passed.
3. **Dry runs.** Add `tests/test_runpod_pqb_qualify.py`, which runs the new runner against the
   emulated binaries, using the real `run_measure.py` and `qualify_all.py`. Cover a wrong answer,
   a lost batch, a deadline miss and a second run into the same marker. Each must fail. Extend
   `tests/test_pqb_qualify_all.py` for the architecture argument.

The whole suite must pass locally and in CI. This lands as a reviewed PR before any image is
built.

## Phase 1: the sm89 candidate image (CI)

1. **Build in CI.** `pqb-qualify.yml` with `CUDA_ARCH=89` produces the OCI archive, the offline
   image check (`worker/pqb/test_image.py`), the image scan and the build receipt, as for sm86.
   - Additionally run `cuobjdump --list-elf` on the binary and confirm it contains `sm_89`
     machine code. The workflow does this for every build: it runs `cuobjdump` from the
     Dockerfile's pinned CUDA devel image (by digest, `--network none`), fails unless the ELF list
     names `sm_${CUDA_ARCH}` and no other `sm_XX`, and retains `cuobjdump-list-elf.txt` under
     `SHA256SUMS`.
   - The binary hash is new. No sm86 receipt applies to it.
2. **Push for the pod.** RunPod pulls an image by reference, so the candidate must be in a
   registry. Push it to GHCR as a **validation-only** tag, `validation-pqb-sm89-<commit>`, with
   build provenance. This follows the `a10g-memory-audit.yml` precedent: it is not a release
   tag, it gets no descriptor, and it is not enrolled. Record the digest, and refer to it only by
   digest from then on.
   - Mechanism: dispatch `pqb-qualify.yml` with `cuda_arch=89` and `push_validation_image=true`
     (default false). Only then does the separate `push-validation-image` job (the only one with
     `packages: write`) copy the build job's checked `image.oci.tar` with
     `skopeo copy --all --preserve-digests`, require the registry digest to equal
     `oci-identity.json`'s `imageDigest`, attest it with `push-to-registry: true` and retain
     `validation-push.json` in the `pqb-validation-push-sm89` artifact.
   - Setting `push_validation_image=true` requires authorization 2 below.
3. **Baseline binary.** Extract the v0.2.0 sm86 `grind` from its published image
   (`ghcr.io/starknet-innovation/qsb-solver@sha256:bcc69b5d…`) and bind it by SHA-256. It is the
   comparison baseline, running on the same 4090.

## Phase 2: test plan and collection path (before any spend)

AGENTS.md requires a complete public-input test plan and result-collection path before paid
hardware is allocated.

- **Inputs** (public and synthetic only):
  - the 14-case native gate (`research/pqb-ranked/measure/expected.json`, which includes
    `round0-gap21`), which covers the 21-byte gap, multi-batch ranges, the DER-filter counting and emitting cases,
    and the planted exceptional point;
  - the three full-unit fixtures used on 18 November.

  The candidate image has no Git and contains neither the runner nor these inputs, and it is not
  changed to add them: the image under qualification is the one that would ship. Instead:
  - Commit the CI build's `binding.json` and `oci-identity.json` with the gate's `SHA256SUMS`
    (commit A), then commit a **fetch plan** generated from A (commit B;
    `ops/runpod-pqb-qualify/stage_inputs.py`). It lists every input and the runner tools with
    their repository path and SHA-256 at A. Two commits are needed because a file cannot name the
    commit that contains it.
  - In the pod, `fetch_inputs.py` downloads each listed file from that exact commit of this public
    repository (Python standard library, no Git, no credentials). It first checks the plan
    against the SHA-256 the operator passes in, then every file against the plan, and writes a
    fetch receipt. `fetch_inputs.py` itself is bootstrapped with a one-line download checked
    against its hash in the plan.
  - The runner refuses unless its own bytes, its location and every input match that receipt,
    and the receipt's commit is the claimed source commit. Evidence cannot be attributed to a
    reviewed commit by an edited runner.

  Rehearse the fetch on a CPU pod or locally before the paid run. No wallet, key, seed or funded
  output is involved.

  **Baseline delivery:** the v0.2.0 `grind` is extracted locally with
  `ops/runpod-pqb-qualify/extract_baseline.py` (pinned image digest and `grinderSha256`
  `c41083a8…` from `qualification.json`), committed at A and listed in the fetch plan as
  `inputs/baseline/grind` (`stage_inputs.py plan --baseline`), so it arrives bound by its SHA-256
  like every other input. The real extraction has not run yet; see the
  [runner README](../../ops/runpod-pqb-qualify/README.md#baseline-v020-sm86-grind).
- **Collection:** `exec-pod` allows one command per call, at most 25 s and with limited output.
  The plan therefore:
  - keeps the result directory compact, with gzipped native logs;
  - streams it as numbered base64 chunks, each with its own SHA-256;
  - reassembles it locally and verifies it against the pod's `SHA256SUMS`.

  Rehearse this end to end on a CPU pod or locally with a result larger than the expected size
  (on 18 November `native.json.gz` was 354 KB and `timing.tar.gz` 73 KB; rehearse with about 5 MB), and record the transfer time. Do not
  move AWS or other credentials into the pod; presigned upload URLs are excluded for that reason.
- **Retention:** the complete result directory, the pod and GPU identity (`nvidia-smi -q`:
  GPU UUID, driver, VBIOS, clocks, power limit), the image digest, the binary hashes and the
  controller commit. Nothing is aggregated away. This avoids the US-IL-1 receipt gap of 2
  December.

## Phase 3: native run on one RTX 4090

The operator's step-by-step commands, receipts, abort branches and the gaps still open are in the
[Phase 3 run book](sm89-phase3-runbook.md).

- **Hardware:** one RTX 4090, Secure Cloud, `gpu.minCudaVersion` `12.8` (the image is CUDA
  12.8.1, so it needs driver 570 or newer). Read price and stock fresh with `get-gpu-type`
  just before launch; on 2 December it was $0.89/h.
- **Pod:** created from the validation image by digest, with the start command overridden to
  idle, no volume, and a fixed hard deadline. A launch is never retried after an uncertain
  result: read `list-pods` first.
- **Deadline controller** (`ops/runpod-pqb-qualify/controller.py`, see its
  [CONTROLLER.md](../../ops/runpod-pqb-qualify/CONTROLLER.md)). The pod holds no credentials, so it
  cannot delete itself, and an operator session can die. Before the create call, `reserve`
  records the launch identity, pod name, deadline and budget in a ledger, and refuses if the
  hourly price over the deadline exceeds the cap. Right after the create, `attach` records the
  pod id, and `watch` runs locally in the background: at the deadline it deletes the pod and
  verifies the deletion. An uncertain create is marked `unknown` and stays counted until
  `reconcile` finds it by its exact name, as a pod or as a queued create (cancelled if still
  queued). The controller acts only on pods in its ledger.
  Limits, accepted explicitly before launch:
  - It needs a `RUNPOD_API_KEY` in the local environment (the MCP sign-in is not usable by a
    background process). The key stays local and never enters the pod, the ledger or a log.
  - Nothing runs in RunPod's control plane. If the local watcher stops (sleep, shutdown, lost
    network, killed process), the pod keeps billing until `delete` or `reconcile` runs. Keep the
    machine awake and on power until the deadline (`caffeinate -i`), and have the operator
    present.
  - Its endpoints and paging were tested only against a fake API; the first authorized run must
    confirm the real 204/404 responses.

  `reconcile` must exit 0 before any other work afterwards.
- **Sequence**, stopping at the first failure:
  1. Record the environment and verify the image, binary and input hashes in the pod.
  2. Run the 14-case gate, which must be exact.
  3. Run three full units (pinning, round 0, round 1) through `qualify_all.py`. The 14-case gate
     runs again before each unit, as on A10G. Each unit must complete with no lost batches, and
     every emitted candidate must be retained.
  4. Run the matched comparison: three interleaved pairs per stage, the sm89 candidate against
     the v0.2.0 sm86 binary, on identical public input, range and filter. Reported separately:
     setup time and process wall time (from the grinder's own output), the steady-state batch
     rate, and CPU verification time. Host–device transfer is **not** instrumented separately; it
     sits inside process time and no separate transfer figure is claimed.
  5. Write `SHA256SUMS`, collect and verify locally, then delete the pod.
- **Time and cost:** on A10G each full unit took about 500 s. The 4090 should be faster, but
  budget for A10G time: 14 cases plus 3 units plus 18 comparison samples is under 1 hour.
  - Hard deadline: 90 minutes from creation (fixed at `reserve`, just before the create call).
    The runner refuses to start with less than 3,860 s (its environment checks, the gate, the units
    and the comparison) plus its 600 s collection margin left, so reserve, create, image pull and
    fetch must finish within about 15.5 minutes.
  - Proposed cap: **$5**, about 5.6 h at $0.89/h. That covers one failed launch and setup
    overhead.
  - Track the balance before and after; it is not an invoice.
- **Cleanup:** the controller's `delete` (or `watch` at the deadline), then a fresh `get-pod`
  must return 404 and `list-pods` must be empty. No volumes or templates are created. Cleanup is
  verified, and `reconcile` passes, before anything else happens.

## Phase 4: independent verification (local, no cloud)

1. Verify the retained archive's hashes, and bind every result to the image digest, the binary
   SHA-256 and the controller commit.
2. **Consumer replay.** qsb-app's CPU verifier replays all three unit outputs and independently
   re-derives every emitted candidate, as with `consumer.json` on 18 November. The replay needs no
   qsb-app change: it uses qsb-app's descriptor schema, `checkedOutput` and `HitChecker`, not the
   enrolled release registry, and those bind outputs only to the descriptor's `kernelCommit`. The
   held descriptor names `e62f9fb…` as both `solverCommit` and `kernelCommit`. `PICK2_KERNELS`
   governs only which vaults a served release may search, an enrollment decision. The reviewed,
   unmerged qsb-app branch [starknet-innovation/qsb-app#175](https://github.com/starknet-innovation/qsb-app/pull/175) shows this with a test; pin the replay to a recorded qsb-app
   commit (that branch's or `main`'s).
3. Write a record in `docs/pqb/` with:
   - what ran;
   - which checks passed or failed, and which were not executed;
   - the deviations;
   - the timings, labelled as component or whole-unit;
   - cost and cleanup;
   - the next evidence gap.

## Pass criteria

- All 14 gate cases are exact before each unit, and the three full units complete with no
  failure, lost batch or deadline miss.
- qsb-app, at the pinned commit, replays every output and verifies every emitted candidate.
- The architecture guard refuses on a mismatched GPU (tested in CI on emulation, and on the pod
  by running the sm86-only check against sm_89 where feasible).
- The complete receipts are retained and hash-verified, and cleanup is independently confirmed.

**Performance has no pass threshold.** The comparison answers whether native sm_89 code beats
sm86 code on Ada, and by how much. It is a component result and does not establish solve
latency or cost on any transport.

## Deviations from the AWS qualification

| AWS host harness | RunPod pod | Mitigation |
|---|---|---|
| `--network none` during compute | Pod has network | Network is used only for the hash-checked input fetch; record it; no credentials in the pod |
| Read-only root, dropped capabilities | Writable container root | Hash-verify the binary and inputs immediately before and after the run |
| Image pulled from an OCI archive copied to the host | Image pulled from GHCR by digest | The controller fails `attach` unless the pod's reported image is the reserved digest reference; the runner fails unless `--image-ref` is the gate `oci-identity.json` digest; `binding.json` hashes the installed files. The pulled bytes are not observable from inside the pod |
| Results via the committed AWS controller | Chunked `exec-pod` transfer | Rehearsed and SHA-256 verified |
| AWS controller terminates the instance at the deadline | Local deadline controller deletes the pod | Ledger before launch; verified deletion; `reconcile` before other work |
| Host is a dedicated EC2 instance | Shared provider host | Record GPU UUID, clocks and power limit; report host identity |

## What this will not establish

- Correctness or speed on any other GPU, or on another 4090 host. Hosts of the same card differed
  by 5–8% on 2 December.
- A deployable release. Publication (`pqb-*-sm89-*` tag, signed archive, descriptor) and qsb-app
  enrollment are separate steps, and both need the transport decision above. Serving v1 vaults
  would need `PICK2_KERNELS` in qsb-app to include the new kernel commit, and qsb-solver's release
  binding would need a new `target` (`aws-sm89` today, from `cudaArchitecture`); qsb-app's
  descriptor schema has no `target` field.
- Anything about on-chain fees.

## Authorizations

Each is a separate go-ahead:

1. Merge the Phase 0 code PR.
2. Push the validation-only sm89 image to GHCR.
3. Open the qsb-app replay branch (review only, not merged or deployed): done, [starknet-innovation/qsb-app#175](https://github.com/starknet-innovation/qsb-app/pull/175).
4. RunPod spend: one RTX 4090, Secure Cloud, $5 cap, 90-minute deadline.
5. Any publication, release tag or qsb-app enrollment, after review of the evidence.

Rollback is trivial at every step: v0.2.0 (sm86) stays the enrolled PQB release, and nothing
here replaces it.
