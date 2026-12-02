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
| `research/pqb-ranked/measure/run_full_unit.py` | receipt `cudaArchitecture != '86'` |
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
     machine code.
   - The binary hash is new. No sm86 receipt applies to it.
2. **Push for the pod.** RunPod pulls an image by reference, so the candidate must be in a
   registry. Push it to GHCR as a **validation-only** tag, `validation-pqb-sm89-<commit>`, with
   build provenance. This follows the `a10g-memory-audit.yml` precedent: it is not a release
   tag, it gets no descriptor, and it is not enrolled. Record the digest, and refer to it only by
   digest from then on.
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

  The pod fetches them with a clone of this public repository at the exact commit, then checks
  every file against a committed manifest. No wallet, key, seed or funded output is involved.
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

- **Hardware:** one RTX 4090, Secure Cloud, `gpu.minCudaVersion` `12.8` (the image is CUDA
  12.8.1, so it needs driver 570 or newer). Read price and stock fresh with `get-gpu-type`
  just before launch; on 2 December it was $0.89/h.
- **Pod:** created from the validation image by digest, with the start command overridden to
  idle, no volume, and a fixed hard deadline. A launch is never retried after an uncertain
  result: read `list-pods` first.
- **Sequence**, stopping at the first failure:
  1. Record the environment and verify the image, binary and input hashes in the pod.
  2. Run the 14-case gate, which must be exact.
  3. Run three full units (pinning, round 0, round 1) through `qualify_all.py`. The 14-case gate
     runs again before each unit, as on A10G. Each unit must complete with no lost batches, and
     every emitted candidate must be retained.
  4. Run the matched comparison: three interleaved pairs per stage, the sm89 candidate against
     the v0.2.0 sm86 binary, on identical public input, range and filter. Startup, transfer,
     compute and verification are reported separately.
  5. Write `SHA256SUMS`, collect and verify locally, then delete the pod.
- **Time and cost:** on A10G each full unit took about 500 s. The 4090 should be faster, but
  budget for A10G time: 14 cases plus 3 units plus 18 comparison samples is under 1 hour.
  - Hard deadline: 90 minutes from creation.
  - Proposed cap: **$5**, about 5.6 h at $0.89/h. That covers one failed launch and setup
    overhead.
  - Track the balance before and after; it is not an invoice.
- **Cleanup:** `delete-pod`, then a fresh `get-pod` must return 404 and `list-pods` must be empty.
  No volumes or templates are created. Cleanup is verified before anything else happens.

## Phase 4: independent verification (local, no cloud)

1. Verify the retained archive's hashes, and bind every result to the image digest, the binary
   SHA-256 and the controller commit.
2. **Consumer replay.** qsb-app (current `main`) replays all three unit outputs, and its CPU
   verifier independently re-derives every emitted candidate, as with `consumer.json` on
   18 November.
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
- qsb-app replays every output and verifies every emitted candidate.
- The architecture guard refuses on a mismatched GPU (tested in CI on emulation, and on the pod
  by running the sm86-only check against sm_89 where feasible).
- The complete receipts are retained and hash-verified, and cleanup is independently confirmed.

**Performance has no pass threshold.** The comparison answers whether native sm_89 code beats
sm86 code on Ada, and by how much. It is a component result and does not establish solve
latency or cost on any transport.

## Deviations from the AWS qualification

| AWS host harness | RunPod pod | Mitigation |
|---|---|---|
| `--network none` during compute | Pod has network | Network is used only for the clone; record it; no credentials in the pod |
| Read-only root, dropped capabilities | Writable container root | Hash-verify the binary and inputs immediately before and after the run |
| Image pulled from an OCI archive copied to the host | Image pulled from GHCR by digest | Digest recorded and verified in the pod |
| Results via the committed AWS controller | Chunked `exec-pod` transfer | Rehearsed and SHA-256 verified |
| Host is a dedicated EC2 instance | Shared provider host | Record GPU UUID, clocks and power limit; report host identity |

## What this will not establish

- Correctness or speed on any other GPU, or on another 4090 host. Hosts of the same card differed
  by 5–8% on 2 December.
- A deployable release. Publication (`pqb-*-sm89-*` tag, signed archive, descriptor) and qsb-app
  enrollment are separate steps, and both need the transport decision above. qsb-app
  also needs a consumer change: v1 vaults accept only the kernel commits in `PICK2_KERNELS`, and
  the descriptor would need a new `target` and a `kernelCommit` decision.
- Anything about on-chain fees.

## Authorizations

Each is a separate go-ahead:

1. Merge the Phase 0 code PR.
2. Push the validation-only sm89 image to GHCR.
3. RunPod spend: one RTX 4090, Secure Cloud, $5 cap, 90-minute deadline.
4. Any publication, release tag or qsb-app enrollment, after review of the evidence.

Rollback is trivial at every step: v0.2.0 (sm86) stays the enrolled PQB release, and nothing
here replaces it.
