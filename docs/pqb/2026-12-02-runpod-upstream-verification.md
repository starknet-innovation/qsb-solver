# Upstream PQB grinder `e99da3d` on 8× RTX 4090 (RunPod), 2 December 2026

Status: **executed and passed.** A correctness and component-rate check of **upstream's**
CUDA grinder on public synthetic inputs. It is not evidence for our worker, our image, a full
solve, range credit or a bill. Evidence: [`evidence/runpod-upstream-2026-12-02`](evidence/runpod-upstream-2026-12-02).

## Why

On 1 December 2026 fireblocks-labs/pqb was rewritten to a single commit,
`e99da3d2ed5d7e248bfdadb6f935ca837214572d`, on `main`, its only branch. Neither earlier import
is on an upstream branch any more:

- `eccdd09`, the v0.1.0 baseline;
- `82c7cba`, the v0.2.0 baseline in [`vendor/pqb/provenance.json`](../../vendor/pqb/provenance.json).

GitHub still served `82c7cba` by SHA on 2 December, but that can stop. `vendor/pqb` keeps
the imported bytes.

Compared on 2 December against the `82c7cba` import, file by file with sha256:

- `grinder/grind.cu`, `common.cuh`, `ptx_field.cuh`, `grinder/README.md` and `LICENSE` are
  **byte-identical** at `e99da3d`. `grind.cu` is `06ef8370…`, the file built on RunPod below.
- `THIRD_PARTY_NOTICES.md` differs only by a row and heading for a prebuilt Bitcoin Core checker
  (`pqb/src/pqb/_research/lab/prebuilt/`), which this repository does not import.
- Upstream still neither detects nor recomputes exceptional curve cases (equal, opposite or
  infinite points). The adapted kernel's handling of them remains necessary.

So the rewrite changed no CUDA source our worker builds on. Only the commit identity in
the provenance records was orphaned. They were re-pinned to `e99da3d` on 2 December, with the
vendored notices updated to upstream's bytes (see [ASSESSMENT](ASSESSMENT.md)).

## What ran

- **Hardware:** RunPod Secure Cloud, 8 RTX 4090 GPUs on driver 595.112.07 (CUDA 13.2 hosts):
  - pod `1xlvwjqhkpxznu`, 6 GPUs in US-IL-1;
  - pod `px3ifsn5z78qbh`, 2 GPUs in EU-RO-1.

  Six was the most offered in one pod at the time, and seven or eight showed no stock. Image
  `nvidia/cuda:12.6.3-devel-ubuntu22.04@sha256:d49bb8a4ff97fb5fe477947a3f02aa8c0a53eae77e11f00ec28618a0bcaa2ad1`
  (also in the evidence [README](evidence/runpod-upstream-2026-12-02/README.md)).
- **Build on each pod from source:** pqb at `e99da3d` built with upstream's own
  `grinderbin.nvcc_command` (nvcc 12.6.85, sm_75/80/86/89/90 plus compute_89 PTX, static libgcc
  and libstdc++). The prebuilt binary was hashed, never run.
- **Driver:** [`driver.py`](evidence/runpod-upstream-2026-12-02/driver.py) (sha256 `d6614b2f…`,
  identical on both pods), run by [`run.sh`](evidence/runpod-upstream-2026-12-02/run.sh) and
  [`run2.sh`](evidence/runpod-upstream-2026-12-02/run2.sh). It was dry-run beforehand on
  upstream's `-DQG_EMU` CPU build.
  1. Upstream's own known-answer self-test (`fleet.grinder_kat`/`kat_command`/`check_kat`): every
     GPU must report exactly the precomputed hit set of each round problem.
  2. A throwaway lock's real packets (`cloudcli._synthetic_packets`):
     - three interleaved repetitions of pinning, round 0 and round 1, 45 s each, with every GPU
       grinding the same stage at once;
     - rounds in the new `--queue` mode, with disjoint prefix ranges per GPU;
     - rate from `@batch` lines after two warm-up batches, as `Σz × tries_per_z / Σwall_ms`;
     - total gate hits compared with `trials / 2^24`;
     - the first 400 hits per GPU per sample re-derived with `gpu.import_hits`.
  3. Upstream's `tests.test_gpu` on GPU 0.

## Correctness

| Check | EU-RO-1 (2 GPUs) | US-IL-1 (6 GPUs) |
|---|---|---|
| Known-answer self-test (192 + 47 hits) | exact on both GPUs | exact on all 6 |
| `tests.test_gpu` (GPU 0 only) | 2/2 OK | 2/2 OK (reported on the pod; log not retained) |
| Exit codes / `@lost` batches | all 0 / none | all 0 / none |
| Hits re-derived by pqb | 7,200, no mismatch | 21,600, no mismatch |
| Gate hits vs expectation, z-score (pin / r0 / r1) | 0.85 / −1.23 / −0.56 | 0.41 / −0.51 / −1.50 |

The z-scores test the 24-bit gate over about 1.24 M hits. They show no sign of silently
skipped trials, although statistics cannot prove exhaustive coverage. Upstream's random pinning
and its unhandled exceptional curve cases are outside what these checks can detect.

## Rates (G trials/s per GPU; 6 samples per stage on EU-RO-1, 18 on US-IL-1)

| Stage | Upstream's RTX 4090 (author report) | EU-RO-1 | US-IL-1 | All 8 GPUs |
|---|---|---|---|---|
| Pinning | 5.93 | 6.140 (×1.035) | 5.830 (×0.983) | 5.908 (×0.996) |
| Round 0 | 6.37 | 6.663 (×1.046) | 6.193 (×0.972) | 6.311 (×0.991) |
| Round 1 | 4.70 | 4.916 (×1.046) | 4.534 (×0.965) | 4.630 (×0.985) |

Upstream's published 4090 rates reproduce to within about 1.5% on average. Hosts of the same
card differ by 5–8% depending on stage: EU-RO-1 is faster by 5.3% for pinning, 7.6% for round 0
and 8.4% for round 1. The US-IL-1 GPUs had a lower maximum SM clock (3105 MHz against
3135 MHz) and a much slower host CPU. These are 45-second steady-state component rates; they
exclude startup, build, transfer and verification.

Receipt limits: per-sample rows are retained for EU-RO-1 only. For US-IL-1 only the per-stage
mean, minimum and maximum and the per-GPU means survive. Raw logs, hit files and `results.json`
were deleted with both pods. The US-IL-1 and all-8-GPU figures are therefore reported
aggregates that cannot be re-derived from retained samples, not a full performance receipt.
The driver also exits 0 even when it records a failure, so the correctness table comes from
the recorded fields, not exit status. See the evidence
[README](evidence/runpod-upstream-2026-12-02/README.md).

## Findings beyond the rates

- **Builds are not byte-reproducible across hosts.** Three builds from the same source, compiler
  and image digest produced three different hashes:
  - `c0eac008…` (EU-RO-1);
  - `692cfba1…` (US-IL-1);
  - upstream's pinned prebuilt `c557f7eb…`.

  nvcc's temporary file names embed the process ID, which is a likely cause. Upstream's
  "reproducible byte for byte" therefore holds at most within its own Docker recipe (`make
  grinder-bin`). That recipe was not run here, because amd64 nvcc does not run under emulation
  on this Mac.
- **Build time varies by host.** The same build took 61 s on one Secure host and 963 s on the
  other, so a fleet should build once and reuse the binary.
- **Upstream's Python fails on stock Ubuntu 22.04.** pqb's lock generator calls
  `hashlib.new('ripemd160')`, which OpenSSL 3 disables by default. The run enabled the legacy
  provider ([`openssl-legacy.cnf`](evidence/runpod-upstream-2026-12-02/openssl-legacy.cnf)).
- **Our worker refuses current v1 rounds.** See below.

## Our worker and the 21-byte gap

Current v1 (pick2) tables place 10-byte slots 31 bytes apart, a 21-byte gap after deletion.
The `eccdd09` stride-3 tables used 32 bytes, a 22-byte gap. Each release handles this
differently:

- **v0.1.0 and `main` (`6ad5b68`, which does not yet contain the v0.2.0 branch):** they still
  require 22. They refuse every current-v1 round problem
  with `slots too close` (exit 4), and reproduced that refusal on CPU emulation on 2 December.
  This fails closed.
- **v0.2.0 (tag `pqb-aws-sm86-v0.2.0` at `80d306e`; `codex/pqb-82c7cba` at `7bb0227`, the base of
  this record, has the same kernel bytes):** the kernel and request parser already
  accept 21. On 18 November this was qualified by:
  - CPU emulation against the independent reference (`round0-gap21` fixture, commit `3e35f63`);
  - the 21-byte case among the 14 native A10G cases run before each full unit
    ([ASSESSMENT](ASSESSMENT.md)).

  The bound is sound. `stream_block` counts a boundary at the block's first byte in its
  starting region, so only offsets 1–63 are interior, and four boundaries 21 bytes apart would
  span 63.

A fresh 2 December check used problems generated from `e99da3d` with upstream's own packet
builder, applied to `main`'s kernel (`6ad5b68` tree) with only its check changed to 21
([`check_gap.py`](evidence/runpod-upstream-2026-12-02/check_gap.py)). Six ranges matched the
reference's complete hit sets exactly. Every subset in the first and last ranges of each round
has adjacent slots, and two ranges ran multi-batch.

A larger stress test ([`gap_stress.py`](evidence/runpod-upstream-2026-12-02/gap_stress.py),
gate_bits 4, CPU emulation) then ran both that 21-byte build and this branch's kernel (`7bb0227`)
against the independent reference. Every range matched exactly for both builds:

| Problems | Ranges | Subsets | Hits |
|---|---|---|---|
| v1 round 0 (`e99da3d`) | 239 | 10,096 | 121,429 |
| v1 round 1 (`e99da3d`) | 207 | 7,691 | 30,714 |
| Older 22-byte fixtures (no regression) | 55 | 5,085 | 40,614 |

- 9,822 v1 subsets put three slot boundaries inside one 64-byte block. Each tightest alignment
  (o+1/22/43, o+20/41/62, o/21/42/63) occurred at least five times.
- The unchanged 22-byte kernel refuses every v1 problem, and the 21-byte build refuses a 20-byte
  problem.
- A negative control built for 20 bytes mismatched in 6 of 113 ranges. The bad subsets were
  exactly the 120 with four boundaries in one block, which confirms that the test reaches the
  failure the bound guards against.

Logs and gzipped per-range results:
[`gap-stress-7bb0227.log`](evidence/runpod-upstream-2026-12-02/gap-stress-7bb0227.log) and
[`gap-stress-6ad5b68-gap21.log`](evidence/runpod-upstream-2026-12-02/gap-stress-6ad5b68-gap21.log).
The exact kernel snapshots and problems are in
[`gap-stress-inputs.tar.gz`](evidence/runpod-upstream-2026-12-02/gap-stress-inputs.tar.gz),
with hashes in [`gap-stress-inputs.SHA256SUMS`](evidence/runpod-upstream-2026-12-02/gap-stress-inputs.SHA256SUMS).
This is CPU emulation of the kernel source, not native GPU execution.

None of this RunPod run executed our adapted kernel on a GPU. The native evidence for the
21-byte gap in our worker remains the 18 November A10G qualification.

## Cost and cleanup

Both pods were deleted. `get-pod` returns 404 for each, and `list-pods` is empty; no volume,
template or other resource was created. The prepaid balance went from $36.43 to $32.80, a
**$3.63** difference against the user's $10 cap; the estimate from list prices and pod lifetimes
is $3.72. Neither is an invoice. Pod-local logs and hit files were deleted with the pods; the
EU-RO-1 per-sample rows and the US-IL-1 aggregates read before deletion are retained. See
[`cleanup.json`](evidence/runpod-upstream-2026-12-02/cleanup.json).

## Applicability

This qualifies nothing of ours: no image, descriptor, contract or deployment changed. RunPod
remains a retired transport for releases (see `README.md`); this was a one-off
measurement. Upstream's rates and correctness now have independent support on RTX 4090, and
upstream's figure of about 8 RTX 4090-hours per spend is consistent with these rates. A
whole-spend wall-clock or cost on RunPod was not measured.
