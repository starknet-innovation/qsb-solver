# Evidence: upstream PQB `e99da3d` on RunPod RTX 4090, 2 December 2026

Record: [`../../2026-12-02-runpod-upstream-verification.md`](../../2026-12-02-runpod-upstream-verification.md).

## Runtime

- Image on both pods:
  `nvidia/cuda:12.6.3-devel-ubuntu22.04@sha256:d49bb8a4ff97fb5fe477947a3f02aa8c0a53eae77e11f00ec28618a0bcaa2ad1`.
  [`run.sh`](run.sh) names only the tag, because it passes that string to upstream's
  `grinderbin.nvcc_command`. The pods were created from the digest above.
- Upstream source: `fireblocks-labs/pqb` at `e99da3d2ed5d7e248bfdadb6f935ca837214572d`.

## What was retained, and what was not

| Item | EU-RO-1 (`px3ifsn5z78qbh`) | US-IL-1 (`1xlvwjqhkpxznu`) |
|---|---|---|
| Per-sample bench rows (track, rep, GPU, rc, trials, hits, lost, verified) | retained: 6 per stage (2 GPUs × 3 reps) | **not retained**: only the mean, min and max per stage, and per-GPU means, from 18 samples per stage (6 GPUs × 3 reps) |
| Raw grinder logs, hit files, `results.json` | deleted with the pod | deleted with the pod |
| Binary and source hashes, KAT result | retained | retained |
| `tests.test_gpu` result | retained | **not retained**: reported as 2/2 OK on the pod; the log was deleted with it |

The US-IL-1 rates therefore cannot be independently re-aggregated from per-sample receipts.
They are recorded as aggregates read on the pod before deletion. Treat them as reported
component rates, not as a full performance receipt.

## Driver behaviour

[`driver.py`](driver.py) is kept byte-identical to the file that ran (sha256 `d6614b2f…`), so it
is not edited here. It records KAT mismatches, non-zero grinder exits, `@lost` batches and
hit-verification errors in `results.json`, but it still prints `DONE` and exits 0. The wrapper
scripts print `ALL_DONE` regardless. The pass/fail statements in the record come from reading
those recorded fields, not from the exit status. A rerun should aggregate them and fail
non-zero.

## Gap stress test inputs

[`gap-stress-inputs/`](gap-stress-inputs) contains the exact inputs that
[`gap_stress.py`](gap_stress.py) read: `src/` holds the kernel snapshots and `fix/` the v1
problems. Per-file hashes are in [`gap-stress-inputs/SHA256SUMS`](gap-stress-inputs/SHA256SUMS)
(check with `shasum -a 256 -c SHA256SUMS` from that directory).

- `src/grind_6ad5b68.cu` and `src/grind_head_7bb0227.cu` equal `research/pqb-ranked/grind.cu`
  at commits `6ad5b68` and `7bb0227`.
- `grind21.cu` and `grind20.cu` are `grind_6ad5b68.cu` with only the `slots too close` bound
  changed from `+ 22` to `+ 21` or `+ 20`. `grind_head_7bb0227_gap20.cu` is the `7bb0227` file
  with `+ 21` changed to `+ 20`.
- `fix/*.txt` and `fix/*.packet.json` are problems and packets built with upstream's own packet
  builder at `e99da3d` from a throwaway synthetic lock.

Run it as `SRC21=… SRC20=… SRCCUR=… OUT=… python3 -I gap_stress.py <repository root>
<inputs dir>`, from a checkout of this repository, with `coincurve==21.0.0` installed for the
reference. `<inputs dir>` is a writable copy of `gap-stress-inputs/`, and the source names are
files under its `src/`.

`gap_stress.py` is kept as it ran, and it exits 0 whatever it finds; it prints `NOTE` lines for
unexpected cases. [`check_gap_stress.py`](check_gap_stress.py) is the strict verdict: it exits 1
unless every positive case is `ok` with a complete hit set, each refusal case exits 4 with `slots
too close`, and the 20-byte control mismatches only on, and at least once on, four-boundary
blocks, and the file's case inventory must equal the full plan exactly. Both retained result
files pass:
`python3 -I check_gap_stress.py gap-stress-7bb0227.jsonl.gz gap-stress-6ad5b68-gap21.jsonl.gz`.
