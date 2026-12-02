# sm89 fetch rehearsal (local, 2 December 2026)

Run book §2–3 executed on a Mac (no GPU, no pod, nothing spent), against the public repository.

| | |
|---|---|
| Commit A (inputs) | `3d053a493e4b545fbdef074ead2fa880ea5efa18`, tag `evidence/pqb-sm89-inputs-3d053a4`, branch `codex/pqb-sm89-inputs-2026-12-02` (never merged) |
| Commit B (plan) | `1d98edb0e856ca5d3d2e2ef964f775ffb7839b71`, tag `evidence/pqb-sm89-plan-1d98edb` |
| Plan | `ops/runpod-pqb-qualify/runs/2026-12-02-sm89/fetch-plan.json` at B, SHA-256 `51628f85837cd3b4ff144c5174b5c64f48d8e09d62c58cf96fe8b3e3a0fa4eb1` (also the hash of the copy served by raw.githubusercontent.com), 20 files |
| `tools/fetch_inputs.py` (F) | `daab2671aee92630bd4c20b7f00cc7ef3f331604d9a69cbaa056318f692fbea2` |
| Candidate | `binding.json` `1edbbac9…`, `oci-identity.json` `7fc6d23a…` (image `sha256:745f28e0…`) |
| Baseline | `inputs/baseline/grind` `c41083a8…`, 4,212,088 bytes, extracted again into A from the same registry-byte layout |

Results:
- **Bootstrap** (the pod's one-line download checked against F): exit 0.
- **Fetch**: exit 0 in 7 s, 20 files, every hash checked; `fetch-receipt.json` (receipt SHA-256
  `33784045…`).
- **Runner** with every pod flag (`--cuda-arch 89`, image by digest, 5,400 s deadline): exit 1, as
  the run book predicts. `runner-fetched-before.json` `passed` (self-binding to the plan, receipt
  and every fetched file); start-time check passed; `environment` failed at `nvidia-smi -q`
  (`FileNotFoundError`, no GPU here); gate, units, comparison, reverify not run.
- **Collection** at `--chunk-bytes 393216`: the real failed result, 1 chunk (4,818-byte archive);
  a 5 MB incompressible stand-in, 13 chunks (5,001,970 bytes) in about 1 s. Both reassembled
  byte-identical with `--archive-sha256` checked (`reassemble-real.json`, `reassemble-big.json`).

**Redaction.** `runner-result.json`, `reassemble-real.json` and `reassemble-big.json` had local
scratch paths replaced with `REHEARSAL`; no other byte changed. So `runner-result.json` does not
hash to the `result.json` entry in `runner-SHA256SUMS` (`88255579…`). `redaction-manifest.json`
records, for each of the three, the original SHA-256 and size, the published SHA-256 and size, the
number of replacements and the SHA-256 of the replaced string. The originals are kept on the
operator's machine outside the repository; restoring the string in the published copy reproduces
the original hash. `fetch-receipt.json`, `runner-fetched-before.json` and `runner-SHA256SUMS` are
byte-identical to what the tools wrote.
Not covered here: anything needing the GPU or the installed image, `exec-pod` round trips, image
pull time.
