# sm89 Phase 4 consumer replay: local dry run (2 December 2026)

Status: **DRY RUN, HOLD.** This tests the replay tool, not the candidate. No RunPod pod ran,
nothing was spent, published or enrolled. These are not sm89 results.

## What was run

The [sm89 plan](../../sm89-rtx4090-runpod-qualification-plan.md) Phase 4 needs a consumer replay
of the RunPod result directory. `scripts/check_pqb_runpod.py` is the RunPod variant of
`scripts/check_pqb_final.py`. The AWS script is unchanged.

Input: [`tests/pqb_runpod_fixture.py`](../../../../tests/pqb_runpod_fixture.py) rewrites the 18 November A10G archive
(`adoption-2026-11-18/virginia/native.json.gz`) into the runner's layout. It changes:

- the kernel commit to `e62f9fb…`;
- the device name to `NVIDIA GeForce RTX 4090`;
- the binary hash to `f66c5244…`;
- the image, binding and build receipt to the sm89 build.

It builds the 14th gate case (`round0-gap21`, absent on 18 November) from `expected.json`. The
runner receipts are written by the fixture, not by `run_in_pod.py`. Each fixture directory includes
`DRY-RUN-RELABELLED.txt`. The directory is sealed as `result.tar.gz` with `export_chunks.write_archive`,
the pod's own archiver, and the checker reads that archive against its hash `H`.

| | |
|---|---|
| Proposal | `check_pqb_runpod.py proposal --build-artifacts docs/pqb/evidence/sm89-phase1-2026-12-02/qualified --commit e62f9fb9b813031e5fac78ae82195e234cc3ba90` → [`sm89-hold-proposal.json`](sm89-hold-proposal.json). The solver matches the scratch proposal `pqb-ranked-v2-e62f9fb9b813-745f28e0a189` and has no `target` field |
| Build artifacts | `qualified/` from CI run 46869841081 plus `image-config.json`. Its SHA-256 `de53d543…` equals `configDigest` and the artifact's `SHA256SUMS` entry |
| Gate | `gate-SHA256SUMS` at inputs commit A `3d053a4…` (SHA-256 `1d698acc…`), checked by `reviewed_gate` |
| Consumer | qsb-app `766b28a1aac683e58a79883170d56b6c5cee8ee1` (`main`, the base of draft PR starknet-innovation/qsb-app#175), a clean detached checkout, `npm ci` |
| Fetch plan | `P` `51628f85…` (plan at commit B `1d98edb…`) |
| Harness | `check_pqb_runpod.py` SHA-256 `a1952fa1…`, fixture `90dc58fd…` (after both PR #30 review rounds; earlier versions `1203e7b5…` and `0e37bdef…` also passed). The proposal is checked whole against the build artifacts |

## Results

- **Relabelled outputs, sm89 kernel commit:** exit 0, receipt
  [`consumer-dryrun.json`](consumer-dryrun.json), with `dryRun: true` and a `DRY RUN` scope. Archive
  `H` `a89b19bb…`; its `SHA256SUMS` member (SHA-256 `d114f114…`) is
  [`relabelled-SHA256SUMS`](relabelled-SHA256SUMS). qsb-app's `checkedOutput` accepted all three
  units. It refused each unit with the kernel commit, version or range tampered. `HitChecker`
  re-derived the one emitted candidate (round1, 3 DER bytes, not a full solution), the same as on
  18 November.
- **Same outputs, kernel commit left at the 18 November `80d306e…`:** refused before qsb-app runs:
  `Unit kernelCommit differs from the candidate: pinning`. No receipt was written. Archive `H`
  `3e8846d1…`. See
  [`wrong-kernel-refusal.txt`](wrong-kernel-refusal.txt), the last lines of stderr, and
  [`wrong-kernel-SHA256SUMS`](wrong-kernel-SHA256SUMS). The unit tests also refuse an all-zero
  kernel commit and a proposal whose `kernelCommit` differs from its `solverCommit`.

qsb-app needed no change. This differs from what the plan expected (a `PICK2_KERNELS` branch):
`checkedOutput` binds outputs to the descriptor's `kernelCommit`.

## Not established

- Anything about an RTX 4090. The unit outputs are A10G outputs with new labels, and the 14th gate
  case is synthesized.
- The real runner's receipts. The fixture writes the fields the checker reads, so a real result
  may differ in a field this dry run never exercised.
- In-pod image config. A pod cannot run `docker inspect`, so the config is bound to the build
  artifact only (`runtimeLimits` in the receipt).
