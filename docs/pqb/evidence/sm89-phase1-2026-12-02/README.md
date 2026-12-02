# sm89 Phase 1 evidence (2 December 2026)

Status: **HOLD, validation only.** Not a release: no release tag, descriptor or qsb-app
enrollment. Pushed under authorization 2 of the
[sm89 plan](../../sm89-rtx4090-runpod-qualification-plan.md).

| Item | Value |
|---|---|
| Image (by digest) | `ghcr.io/starknet-innovation/qsb-solver@sha256:745f28e0a189bdf0e326eb65c236f748a0dfe0b1e5b2d2c0e38713aad3e8ecad` |
| Validation tag | `validation-pqb-sm89-e62f9fb9b813031e5fac78ae82195e234cc3ba90` |
| Source commit | `e62f9fb9b813031e5fac78ae82195e234cc3ba90` (tag `evidence/pqb-sm89-validation-e62f9fb`) |
| CI run | [46869841081](https://github.com/starknet-innovation/qsb-solver/actions/runs/46869841081), `workflow_dispatch`, `cuda_arch=89`, `push_validation_image=true`, both jobs succeeded |
| `grind` SHA-256 | `f66c5244c161920efc71e38ea39069548853a02d1845774890b2e6a419a7e393` (new; no sm86 receipt applies) |
| nvcc flags | `-O3 -std=c++17 -arch=sm_89` |
| `cuobjdump --list-elf` | `grind.1.sm_89.cubin`, `grind.2.sm_89.cubin` only |

Copied unchanged from the run's artifacts: `qualified/` (subset of `pqb-qualified-sm89`, with the
artifact's full `SHA256SUMS`; the OCI archive, scan, licenses and package list stay in the
artifact) and `validation-push/` (all of `pqb-validation-push-sm89`).

`qualified/image-config.json` was added on 2 December for the Phase 4 replay. It came from the
registry with `crane config` on the platform manifest `sha256:5b13e9de…` rather than from the
2.2 GB artifact zip. The config is content-addressed: its SHA-256 `de53d543…` equals both
`configDigest` in `oci-identity.json` and the `image-config.json` entry in the artifact's
`SHA256SUMS`, so the bytes are the same.

Checks made locally on 2 December 2026, after the run:
- both artifacts' `SHA256SUMS` verified;
- `crane manifest` of the image by digest hashes to `745f28e0…`, and `crane digest` of the
  validation tag returns the same digest;
- `gh attestation verify oci://…@sha256:745f28e0…` with signer workflow `pqb-qualify.yml`,
  source digest `e62f9fb…` and `--deny-self-hosted-runners`: exit 0.

Not established here: anything about running on an RTX 4090. That is Phase 3.
