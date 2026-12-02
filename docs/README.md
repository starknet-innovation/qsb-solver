# Documentation and verified release status

Combined-release status was checked 2 October 2026; PQB status was checked 13 November 2026. This page describes the published artifacts and their distinct evidence. Research branches and their experiment receipts
must be assessed separately; their code is not automatically included in this image.
AWS Batch is the only transport built or published; the Runpod transport was retired
on 1 October 2026 and its earlier releases remain immutable records.

## PQB release and serving assessment

The [TLS-fixed PQB release](https://github.com/starknet-innovation/qsb-solver/releases/tag/pqb-aws-sm86-v0.1.0)
is published and enrolled through merged qsb-app PR #150. The [fresh serving assessment](pqb/2026-11-13-serving-validation.md)
passed an isolated Ireland A10G preflight and complete public synthetic solve through
the actual Step Functions/coordinator/Batch consumer, independent CPU checks and
thirteen offline Core component checks. All campaign resources are independently
cleaned up and its reservation released. The public evidence records native source,
checker source, exact artifact hashes, cost estimates and scope. Production still
selects Config A; app-account PQB deployment/runtime verification remains separate.

## Published and enrolled artifacts

[combined-aws-sm86-v0.3.0](https://github.com/starknet-innovation/qsb-solver/releases/tag/combined-aws-sm86-v0.3.0)
was published on 2 October 2026 at 05:19:08 UTC, targeting commit
`490e21af84b95ed13aa5b3dae7260422f96718db`. Its `solver.json` describes the existing
image, without rebuilding it:

- Image: `ghcr.io/starknet-innovation/qsb-solver@sha256:6b4ac63b897cd5a78223d7e14dc333b002dc50a1db75a5615b0734d2be6fbf48`.
- Attested image source: `40b5d9f9f741eeac498c55ba98f52db08c288170`, preserved by `candidate-sm86-20261001-1`.
- Descriptor: [qsb-ranked-v2-40b5d9f9f741-6b4ac63b897c](promotion/releases/qsb-ranked-v2-40b5d9f9f741-6b4ac63b897c.json).
- Relation to v0.2.0: the same pinning and subset binaries, with Ubuntu updates
  applied to the runtime at build and the Runpod transport retired.
- Served: on 2 October 2026 an uncached `/api/config` of the eu-west-2 deployment
  reported this release ID, and a bounded AWS Batch preflight on its job definition
  (`nvidia-smi` only) ran image digest `sha256:6b4ac63b…`.
- Consumer enrollment: the identical descriptor and its generated registry import
  are present in [qsb-app at 6082b55](https://github.com/starknet-innovation/qsb-app/tree/6082b55ae7aa9ce46b9da84fcda845bc02f04337/src/lib/releases).

[combined-aws-sm86-v0.2.0](https://github.com/starknet-innovation/qsb-solver/releases/tag/combined-aws-sm86-v0.2.0)
was published on 26 September 2026 at 17:36:58 UTC, targeting commit
`8fe127790397b6903640f8949219c1ef34a92db2`. Its `solver.json` describes the existing
image, without rebuilding it:

- Image: `ghcr.io/starknet-innovation/qsb-solver@sha256:e22afc720df17dd280678e610ea0861dcbd297e17baf6b9a5a264782aeb7f32d`.
- Attested image source: `43c77084648aa0f4cbcb1589abfcc792c9cc0d9d`, preserved by `candidate-sm86-20260925-1`.
- Descriptor: [qsb-ranked-v2-43c77084648a-e22afc720df1](promotion/releases/qsb-ranked-v2-43c77084648a-e22afc720df1.json).
- Consumer enrollment: the identical descriptor and its generated registry import
  are also present in [qsb-app at 6082b55](https://github.com/starknet-innovation/qsb-app/tree/6082b55ae7aa9ce46b9da84fcda845bc02f04337/src/lib/releases).

v0.2.0 stays enrolled in qsb-app for rollback. Enrollment is verified repository
state, and the served release and runtime digest above were checked on 2 October.
Mainnet activation and transaction execution were not checked by this documentation
audit and cannot be inferred from enrollment or serving.

## Evidence and limits

For v0.3.0, the [publication record](promotion/archive/2026-10-01-publication.md) binds the
[native component checks](promotion/archive/2026-10-01-a10g-components.md), run on two A10G
replicas, the binary identities and the candidate's release scan. That scan found
no fixable findings on 1 October; nothing rescans published images. No matched
performance run was made for v0.3.0: its binaries are byte-identical to v0.2.0 and
only runtime libraries received patch releases, so the September results below
apply by an applicability judgement, not a new measurement.

For v0.2.0, the [publication record](promotion/archive/2026-09-26-publication.md) binds the native
component checks, binary identities and final review. The
[matched A10G results](promotion/archive/2026-09-26-a10g-performance.md) report subset round 1
about 31–32% faster, round 2 about 1.6–1.7% faster, and unchanged pinning.
These are bounded per-stage comparisons. Full-range times are projections;
they are not measured complete-pipeline throughput, withdrawal latency or
on-chain fee savings. New builds cannot inherit these results without an
artifact-specific applicability assessment.

## Reading map

- [Agent objective and process](../AGENTS.md): Yukon research assessment and image handoff.
- [Combined worker](../worker/promotion/README.md): integration and promotion requirements.
- [Combined publication guide](promotion/COMBINED-RELEASE.md): descriptor preparation and consumer boundaries.
- [AWS build compatibility](promotion/AWS-OPTIMIZED.md): architecture and transport identity.
- [Standalone optimized subset](../worker/optimized/README.md): a separate build target, not the complete published image.
- [A10G method record](promotion/A10G-PERFORMANCE.md): retained preparation methodology for the completed September gate.
- [AWS controller on main](../ops/aws-gpu-execution/README.md): historical scoped controller, not a standing launch authorization.
- [PQB candidate assessment](pqb/ASSESSMENT.md): a separate worker for PQB vaults, with a [published TLS-fixed release](pqb/2026-11-12-tls-replacement.md) and explicit component applicability limits.
- [PQB A10G measurement, 11 November](pqb/2026-11-11-a10g-measurement.md): native correctness cases and matched timing of that candidate.
- [PQB full-unit validation](pqb/2026-11-11-full-unit-validation.md): all three largest native units, with exact source identities and retained receipts.
- [PQB supplemental validation](pqb/2026-11-11-correctness-consumer-validation.md): 13 native correctness cases, pinned consumer CPU compatibility, PQB image scan and verified cleanup.
- [Complete public PQB transport solve](pqb/2026-11-11-public-transport-solve.md): three production-predicate stages through actual consumer Batch/S3 modules, independent CPU/native libsecp256k1 checks, cost accounting and verified cleanup; that older runtime retains its original identity.
- [Upstream PQB on 8× RTX 4090, 2 December](pqb/2026-12-02-runpod-upstream-verification.md): upstream `e99da3d` (history rewritten; grinder bytes unchanged) built from source on RunPod, exact self-tests on every card, rates 0.99× upstream's 4090 figures, verified cleanup. Upstream code only, not our worker.
- [Licensing](../LICENSES.md): upstream notices and redistribution scope.

## Historical records

The dated files under `docs/promotion/archive/` preserve observations and plans at their
recorded dates. September 25 HOLD statements and pending gate lists were
superseded for the exact published artifact by the September 26 publication
record; the October 1 records apply to the v0.3.0 artifact. They do not apply
unchanged to new artifacts, and are not instructions to restart completed tests. Raw JSON receipts and their paths under `docs/promotion/evidence/` are retained.

[The original sm89 validation batch](../worker/promotion/validation/README.md)
remains a historical reference. Completed one-off September audit workflows and ranked-v1
tooling remain preserved in Git history. Vendored upstream documentation is preserved with
its source snapshot; it is not current qsb-solver operational guidance.
