# sm89 Phase 2 evidence (2 December 2026)

Local only: no pod was created and nothing was spent. Public inputs only.

## v0.2.0 baseline extraction (real image)

`ops/runpod-pqb-qualify/extract_baseline.py` was run on an OCI layout built from registry bytes
of `ghcr.io/starknet-innovation/qsb-solver@sha256:bcc69b5d…`: the root index and amd64 manifest
from `crane manifest`, the config and all 24 layers from `crane blob`, every blob re-hashed
against its digest. Exit 0; every check passed. `baseline-extract.json` is its receipt.

| | |
|---|---|
| Root index | `v020-root-index.json`, SHA-256 `bcc69b5d…a16f78` (the pinned image digest) |
| amd64 manifest | `v020-platform-manifest.json`, SHA-256 `bac292c2…7ea28` (pinned) |
| `grind` | `/opt/qsb-pqb/grind`, 4,212,088 bytes, layer mode 0755, SHA-256 `c41083a8…254e07` = `grinderSha256` in `../adoption-2026-11-18/qualification.json` |
| `file` | ELF 64-bit x86-64 PIE, dynamically linked (glibc), not stripped |

The binary itself is not committed here; it is committed only at the fetch-plan input commit A
(see the [run book](../../sm89-phase3-runbook.md)).

## Collection rehearsal

`collection-rehearsal.md` (summary), `collection-rehearsal.json` (full record; scratch paths
shortened to `scratch/`) and `collection-rehearse.py` (driver). A 5.06 MB incompressible result
was exported one `export_chunks.py` process per chunk, wrapped as exec-pod would return it, and
reassembled. It found and fixed two defects (JSON-wrapped captures rejected; maximum chunk size
above exec-pod's 1 MiB stdout cap). Recommended `--chunk-bytes 393216`. No real exec-pod
transfer was timed.
