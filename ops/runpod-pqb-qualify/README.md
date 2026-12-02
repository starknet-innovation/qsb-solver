# RunPod in-pod PQB qualification

**Nothing in this directory authorizes a launch, a registry push, spending, publication or
enrollment.** Each needs its own go-ahead under the sm89 plan
(`docs/pqb/sm89-rtx4090-runpod-qualification-plan.md`, branch `claude/pqb-sm89-4090-plan`) and `AGENTS.md`. These tools only run inside a pod
that an authorized session already created, and locally afterwards.

A RunPod pod is itself a container, with no Docker on the host, so the
`ops/aws-gpu-execution/host-pqb-*.sh` wrappers cannot run there. `run_in_pod.py` runs the same
committed programs directly, as separate `python3` processes.

## Files

| File | Where | Role |
|---|---|---|
| `stage_inputs.py` | local and pod | Copies the public gate (`qualify_image.verify_gate` inventory plus `gate/SHA256SUMS`) and `comparison/compare_ranked.py` from a checkout, and writes the input manifest. |
| `run_in_pod.py` | pod | The one-shot runner. |
| `export_chunks.py` | pod | Prints one hashed base64 chunk of the finished result per `exec-pod` call. |
| `reassemble.py` | local | Verifies every chunk, the archive and `SHA256SUMS`; extracts. |

## What the runner runs

Stops at the first failure. The image under test is installed at `/opt/qsb-pqb` (fixed:
`qualify_image.py` and `compare_ranked.py` import it from there).

1. **environment**: refuses unless the fixed deadline leaves 3,650 s plus the collection margin
   (default 600 s). Records `nvidia-smi -q`, the `name,uuid,driver_version,compute_cap,clocks.max.sm,power.limit`
   query, the installed `binding.json`/`build-receipt.json`, every worker file hash and the baseline
   hash. Requires exactly one GPU whose compute capability and name match `--cuda-arch`
   (`89` = RTX 4090, `86` = A10G), binary/binding/receipt agreement, the gate binding equal to
   the installed one, the baseline SHA-256, the 14-case `expected.json`, and the staged inputs equal
   to the manifest. It also refuses a `compare_ranked.py` that would fail late (different
   `BASELINE_SHA`, or an A10G device check on sm89).
2. **gate**: `gate/run_measure.py BUNDLE gate/result.json --correctness-only`, with the 120 s runner
   budget and 180 s outer bound of `host-pqb-measure.sh`'s correctness profile. All 14 cases must
   pass on a named native device.
3. **units**: `gate/qualify_all.py gate units DEADLINE ARCH` (3,100 s outer bound, 3,200 s minimum,
   as `host-pqb-final-image.sh all`). `qualify_image.py` re-runs the 14-case gate before each unit.
   The deadline passed to it keeps the comparison and collection reservations.
4. **comparison**: `comparison/compare_ranked.py gate BASELINE comparison/samples DEADLINE`, as
   `host-pqb-ranked-comparison.sh`: 3 interleaved pairs per stage, 18 samples required.
5. **reverify**: the manifest, every worker file and the baseline again. Runs after a failure too,
   whenever step 1 recorded the worker hashes.

Children get `PYTHONDONTWRITEBYTECODE=1`, no `QG_*`/`QSB_MEASURE_*` overrides and no
credential-like variables (names matching key/token/secret/password/auth; the names, never the
values, are recorded). Each runs in its own session and its process group is killed on timeout.
No deadline is ever extended.

### CLI

```
python3 run_in_pod.py --inputs DIR --manifest FILE --manifest-sha256 HEX \
    --baseline FILE --baseline-sha256 HEX --deadline EPOCH \
    --image-ref REGISTRY/NAME@sha256:HEX --source-commit HEX40 \
    [--source-checkout CLONE] [--cuda-arch 86|89] [--collect-margin SECONDS] OUTDIR
```

Exit 0 only if every step passed; 1 after the marker otherwise; 2 if `OUTDIR` exists (nothing is
written into it) or arguments are invalid (checked before the marker).

### Output (`OUTDIR`, the one-shot marker)

```
result.json            overall status, per-step status/details/error, notRun, failedSteps, deviations
exit-code.txt
SHA256SUMS             every other file in OUTDIR
manifest-before.json   manifest-after.json   reverify.json
environment/           identity.json nvidia-smi-q.txt gpu.csv binding.json build-receipt.json
                       worker-files.json binaries.json [source-checkout.json]
gate/                  run_measure result.json [failed-invocations/]
units/                 qualify_all result.json, pinning/ round0/ round1/ (native logs, small-cases/)
comparison/samples/    compare_ranked samples and completion.json
logs/                  <step>.stdout.log <step>.stderr.log <step>.invocation.json
```

Native logs stay as written, because the unit receipts hash them; the export archive compresses them.

## Inputs

Public and synthetic only. Before the run, locally: obtain `binding.json` and `oci-identity.json`
from the CI build artifact, commit them, run `stage_inputs.py` and commit the manifest it prints;
record the manifest SHA-256 for `--manifest-sha256`. In the pod: clone this repository at that
exact commit, run `stage_inputs.py` again from the clone, then `run_in_pod.py` with the committed
manifest. The baseline is the previous release's `grind`, bound by SHA-256. No wallet, key, seed,
funded output or provider credential belongs in the pod.

## Export procedure

`exec-pod` allows one command per call, at most 25 s, with limited output.

1. `python3 export_chunks.py OUTDIR --index 0` (default `--chunk-bytes 49152`, about 66 KB of output).
   The first call verifies `SHA256SUMS` and writes `OUTDIR.tar.gz` and `OUTDIR.tar.gz.sha256` once,
   deterministically. Its header line gives `total`.
2. `cat OUTDIR.tar.gz.sha256` once, separately.
3. Indices `1 … total-1`, same `--chunk-bytes`. Save each call's output verbatim.
4. Locally: `python3 reassemble.py --out NEW_DIR --archive-sha256 HEX capture-*.txt`. It refuses a
   missing, corrupted or foreign chunk, keeps `NEW_DIR.tar.gz`, extracts by hand (regular files and
   directories only) and checks `SHA256SUMS`.

A stale `OUTDIR.tar.gz.partial` (interrupted call) is never overwritten: inspect and remove it by
hand. A 5 MB incompressible directory makes 102 chunks; local export and reassembly take seconds,
so the transfer time is dominated by `exec-pod` round trips, which must be measured in the
rehearsal.

## Deviations from the AWS harness (recorded in `result.json`)

| AWS host harness | RunPod pod | Mitigation |
|---|---|---|
| `--network none` | Network available | Used only for the clone; credential-like variables removed from children |
| Read-only root, dropped capabilities | Writable root | Inputs, worker files and baseline hashed before and after |
| Image from an attested OCI archive | Pulled from a registry by digest | Digest recorded and compared with `oci-identity.json`; installed files checked against `binding.json` |
| Committed AWS controller collection | Chunked `exec-pod` | Chunk, archive and `SHA256SUMS` hashes |
| Dedicated EC2 host | Shared provider host | GPU UUID, driver, VBIOS, clocks and power limit recorded |

`imageDigestMatchesGateIdentity` is recorded, not enforced: a registry push may re-encode the
manifest. Reviewers decide whether a mismatch is acceptable.

## Tests

`python3 -m unittest tests.test_runpod_pqb_qualify -v`. The gate runs the real
`run_measure.py --correctness-only` on the CPU-emulated grinder (with an explicit, recorded
emulation override); the units step runs the real `qualify_all.py` with a stand-in unit runner;
the comparison and `nvidia-smi` are stand-ins. None of it is GPU evidence.
