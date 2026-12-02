# sm89 Phase 2 collection rehearsal (local, 2026-12-02)

This rehearsal ran locally on synthetic public data. No pod was created and nothing was spent. Base commit: `b364499` on `claude/pqb-sm89-phase2`. The fixes below landed in the same PR as this record. The full record is in `collection-rehearsal.json`, and the driver is `collection-rehearse.py`, both in this directory.

## Limits
- **exec-pod:** each call waits 1-25 s (default 20). A command that is still running keeps running after the call stops waiting. `stdout` and `stderr` are each capped at 1 MiB; anything past the cap is cut and `truncated=true` is set. A request body over 1 MiB returns 413. Sources: docs.runpod.io/api-reference-v2/pods/run-a-command-in-a-pod, and the RunPod MCP `exec-pod` schema (both read 2026-12-02).
- **Claude Code (the operator's client):** an MCP result over 50,000 characters, or over the token limit (default 25,000 tokens), is saved to a file in the session's `tool-results` directory. Source: code.claude.com/docs/en/mcp#mcp-output-limits-and-warnings. On this machine the saved file had the form `{"text": "<tool text>"}`. The exec-pod tool text is itself pretty-printed JSON containing `stdout`.
- **The exec-pod output cap is not the constraint.** The default 48 KiB chunk prints 66,860 bytes, which is 6.4% of the cap.

## Measured (synthetic OUTDIR: 5,169,245 bytes, 14 files, mostly random data; archive about 5,064,4xx bytes)
| --chunk-bytes | chunks | max stdout per call | export call (first / later median) | all local export calls | reassembly |
|---|---|---|---|---|---|
| 49152 (default) | 104 | 66,860 B | 0.14 s / 0.053 s | 5.6 s | 0.53-0.58 s |
| 393216 | 13 | 531,647 B | 0.14 s / 0.057 s | 0.83 s | 0.14-0.22 s |
| 524288 (new max) | 10 | 708,709 B | 0.15 s / 0.051 s | 0.61 s | 0.14-0.20 s |

Every reassembled tree was byte-identical to the source.

## Estimated wall time over exec-pod
- **Assumption:** each call costs 0.62 s of exec-pod overhead (median; p90 1.06 s, from 74 calls on 2 Dec) plus a 2.6 s operator turn gap (median; p90 8.2 s, from 77 gaps) plus the command time. There is one extra `cat` call for the `.sha256` file.
- **Not included:** the time to transfer the output itself, which was not measured.

| --chunk-bytes | calls | median | p90 |
|---|---|---|---|
| 49152 | 105 | about 5.7 min | about 16 min (exceeds the 600 s collect margin) |
| 393216 | 14 | about 46 s | about 2.2 min |

## Defect found and fixed
1. **JSON captures were rejected.** Before the fix, `reassemble.py` reported "no chunks found" for captures in the form the exec-pod tool returns: JSON with the chunk escaped inside `stdout`, and the Claude Code saved file `{"text": ...}` that wraps it. It failed closed, but it could not use the operator's real captures. The fix adds `candidates()`, which also scans the decoded JSON strings, so every hash check still applies.
2. **The maximum chunk size could not fit the cap.** `export_chunks.py` allowed `MAX_CHUNK_BYTES` up to 1 MiB, which prints about 1.42 MB and is always cut by exec-pod. The maximum is now 512 KiB, which prints 708,709 bytes.
3. **Tests:** two new tests in `ExecPodCaptureTest`. The full suite ran 379 tests: OK, 1 skipped.

## Failure modes
These all fail with exit 1 and no output directory is created, both before and after the fix, at every chunk size:
- **Missing chunk:** "missing chunks [1]".
- **Duplicated chunk with different bytes** (its own hash is valid): "two different captures of chunk 1".
- **Capture truncated mid-output, END marker lost:** "missing chunks [1]".
- **Body lines dropped, markers kept:** "does not match its SHA-256 or length".
- **Wrong `--archive-sha256`:** "differs from the separately captured".

## Recommendation and remaining gaps
- **Recommendation:** pass `--chunk-bytes 393216` and reassemble directly from the saved `tool-results` files. The default was left unchanged.
- **Gap: real transfer.** No real exec-pod transfer was measured.
- **Gap: last chunk.** A final chunk of 50,000 characters or fewer arrives inline in the conversation. It has to be written to a file by hand, and the hashes catch any transcription error.
- **Gap: saved-file format.** The format of a saved exec-pod result is inferred from another RunPod MCP tool, not observed for exec-pod itself.
- **Gap: README.** The README export procedure still names the 49152 default and says to capture "verbatim". It needs a follow-up; the README was outside this task's edit scope.
