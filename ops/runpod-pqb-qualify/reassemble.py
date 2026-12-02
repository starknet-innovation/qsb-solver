"""Reassemble and verify a result directory from captured export_chunks.py outputs. Runs locally.

    python3 reassemble.py --out DIR [--archive-sha256 HEX] CAPTURE [CAPTURE ...]

Each CAPTURE is a text file holding one or more captured chunk outputs, in any order, with any
surrounding text, or the exec-pod JSON result (also as saved by Claude Code in a {"text": ...}
tool-results file), whose JSON strings are decoded and searched. Every chunk must be present exactly once (an identical repeat is tolerated),
each chunk must match its own SHA-256, and the joined archive must match the archive SHA-256 that
every header names and, if given, --archive-sha256 (captured separately from OUTDIR.tar.gz.sha256).
The archive is kept as DIR.tar.gz, then extracted into DIR (which must not exist) by hand:
regular files and directories only, no absolute or parent paths. Finally DIR/SHA256SUMS must
list exactly the extracted files with matching hashes. Exits non-zero on any mismatch. The pod
output is untrusted data: nothing extracted is executed. Python stdlib only.
"""
import argparse
import base64
import binascii
import hashlib
import io
import json
import re
import sys
import tarfile
from pathlib import Path, PurePosixPath

FORMAT = 'qsb-chunk-v1'
BLOCK = re.compile(r'^QSB-CHUNK-BEGIN (\{[^\n]*\})[ \t]*\r?\n(.*?)^QSB-CHUNK-END (\{[^\n]*\})[ \t]*$', re.M | re.S)
HEX64 = re.compile(r'[0-9a-f]{64}')


class ReassemblyError(Exception):
    pass


def candidates(text, depth=0):
    """The text itself and, if it is JSON, every string inside it, recursively (bounded depth).

    The exec-pod tool returns {"stdout": "...", ...} with the chunk JSON-escaped, and Claude Code
    saves a result over 50,000 characters as {"text": "<that JSON>"}. Either file is accepted as
    captured; the decoded strings go through the same hash checks as plain text.
    """
    yield text
    if depth >= 4:
        return
    try:
        value = json.loads(text)
    except ValueError:
        return
    stack = [value]
    while stack:
        item = stack.pop()
        if isinstance(item, str):
            yield from candidates(item, depth + 1)
        elif isinstance(item, dict):
            stack.extend(item.values())
        elif isinstance(item, list):
            stack.extend(item)


def parse(texts):
    """{index: (header, bytes)} from all captured texts, every chunk hash checked."""
    chunks = {}
    for text in (c for t in texts for c in candidates(t)):
        for match in BLOCK.finditer(text):
            try:
                header, footer = json.loads(match.group(1)), json.loads(match.group(3))
                data = base64.b64decode(''.join(match.group(2).split()), validate=True)
            except (ValueError, binascii.Error) as error:
                raise ReassemblyError('unreadable chunk: %s' % error)
            index = header.get('index')
            if (header.get('format') != FORMAT or footer.get('index') != index
                    or footer.get('chunkSha256') != header.get('chunkSha256')):
                raise ReassemblyError('chunk header and footer disagree (index %r)' % index)
            if hashlib.sha256(data).hexdigest() != header['chunkSha256'] or len(data) != header.get('length'):
                raise ReassemblyError('chunk %r does not match its SHA-256 or length' % index)
            if index in chunks:
                if chunks[index][1] != data:
                    raise ReassemblyError('two different captures of chunk %r' % index)
                continue
            chunks[index] = (header, data)
    if not chunks:
        raise ReassemblyError('no chunks found')
    return chunks


def join(chunks, archive_sha256=None):
    headers = [h for h, _ in chunks.values()]
    keys = ('total', 'chunkBytes', 'archiveSha256', 'archiveBytes')
    first = {k: headers[0].get(k) for k in keys}
    if any({k: h.get(k) for k in keys} != first for h in headers):
        raise ReassemblyError('chunks come from different archives or chunk sizes')
    total, size, digest = first['total'], first['chunkBytes'], first['archiveSha256']
    if not isinstance(total, int) or total < 1 or not HEX64.fullmatch(str(digest)):
        raise ReassemblyError('invalid chunk header')
    missing = sorted(set(range(total)) - set(chunks))
    if missing or set(chunks) - set(range(total)):
        raise ReassemblyError('missing chunks %s of %d' % (missing[:20], total))
    for index, (header, data) in chunks.items():
        if header['offset'] != index * size or (index < total - 1 and len(data) != size):
            raise ReassemblyError('chunk %d has the wrong offset or length' % index)
    raw = b''.join(chunks[i][1] for i in range(total))
    if len(raw) != first['archiveBytes'] or hashlib.sha256(raw).hexdigest() != digest:
        raise ReassemblyError('joined archive does not match the archive SHA-256 in the headers')
    if archive_sha256 is not None and digest != archive_sha256:
        raise ReassemblyError('archive SHA-256 %s differs from the separately captured %s' % (digest, archive_sha256))
    return raw, digest


def extract(raw, out):
    """Extract regular files and directories only, writing each path ourselves."""
    out.mkdir()
    names = set()
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:gz') as tar:
        for member in tar.getmembers():
            path = PurePosixPath(member.name)
            if (not member.name or path.is_absolute() or '..' in path.parts or member.name in names
                    or not (member.isfile() or member.isdir())):
                raise ReassemblyError('unsafe archive member: %r' % member.name)
            names.add(member.name)
            target = out.joinpath(*path.parts)
            if member.isdir():
                target.mkdir(parents=True, exist_ok=True)
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(member) as source, open(target, 'xb') as dest:
                dest.write(source.read())
            target.chmod(0o644)                  # retained data, never executed here


def verify_sums(out):
    listed = {}
    for line in (out / 'SHA256SUMS').read_text().splitlines():
        digest, sep, name = line.partition('  ')
        if not sep or not HEX64.fullmatch(digest) or name in listed:
            raise ReassemblyError('invalid SHA256SUMS line: %r' % line[:200])
        listed[name] = digest
    actual = {p.relative_to(out).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in out.rglob('*') if p.is_file()}
    actual.pop('SHA256SUMS', None)
    if actual != listed:
        bad = sorted(n for n in set(actual) | set(listed) if actual.get(n) != listed.get(n))
        raise ReassemblyError('extracted files differ from SHA256SUMS: %s' % bad[:20])
    return len(listed)


def reassemble(texts, out, archive_sha256=None):
    out = Path(out)
    raw, digest = join(parse(texts), archive_sha256)
    kept = out.with_name(out.name + '.tar.gz')
    with open(kept, 'xb') as stream:            # the original archive is retained, never replaced
        stream.write(raw)
    extract(raw, out)
    files = verify_sums(out)
    result = {}
    try:
        result = json.loads((out / 'result.json').read_text())
    except (OSError, ValueError):
        # result.json is a summary only: the hashes above are the verdict. A missing or unreadable
        # one is reported as resultStatus None, never as a pass.
        pass
    return dict(archive=str(kept), archiveSha256=digest, archiveBytes=len(raw), files=files,
                resultStatus=result.get('status'), failedSteps=result.get('failedSteps'), notRun=result.get('notRun'))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--archive-sha256')
    parser.add_argument('captures', nargs='+', type=Path)
    args = parser.parse_args(argv)
    if args.archive_sha256 is not None and not HEX64.fullmatch(args.archive_sha256):
        parser.error('invalid archive SHA-256')
    try:
        summary = reassemble([p.read_text() for p in args.captures], args.out, args.archive_sha256)
    except (ReassemblyError, FileExistsError, tarfile.TarError, OSError) as error:
        print('reassembly failed: %s: %s' % (type(error).__name__, error), file=sys.stderr)
        return 1
    print(json.dumps(summary, indent=1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
