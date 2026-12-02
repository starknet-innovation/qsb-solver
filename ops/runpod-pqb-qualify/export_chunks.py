"""Print one hashed base64 chunk of a finished result directory. Runs inside the pod.

    python3 export_chunks.py OUTDIR [--chunk-bytes N] --index I

RunPod exec-pod runs one command per call, for at most 25 s, with limited output. The first call
checks OUTDIR/SHA256SUMS and writes a deterministic OUTDIR.tar.gz once, with OUTDIR.tar.gz.sha256
beside it; later calls reuse it after re-hashing it, and never rebuild or overwrite it. Each call
prints:

    QSB-CHUNK-BEGIN {"index": I, "total": T, "chunkSha256": ..., "archiveSha256": ..., ...}
    <base64 of raw bytes [I*N, (I+1)*N), wrapped at 76 columns>
    QSB-CHUNK-END {"index": I, "chunkSha256": ...}

Reassemble the captured outputs locally with reassemble.py. Python stdlib only.
"""
import argparse
import base64
import gzip
import hashlib
import json
import math
import os
import sys
import tarfile
from pathlib import Path

FORMAT = 'qsb-chunk-v1'
DEFAULT_CHUNK_BYTES = 48 * 1024          # 64 KiB of base64 per call
# exec-pod cuts stdout at 1 MiB (docs.runpod.io/api-reference-v2/pods/run-a-command-in-a-pod).
# 512 KiB of raw bytes prints about 709 KB (base64 plus line breaks and the two marker lines).
MIN_CHUNK_BYTES, MAX_CHUNK_BYTES = 1024, 512 * 1024


class ExportError(Exception):
    pass


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def verify_sums(root):
    """OUTDIR must be a finished runner output: SHA256SUMS lists exactly its files, all matching."""
    root = Path(root)
    sums = root / 'SHA256SUMS'
    if not sums.is_file() or not (root / 'exit-code.txt').is_file():
        raise ExportError('no SHA256SUMS/exit-code.txt: the run has not finished')
    listed = {}
    for line in sums.read_text().splitlines():
        digest, _, name = line.partition('  ')
        listed[name] = digest
    actual = {}
    for path in root.rglob('*'):
        rel = path.relative_to(root).as_posix()
        if path.is_symlink() or not (path.is_file() or path.is_dir()):
            raise ExportError('not a regular file or directory: ' + rel)
        if path.is_file() and rel != 'SHA256SUMS':
            actual[rel] = sha256_file(path)
    if actual != listed:
        raise ExportError('result directory differs from its SHA256SUMS')
    return len(listed)


def write_archive(root, stream):
    """A byte-for-byte reproducible tar.gz: sorted entries, fixed owner, mode and mtime."""
    root = Path(root)
    with gzip.GzipFile(filename='', mode='wb', fileobj=stream, mtime=0, compresslevel=9) as gz:
        with tarfile.open(fileobj=gz, mode='w', format=tarfile.GNU_FORMAT) as tar:
            for path in sorted(root.rglob('*'), key=lambda p: p.relative_to(root).as_posix()):
                info = tarfile.TarInfo(path.relative_to(root).as_posix())
                info.mtime, info.uid, info.gid, info.uname, info.gname = 0, 0, 0, '', ''
                if path.is_dir():
                    info.type, info.mode = tarfile.DIRTYPE, 0o755
                    tar.addfile(info)
                else:
                    info.mode = 0o755 if os.access(path, os.X_OK) else 0o644
                    info.size = path.stat().st_size
                    with open(path, 'rb') as data:
                        tar.addfile(info, data)


def archive(outdir):
    """(path, sha256) of the archive, created once and verified on every later call."""
    outdir = Path(outdir).resolve()
    path = outdir.with_name(outdir.name + '.tar.gz')
    digest_path = outdir.with_name(outdir.name + '.tar.gz.sha256')
    partial = outdir.with_name(outdir.name + '.tar.gz.partial')
    if path.exists() or digest_path.exists():
        if not (path.is_file() and digest_path.is_file()):
            raise ExportError('archive and its .sha256 are not both present; reconcile manually')
        recorded = digest_path.read_text().split()[0]
        if sha256_file(path) != recorded:
            raise ExportError('existing archive differs from its recorded SHA-256')
        return path, recorded
    verify_sums(outdir)
    try:
        stream = open(partial, 'xb')
    except FileExistsError:
        raise ExportError('a partial archive exists (interrupted or concurrent export); reconcile manually')
    with stream:
        write_archive(outdir, stream)
        stream.flush()
        os.fsync(stream.fileno())
    digest = sha256_file(partial)
    os.replace(partial, path)
    with open(digest_path, 'x') as out:
        out.write('%s  %s\n' % (digest, path.name))
        out.flush()
        os.fsync(out.fileno())
    return path, digest


def chunk(outdir, index, chunk_bytes=DEFAULT_CHUNK_BYTES):
    if not MIN_CHUNK_BYTES <= chunk_bytes <= MAX_CHUNK_BYTES:
        raise ExportError('chunk size must be between %d and %d bytes' % (MIN_CHUNK_BYTES, MAX_CHUNK_BYTES))
    path, digest = archive(outdir)
    size = path.stat().st_size
    total = max(1, math.ceil(size / chunk_bytes))
    if not 0 <= index < total:
        raise ExportError('chunk index %d outside 0..%d' % (index, total - 1))
    with open(path, 'rb') as stream:
        stream.seek(index * chunk_bytes)
        data = stream.read(chunk_bytes)
    header = dict(format=FORMAT, index=index, total=total, chunkBytes=chunk_bytes, offset=index * chunk_bytes,
                  length=len(data), chunkSha256=hashlib.sha256(data).hexdigest(), archiveSha256=digest,
                  archiveBytes=size, archive=path.name)
    encoded = base64.b64encode(data).decode()
    body = '\n'.join(encoded[i:i + 76] for i in range(0, len(encoded), 76))
    return ('QSB-CHUNK-BEGIN %s\n%s\nQSB-CHUNK-END %s\n'
            % (json.dumps(header, sort_keys=True), body,
               json.dumps(dict(index=index, chunkSha256=header['chunkSha256']), sort_keys=True)))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('outdir', type=Path)
    parser.add_argument('--chunk-bytes', type=int, default=DEFAULT_CHUNK_BYTES)
    parser.add_argument('--index', type=int, required=True)
    args = parser.parse_args(argv)
    try:
        sys.stdout.write(chunk(args.outdir, args.index, args.chunk_bytes))
    except ExportError as error:
        print('export refused: %s' % error, file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
