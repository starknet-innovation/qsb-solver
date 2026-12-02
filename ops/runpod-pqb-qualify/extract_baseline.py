"""Extract the v0.2.0 sm86 `grind` from its OCI image by reading the layers, and bind it by SHA-256.

Runs locally (or in CI). No Docker, no registry access, no container is run:

    python3 -I extract_baseline.py LAYOUT OUT_BINARY OUT_RECEIPT

LAYOUT is either
  - an OCI image archive (tar), such as the signed v0.2.0 release archive with both parts
    concatenated, or
  - an OCI image-layout directory, such as one written by
    `skopeo copy --all --preserve-digests docker://ghcr.io/starknet-innovation/qsb-solver@sha256:bcc69b5d... oci:DIR`.

It refuses, before writing anything, unless:
  - the layout holds exactly one root image whose digest is the pinned v0.2.0 image (index) digest;
  - that index has exactly one linux/amd64 manifest, with the pinned platform digest, and that
    manifest names the pinned config digest;
  - every blob it reads hashes to its digest and has its descriptor's size;
  - no layer member has an absolute or `..` name, no layer replaces `opt` or `opt/qsb-pqb` with a
    non-directory, and the final `opt/qsb-pqb/grind` (after whiteouts) is a regular file, not a
    symlink or hard link;
  - that file's SHA-256 is the pinned v0.2.0 grind hash.

Then it writes OUT_BINARY (mode 0755, must not exist) and OUT_RECEIPT (JSON, must not exist): image,
platform, config and layer digests, the path, SHA-256, size, and for an archive its own SHA-256 and
whether it is the signed release archive. Python stdlib only. Gzip and uncompressed layers only;
zstd is refused.
"""
import gzip
import hashlib
import json
import os
import re
import sys
import tarfile
from pathlib import Path, PurePosixPath

# Pinned from docs/pqb/evidence/adoption-2026-11-18/qualification.json:
#   identity.imageDigest, identity.platformDigest, identity.configDigest and grinderSha256.
# The same image digest is publication-readback.json's "image" (release pqb-aws-sm86-v0.2.0), and
# the same grind hash is buildReceipt.binarySha256 / binding.files.grind in every unit result of
# virginia/native.json.gz. The path is worker/pqb/Dockerfile's runtime stage
# (`COPY --from=build /opt/qsb-pqb/grind ...` with WORKDIR /opt/qsb-pqb).
V020 = dict(
    imageDigest='sha256:bcc69b5d33ac7ddbabd5a8822081acef275c02cf0232f93bd04fab0865a16f78',
    platformDigest='sha256:bac292c25253064e3cf65a82d4ae08f71f713254b992bb4a69d27b8f1bc7ea28',
    configDigest='sha256:f49d0bd97c4230371061d9ade15b6c2741e16c4d21029150e1879b16aa02bf32',
    path='opt/qsb-pqb/grind',
    sha256='c41083a84dd82e9b93778bbc77e6e2c133dd90a0e1327dad239ac14d2b254e07',
)
# qualification.json archiveSha256 (= publication-readback.json signedArchiveSha256). Recorded in the
# receipt, not required: a registry-pulled layout is a different file with the same image digest.
SIGNED_ARCHIVE_SHA256 = 'a490824df9cde12774ab3b2c341dcf078866e085d5f31eae7d49db692e6ede11'
EVIDENCE = 'docs/pqb/evidence/adoption-2026-11-18/qualification.json'
RECEIPT_FORMAT = 'qsb-pqb-baseline-extract-v1'

DIGEST = re.compile(r'sha256:[0-9a-f]{64}')
BLOB_NAME = re.compile(r'blobs/sha256/[0-9a-f]{64}')
INDEX_TYPES = ('application/vnd.oci.image.index.v1+json',
               'application/vnd.docker.distribution.manifest.list.v2+json')
GZIP_LAYERS = ('application/vnd.oci.image.layer.v1.tar+gzip',
               'application/vnd.docker.image.rootfs.diff.tar.gzip')
PLAIN_LAYERS = ('application/vnd.oci.image.layer.v1.tar',
                'application/vnd.docker.image.rootfs.diff.tar')
MAX_METADATA = 4 << 20
MAX_TARGET = 256 << 20
CHUNK = 1 << 20


class ExtractError(Exception):
    pass


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as stream:
        for data in iter(lambda: stream.read(CHUNK), b''):
            digest.update(data)
    return digest.hexdigest()


class Layout:
    """Read-only access to the blobs of an OCI archive (tar) or image-layout directory."""

    def __init__(self, path):
        self.path = Path(path)
        if self.path.is_symlink():
            raise ExtractError('layout path is a symlink')
        self.tar = None
        if self.path.is_dir():
            self.kind = 'directory'
        elif self.path.is_file():
            self.kind = 'archive'
            self.tar = tarfile.open(self.path, 'r:')
            try:
                self.index_members()
            except BaseException:
                self.tar.close()
                raise
        else:
            raise ExtractError('%s is neither an OCI archive nor an OCI layout directory' % path)

    def index_members(self):
        self.members = {}
        for member in self.tar.getmembers():
            name = member.name.rstrip('/')
            if member.isdir():
                continue
            if (not member.isfile() or name in self.members or name.startswith('/')
                    or '..' in PurePosixPath(name).parts):
                raise ExtractError('unsafe or duplicate OCI archive member: %r' % member.name)
            if name not in ('oci-layout', 'index.json') and not BLOB_NAME.fullmatch(name):
                raise ExtractError('unexpected OCI archive member: %r' % name)
            self.members[name] = member

    def close(self):
        if self.tar is not None:
            self.tar.close()

    def open(self, name):
        if self.tar is not None:
            if name not in self.members:
                raise ExtractError('missing from the OCI archive: ' + name)
            return self.tar.extractfile(self.members[name])
        target = self.path / name
        for part in [self.path / 'blobs', self.path / 'blobs/sha256', target]:
            if part.is_symlink():
                raise ExtractError('symlink in the OCI layout: %s' % part.relative_to(self.path))
        if not target.is_file():
            raise ExtractError('missing from the OCI layout: ' + name)
        return open(target, 'rb')

    def small(self, name):
        with self.open(name) as stream:
            data = stream.read(MAX_METADATA + 1)
        if len(data) > MAX_METADATA:
            raise ExtractError('oversized OCI metadata: ' + name)
        return data

    def blob(self, desc):
        """A small blob's bytes, checked against its descriptor's digest and size."""
        name = blob_name(desc)
        data = self.small(name)
        if len(data) != desc.get('size') or 'sha256:' + hashlib.sha256(data).hexdigest() != desc['digest']:
            raise ExtractError('blob %s does not match its descriptor' % desc['digest'])
        return data


def blob_name(desc):
    digest = desc.get('digest') if isinstance(desc, dict) else None
    if not isinstance(digest, str) or not DIGEST.fullmatch(digest):
        raise ExtractError('invalid OCI digest: %r' % (digest,))
    return 'blobs/sha256/' + digest[7:]


class HashingReader:
    """A forward-only file object that hashes and counts everything read through it."""

    def __init__(self, raw):
        self.raw, self.digest, self.size = raw, hashlib.sha256(), 0

    def read(self, n=-1):
        data = self.raw.read(n)
        self.digest.update(data)
        self.size += len(data)
        return data

    def drain(self):
        while self.read(CHUNK):
            pass


def resolve_image(layout, pins):
    """(platform manifest descriptor, manifest) after checking the pinned index, platform and config."""
    if json.loads(layout.small('oci-layout')).get('imageLayoutVersion') != '1.0.0':
        raise ExtractError('unsupported OCI layout version')
    roots = json.loads(layout.small('index.json')).get('manifests') or []
    if len(roots) != 1:
        raise ExtractError('expected exactly one root image in index.json, found %d' % len(roots))
    root = roots[0]
    if root.get('digest') != pins['imageDigest']:
        raise ExtractError('root image digest %s is not the pinned v0.2.0 digest %s'
                           % (root.get('digest'), pins['imageDigest']))
    index = json.loads(layout.blob(root))
    if index.get('mediaType', root.get('mediaType')) not in INDEX_TYPES:
        raise ExtractError('the pinned root is not an image index')
    platforms = [m for m in index.get('manifests') or []
                 if (m.get('platform') or {}).get('architecture') == 'amd64'
                 and (m.get('platform') or {}).get('os') == 'linux'
                 and not (m.get('platform') or {}).get('variant')]
    if len(platforms) != 1:
        raise ExtractError('expected exactly one linux/amd64 manifest, found %d' % len(platforms))
    if platforms[0].get('digest') != pins['platformDigest']:
        raise ExtractError('platform manifest %s is not the pinned %s'
                           % (platforms[0].get('digest'), pins['platformDigest']))
    manifest = json.loads(layout.blob(platforms[0]))
    config = manifest.get('config') or {}
    if config.get('digest') != pins['configDigest']:
        raise ExtractError('config %s is not the pinned %s' % (config.get('digest'), pins['configDigest']))
    layout.blob(config)
    layers = manifest.get('layers')
    if not isinstance(layers, list) or not layers:
        raise ExtractError('manifest lists no layers')
    return platforms[0], manifest


def member_name(member):
    name = member.name
    while name.startswith('./'):
        name = name[2:]
    name = name.rstrip('/')
    parts = PurePosixPath(name).parts
    if name.startswith('/') or '..' in parts:
        raise ExtractError('unsafe layer member name: %r' % member.name)
    return name


def scan_layer(layout, desc, target):
    """(deletes, found) for target in one layer. Hashes the whole blob before returning."""
    media = desc.get('mediaType')
    if media not in GZIP_LAYERS + PLAIN_LAYERS:
        raise ExtractError('unsupported layer media type %r' % media)
    ancestors = {'/'.join(target.split('/')[:i]) for i in range(1, target.count('/') + 1)}
    deletes, found = False, None
    with layout.open(blob_name(desc)) as raw:
        hashing = HashingReader(raw)
        stream = gzip.GzipFile(fileobj=hashing, mode='rb') if media in GZIP_LAYERS else hashing
        try:
            with tarfile.open(fileobj=stream, mode='r|') as layer:
                for member in layer:
                    name = member_name(member)
                    directory, _, leaf = name.rpartition('/')
                    if leaf == '.wh..wh..opq':
                        if directory == '' or directory in ancestors:
                            deletes = True
                        continue
                    if leaf.startswith('.wh.'):
                        whited = (directory + '/' if directory else '') + leaf[4:]
                        if whited == target or whited in ancestors:
                            deletes = True
                        continue
                    if name in ancestors and not member.isdir():
                        raise ExtractError('layer %s replaces %s with a non-directory (%s)'
                                           % (desc['digest'], name, 'symlink' if member.issym() else 'file'))
                    if name != target:
                        continue
                    if found is not None:
                        raise ExtractError('layer %s lists %s twice' % (desc['digest'], target))
                    if not member.isreg():
                        kind = 'symlink' if member.issym() else 'hard link' if member.islnk() else 'non-regular entry'
                        raise ExtractError('%s in layer %s is a %s, not a regular file' % (target, desc['digest'], kind))
                    if member.size > MAX_TARGET:
                        raise ExtractError('%s is larger than %d bytes' % (target, MAX_TARGET))
                    data = layer.extractfile(member).read()
                    found = dict(data=data, mode=member.mode)
            if media in GZIP_LAYERS:
                while stream.read(CHUNK):      # rest of the compressed stream, so the trailer is checked
                    pass
        except (tarfile.TarError, OSError, EOFError) as error:
            raise ExtractError('layer %s is not a readable tar: %s' % (desc['digest'], error))
        hashing.drain()
    if 'sha256:' + hashing.digest.hexdigest() != desc['digest'] or hashing.size != desc.get('size'):
        raise ExtractError('layer blob %s does not match its descriptor' % desc['digest'])
    return deletes, found


def extract(layout_path, pins=V020):
    """(binary bytes, receipt dict). Raises ExtractError on any mismatch; writes nothing."""
    layout = Layout(layout_path)
    try:
        platform, manifest = resolve_image(layout, pins)
        state = None
        for desc in manifest['layers']:
            deletes, found = scan_layer(layout, desc, pins['path'])
            if deletes:
                state = None
            if found is not None:
                state = dict(found, layer=desc['digest'])
    finally:
        layout.close()
    if state is None:
        raise ExtractError('/%s is not in the image' % pins['path'])
    data = state['data']
    digest = hashlib.sha256(data).hexdigest()
    if digest != pins['sha256']:
        raise ExtractError('/%s has SHA-256 %s, the pinned v0.2.0 grind is %s' % (pins['path'], digest, pins['sha256']))
    receipt = dict(format=RECEIPT_FORMAT, status='extracted', evidence=EVIDENCE,
                   imageDigest=pins['imageDigest'], platformDigest=platform['digest'],
                   configDigest=manifest['config']['digest'], layerDigest=state['layer'],
                   path='/' + pins['path'], sha256=digest, size=len(data), layerMode='%04o' % (state['mode'] & 0o7777),
                   source=dict(kind=layout.kind))
    if layout.kind == 'archive':
        archive = sha256_file(layout_path)
        receipt['source'].update(archiveSha256=archive, signedReleaseArchive=archive == SIGNED_ARCHIVE_SHA256)
    return data, receipt


def write_outputs(data, receipt, binary, receipt_path):
    binary, receipt_path = Path(binary), Path(receipt_path)
    for path in (binary, receipt_path):
        if os.path.lexists(path):
            raise ExtractError('%s exists; outputs are never overwritten' % path)
    fd = os.open(binary, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o755)
    with os.fdopen(fd, 'wb') as stream:
        stream.write(data)
    os.chmod(binary, 0o755)
    with open(receipt_path, 'x') as stream:
        stream.write(json.dumps(receipt, indent=1, sort_keys=True) + '\n')


def main(argv=None):
    args = sys.argv[1:] if argv is None else argv
    if len(args) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        data, receipt = extract(args[0])
        write_outputs(data, receipt, args[1], args[2])
    except (ExtractError, OSError, ValueError) as error:
        print('extract failed: %s' % error, file=sys.stderr)
        return 1
    print(json.dumps(receipt, sort_keys=True))
    return 0


if __name__ == '__main__':
    sys.exit(main())
