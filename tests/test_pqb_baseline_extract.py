"""extract_baseline.py on synthetic OCI layouts (directory and archive), and the baseline plan entry.

No network, no registry, no Docker. The real v0.2.0 image is never read here.
"""
import gzip
import hashlib
import importlib.util
import io
import json
import os
import stat
import tarfile
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OPS = ROOT / 'ops/runpod-pqb-qualify'


def load(name):
    spec = importlib.util.spec_from_file_location('baseline_' + name, OPS / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ex = load('extract_baseline')
staging = load('stage_inputs')
GRIND = b'\x7fELF stand-in v0.2.0 grind (never executed)\n'


def tar_bytes(entries):
    """entries: [(name, kind, payload)] with kind file/dir/symlink/hardlink."""
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode='w', format=tarfile.PAX_FORMAT) as tar:
        for name, kind, payload in entries:
            info = tarfile.TarInfo(name)
            if kind == 'dir':
                info.type, info.mode = tarfile.DIRTYPE, 0o755
                tar.addfile(info)
            elif kind == 'symlink':
                info.type, info.linkname = tarfile.SYMTYPE, payload
                tar.addfile(info)
            elif kind == 'hardlink':
                info.type, info.linkname = tarfile.LNKTYPE, payload
                tar.addfile(info)
            else:
                info.size, info.mode = len(payload), 0o755
                tar.addfile(info, io.BytesIO(payload))
    return buffer.getvalue()


BASE = [('opt', 'dir', None), ('opt/qsb-pqb', 'dir', None), ('opt/qsb-pqb/grind', 'file', GRIND),
        ('opt/qsb-pqb/build-receipt.json', 'file', b'{}')]
LATER = [('opt/qsb', 'symlink', '/opt/qsb-pqb'), ('opt/qsb-pqb/handler.py', 'file', b'# handler\n')]


class Image:
    """A synthetic OCI layout: index -> image index -> amd64 manifest -> config + gzip layers."""

    def __init__(self, layers=(BASE, LATER), plain=False, attestation=True):
        self.blobs = {}
        config = self.blob(json.dumps(dict(architecture='amd64', os='linux')).encode(),
                           'application/vnd.oci.image.config.v1+json')
        descs = []
        for entries in layers:
            raw = tar_bytes(entries)
            if plain:
                descs.append(self.blob(raw, 'application/vnd.oci.image.layer.v1.tar'))
            else:
                descs.append(self.blob(gzip.compress(raw, mtime=0), 'application/vnd.oci.image.layer.v1.tar+gzip'))
        manifest = self.blob(json.dumps(dict(schemaVersion=2, mediaType='application/vnd.oci.image.manifest.v1+json',
                                             config=config, layers=descs)).encode(),
                             'application/vnd.oci.image.manifest.v1+json')
        manifest['platform'] = dict(architecture='amd64', os='linux')
        manifests = [manifest]
        if attestation:      # buildkit's provenance manifest is unknown/unknown; it must be ignored
            other = self.blob(b'{"schemaVersion":2}', 'application/vnd.oci.image.manifest.v1+json')
            other['platform'] = dict(architecture='unknown', os='unknown')
            manifests.append(other)
        index = self.blob(json.dumps(dict(schemaVersion=2, mediaType='application/vnd.oci.image.index.v1+json',
                                          manifests=manifests)).encode(),
                          'application/vnd.oci.image.index.v1+json')
        self.index_json = json.dumps(dict(schemaVersion=2, manifests=[index])).encode()
        self.pins = dict(imageDigest=index['digest'], platformDigest=manifest['digest'],
                         configDigest=config['digest'], path='opt/qsb-pqb/grind',
                         sha256=hashlib.sha256(GRIND).hexdigest())

    def blob(self, raw, media):
        digest = hashlib.sha256(raw).hexdigest()
        self.blobs['blobs/sha256/' + digest] = raw
        return dict(mediaType=media, digest='sha256:' + digest, size=len(raw))

    def files(self):
        return dict(self.blobs, **{'oci-layout': b'{"imageLayoutVersion": "1.0.0"}', 'index.json': self.index_json})

    def directory(self, root):
        for name, raw in self.files().items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(raw)
        return root

    def archive(self, path):
        with tarfile.open(path, 'w') as tar:
            for name, raw in sorted(self.files().items()):
                info = tarfile.TarInfo(name)
                info.size = len(raw)
                tar.addfile(info, io.BytesIO(raw))
        return path


class ExtractTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)

    def tearDown(self):
        self.temp.cleanup()

    def refused(self, message, image, pins=None, kind='directory'):
        layout = (image.directory(self.root / 'layout') if kind == 'directory'
                  else image.archive(self.root / 'image.tar'))
        with self.assertRaisesRegex(ex.ExtractError, message):
            ex.extract(layout, pins or image.pins)

    def test_pins_come_from_the_committed_evidence(self):
        evidence = json.loads((ROOT / ex.EVIDENCE).read_text())
        self.assertEqual((ex.V020['imageDigest'], ex.V020['platformDigest'], ex.V020['configDigest']),
                         (evidence['identity']['imageDigest'], evidence['identity']['platformDigest'],
                          evidence['identity']['configDigest']))
        self.assertEqual(ex.V020['sha256'], evidence['grinderSha256'])
        self.assertEqual(ex.SIGNED_ARCHIVE_SHA256, evidence['archiveSha256'])
        readback = json.loads((ROOT / 'docs/pqb/evidence/adoption-2026-11-18/virginia/publication-readback.json')
                              .read_text())
        self.assertEqual(readback['image'], 'ghcr.io/starknet-innovation/qsb-solver@' + ex.V020['imageDigest'])
        self.assertEqual(staging.V020_GRIND_SHA256, ex.V020['sha256'])
        self.assertIn('COPY --from=build /opt/qsb-pqb/grind', (ROOT / 'worker/pqb/Dockerfile').read_text())

    def test_extracts_from_a_directory_and_an_archive(self):
        image = Image()
        for kind in ('directory', 'archive'):
            with self.subTest(kind):
                layout = (image.directory(self.root / 'layout') if kind == 'directory'
                          else image.archive(self.root / 'image.tar'))
                data, receipt = ex.extract(layout, image.pins)
                self.assertEqual(data, GRIND)
                self.assertEqual((receipt['imageDigest'], receipt['platformDigest'], receipt['configDigest']),
                                 (image.pins['imageDigest'], image.pins['platformDigest'], image.pins['configDigest']))
                self.assertEqual(receipt['path'], '/opt/qsb-pqb/grind')
                self.assertEqual((receipt['sha256'], receipt['size']), (hashlib.sha256(GRIND).hexdigest(), len(GRIND)))
                self.assertEqual(receipt['source']['kind'], kind)
                if kind == 'archive':
                    self.assertFalse(receipt['source']['signedReleaseArchive'])
        plain = Image(plain=True)
        self.assertEqual(ex.extract(plain.directory(self.root / 'plain'), plain.pins)[0], GRIND)

    def test_the_layer_that_contains_the_file_is_recorded(self):
        image = Image()
        _, receipt = ex.extract(image.directory(self.root / 'layout'), image.pins)
        first_layer = [d for d in json.loads(image.blobs['blobs/sha256/' + image.pins['platformDigest'][7:]])['layers']][0]
        self.assertEqual(receipt['layerDigest'], first_layer['digest'])

    def test_cli_writes_executable_binary_and_receipt_once(self):
        image = Image()
        layout = image.directory(self.root / 'layout')
        data, receipt = ex.extract(layout, image.pins)
        binary, out = self.root / 'grind', self.root / 'receipt.json'
        ex.write_outputs(data, receipt, binary, out)
        self.assertEqual(binary.read_bytes(), GRIND)
        self.assertEqual(stat.S_IMODE(os.stat(binary).st_mode), 0o755)
        self.assertEqual(json.loads(out.read_text())['sha256'], hashlib.sha256(GRIND).hexdigest())
        with self.assertRaisesRegex(ex.ExtractError, 'never overwritten'):
            ex.write_outputs(data, receipt, binary, self.root / 'other.json')
        # The real CLI uses the v0.2.0 pins, which this synthetic image does not have: nothing written.
        with redirect_stderr(io.StringIO()) as err:
            self.assertEqual(ex.main([str(layout), str(self.root / 'g2'), str(self.root / 'r2')]), 1)
        self.assertIn('not the pinned v0.2.0 digest', err.getvalue())
        self.assertFalse((self.root / 'g2').exists() or (self.root / 'r2').exists())

    def test_wrong_image_platform_or_config_digest_is_refused(self):
        image = Image()
        self.refused('pinned v0.2.0 digest', image, dict(image.pins, imageDigest='sha256:' + 'ab' * 32))
        self.refused('platform manifest', image, dict(image.pins, platformDigest='sha256:' + 'ab' * 32))
        self.refused('config', image, dict(image.pins, configDigest='sha256:' + 'ab' * 32), kind='archive')

    def test_wrong_grind_hash_is_refused(self):
        image = Image()
        self.refused('pinned v0.2.0 grind', image, dict(image.pins, sha256='0' * 64))
        self.refused('pinned v0.2.0 grind', image, dict(image.pins, sha256='0' * 64), kind='archive')

    def test_corrupted_blob_is_refused(self):
        image = Image()
        layer = json.loads(image.blobs['blobs/sha256/' + image.pins['platformDigest'][7:]])['layers'][1]
        name = 'blobs/sha256/' + layer['digest'][7:]
        image.blobs[name] = gzip.compress(tar_bytes(LATER + [('extra', 'file', b'x')]), mtime=0)
        self.refused('does not match its descriptor', image)

    def test_whiteout_removes_the_file(self):
        removed = [('opt/qsb-pqb/.wh.grind', 'file', b'')]
        self.refused('not in the image', Image(layers=(BASE, removed)))
        opaque = [('opt/qsb-pqb', 'dir', None), ('opt/qsb-pqb/.wh..wh..opq', 'file', b'')]
        self.refused('not in the image', Image(layers=(BASE, opaque)))
        # A later layer replacing it is what the image contains.
        replaced = [('opt/qsb-pqb/grind', 'file', b'other bytes')]
        self.refused('pinned v0.2.0 grind', Image(layers=(BASE, replaced)))

    def test_path_traversal_and_symlinks_are_refused(self):
        cases = {
            'unsafe layer member': [('../opt/qsb-pqb/grind', 'file', b'x')],
            'unsafe layer member ': [('opt/../opt/qsb-pqb/grind', 'file', b'x')],
            'symlink, not a regular': [('opt/qsb-pqb/grind', 'symlink', '/tmp/evil')],
            'hard link, not a regular': [('opt/qsb-pqb/grind', 'hardlink', 'opt/qsb-pqb/build-receipt.json')],
            'non-directory \\(symlink\\)': [('opt/qsb-pqb', 'symlink', '/elsewhere')],
            'non-directory \\(symlink\\) ': [('opt', 'symlink', '/elsewhere')],
        }
        for message, layer in cases.items():
            with self.subTest(message.strip()):
                self.refused(message.strip(), Image(layers=(BASE, layer)))
        # An absolute member name in an archive's own table is refused before any blob is read.
        image = Image()
        path = self.root / 'evil.tar'
        image.archive(path)
        with tarfile.open(path, 'a') as tar:
            info = tarfile.TarInfo('/etc/evil')
            info.size = 1
            tar.addfile(info, io.BytesIO(b'x'))
        with self.assertRaisesRegex(ex.ExtractError, 'unsafe or duplicate'):
            ex.extract(path, image.pins)

    def test_symlinked_blob_in_a_directory_layout_is_refused(self):
        image = Image()
        layout = image.directory(self.root / 'layout')
        layer = json.loads(image.blobs['blobs/sha256/' + image.pins['platformDigest'][7:]])['layers'][0]
        blob = layout / 'blobs/sha256' / layer['digest'][7:]
        real = self.root / 'outside'
        blob.rename(real)
        blob.symlink_to(real)
        with self.assertRaisesRegex(ex.ExtractError, 'symlink in the OCI layout'):
            ex.extract(layout, image.pins)

    def test_more_than_one_root_or_amd64_manifest_is_refused(self):
        image = Image()
        index = json.loads(image.index_json)
        index['manifests'].append(index['manifests'][0])
        image.index_json = json.dumps(index).encode()
        self.refused('exactly one root', image)


class BaselinePlanTest(unittest.TestCase):
    RUN = 'ops/runpod-pqb-qualify/runs/test'

    def setUp(self):
        self.repo = {self.RUN + '/binding.json': b'{"files": {}}', self.RUN + '/oci-identity.json': b'{}',
                     self.RUN + '/baseline/grind': GRIND}

        def read(path):
            if path in self.repo:
                return self.repo[path]
            return (ROOT / path).read_bytes()
        self.read = read
        self.repo[self.RUN + '/gate-SHA256SUMS'] = staging.gate_sums(
            read, self.RUN + '/binding.json', self.RUN + '/oci-identity.json').encode()

    def plan(self, **changes):
        args = dict(commit='ab' * 20, binding=self.RUN + '/binding.json', oci_identity=self.RUN + '/oci-identity.json',
                    gate_sums_path=self.RUN + '/gate-SHA256SUMS', read=self.read)
        args.update(changes)
        return json.loads(staging.build_plan(**args))

    def test_baseline_is_listed_only_when_its_hash_is_pinned(self):
        self.assertNotIn(staging.BASELINE, [f['path'] for f in self.plan()['files']])
        plan = self.plan(baseline=self.RUN + '/baseline/grind', baseline_sha256=hashlib.sha256(GRIND).hexdigest())
        entry = [f for f in plan['files'] if f['path'] == staging.BASELINE]
        self.assertEqual(entry, [dict(path='inputs/baseline/grind', repoPath=self.RUN + '/baseline/grind',
                                      sha256=hashlib.sha256(GRIND).hexdigest())])
        # Default: the pinned v0.2.0 hash, which the stand-in does not have.
        with self.assertRaisesRegex(ValueError, 'not the pinned'):
            self.plan(baseline=self.RUN + '/baseline/grind')
        with self.assertRaisesRegex(ValueError, 'unsafe'):
            self.plan(baseline='../grind', baseline_sha256=hashlib.sha256(GRIND).hexdigest())


if __name__ == '__main__':
    unittest.main()
