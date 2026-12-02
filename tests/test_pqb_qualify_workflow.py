"""Static checks of pqb-qualify.yml: the sm_XX machine-code check, and the validation-only sm89
push (dispatch + cuda_arch 89 + explicit input, exact archive digest, no write token on the build)."""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / '.github/workflows/pqb-qualify.yml'
TEXT = WORKFLOW.read_text()
PUSH_IF = ("${{ github.event_name == 'workflow_dispatch' && inputs.cuda_arch == '89' "
           "&& inputs.push_validation_image == true }}")


def jobs():
    body = TEXT.split('\njobs:\n', 1)[1]
    parts = re.split(r'^  ([A-Za-z0-9_-]+):\n', body, flags=re.M)
    return dict(zip(parts[1::2], parts[2::2]))


def steps(job):
    return re.split(r'^      - ', job, flags=re.M)[1:]


def permissions(job):
    block = re.search(r'^    permissions:\n((?:      .*\n)+)', job, re.M).group(1)
    return dict(line.strip().split(': ', 1) for line in block.splitlines())


class PqbQualifyWorkflowTests(unittest.TestCase):
    def test_jobs(self):
        self.assertEqual(list(jobs()), ['image', 'push-validation-image'])

    def test_push_input_is_explicit_boolean_default_false(self):
        block = re.search(r'^      push_validation_image:\n((?:        .*\n)+)', TEXT, re.M).group(1)
        self.assertIn('type: boolean', block)
        self.assertIn('default: false', block)

    def test_cuobjdump_step_checks_only_requested_sm(self):
        job = jobs()['image']
        names = [s for s in steps(job) if 'cuobjdump' in s]
        self.assertEqual(len(names), 1)
        step = names[0]
        self.assertIn('--list-elf', step)
        self.assertIn('--network none', step)
        self.assertIn('/usr/local/cuda/bin/cuobjdump', step)
        self.assertIn('pqb-qualified/cuobjdump-list-elf.txt', step)
        self.assertIn('"sm_${CUDA_ARCH} "', step)
        self.assertIn('binarySha256', step)
        # cuobjdump runs from the Dockerfile's own pinned builder image, found by digest.
        self.assertIn('-devel-[^ ]*@sha256:[a-f0-9]\\{64\\}\\) AS build$', step)
        dockerfile = (ROOT / 'worker/pqb/Dockerfile').read_text()
        self.assertEqual(len(re.findall(r'^FROM nvidia/cuda:\S+-devel-\S+@sha256:[a-f0-9]{64} AS build$',
                                        dockerfile, re.M)), 1)
        # After the offline check (image in the daemon), before the checksums are bound.
        order = [job.index(m) for m in ('test_image.py', '--list-elf', 'SHA256SUMS', 'upload-artifact')]
        self.assertEqual(order, sorted(order))

    def test_build_job_has_no_write_token_and_does_not_push(self):
        job = jobs()['image']
        perms = permissions(job)
        self.assertNotIn('packages', perms)
        self.assertEqual(perms['contents'], 'read')
        for forbidden in ('docker push', 'docker://', 'login', 'push-to-registry: true'):
            self.assertNotIn(forbidden, job)
        self.assertIn('push_validation_image requires cuda_arch 89', job)
        self.assertNotIn('packages', TEXT.split('\njobs:\n', 1)[0])

    def test_push_only_under_dispatch_89_and_input(self):
        job = jobs()['push-validation-image']
        self.assertIn('    needs: image\n', job)
        self.assertEqual(re.findall(r'^    if: (.*)$', job, re.M), [PUSH_IF])
        self.assertEqual(permissions(job)['packages'], 'write')
        self.assertEqual(TEXT.count('packages: write'), 1)

    def test_push_tag_and_exact_digest(self):
        job = jobs()['push-validation-image']
        self.assertIn('      TAG: validation-pqb-sm89-${{ github.sha }}\n', job)
        self.assertIn('      IMAGE: ghcr.io/starknet-innovation/qsb-solver\n', job)
        self.assertEqual(re.findall(r'docker://[^ "]*', TEXT),
                         ['docker://$IMAGE:$TAG', 'docker://$IMAGE:$TAG',
                          'docker://$IMAGE@$DIGEST', 'docker://$IMAGE:$TAG'])
        self.assertIn('skopeo copy --all --preserve-digests "oci-archive:$ARTIFACT/image.oci.tar" '
                      '"docker://$IMAGE:$TAG"', job)
        self.assertIn('--name pqb-qualified-sm89', job)
        self.assertIn("identity['imageDigest']", job)
        self.assertIn('registry-index.json registry-tag-index.json', job)
        self.assertIn('differs from oci-identity.json', job)
        for forbidden in ('latest', 'gh release', 'descriptor.json', 'docker build', 'docker push'):
            self.assertNotIn(forbidden, job)
        attest = [s for s in steps(job) if 'attest-build-provenance' in s]
        self.assertEqual(len(attest), 1)
        self.assertIn('subject-digest: ${{ steps.identity.outputs.digest }}', attest[0])
        self.assertIn('push-to-registry: true', attest[0])
        self.assertIn('name: pqb-validation-push-sm89', job)
        self.assertIn('validation-push.json', job)

    def test_actions_pinned_by_full_sha(self):
        uses = re.findall(r'uses: (\S+)', TEXT)
        self.assertTrue(uses)
        for ref in uses:
            with self.subTest(ref=ref):
                self.assertRegex(ref, r'^[\w.-]+/[\w.-]+@[0-9a-f]{40}$')


if __name__ == '__main__':
    unittest.main()
