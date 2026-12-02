"""Offline checks of a built PQB candidate image: no GPU, no network.

    python3 worker/pqb/test_image.py IMAGE

They show the image is bound to its files and refuses bad requests, that the architecture guard
refuses without a GPU or on a mismatched one before starting the grinder, and that the compiled
grinder fails without a GPU instead of crediting a range. They do not show it computes anything correctly.
"""
import json
import subprocess
import sys

CHECK = r'''
import base64, hashlib, json, pathlib, shutil, subprocess, os
import pqb_handler as h
assert pathlib.Path('/opt/qsb').resolve() == pathlib.Path('/opt/qsb-pqb')
assert pathlib.Path('/opt/qsb/aws_entrypoint.py').is_file()
# Inspect the real installed SDK client without sending an AWS request. The
# CA selection must override both bundled roots and an ambient stale bundle.
import aws_entrypoint, ssl
from unittest.mock import patch
clients=[]
with patch.object(aws_entrypoint,'run',lambda client,*args:clients.append(client)), \
     patch.dict(os.environ,{'AWS_EC2_METADATA_DISABLED':'true','AWS_DEFAULT_REGION':'eu-west-1',
                           'AWS_CA_BUNDLE':'/nonexistent/stale-bundle.pem'}):
    aws_entrypoint.main()
assert len(clients)==1
ca=clients[0]._endpoint.http_session._verify
assert ca=='/etc/ssl/certs/ca-certificates.crt',ca
assert ssl.create_default_context(cafile=ca).get_ca_certs()
# Public compromised chains, including the AAA cross-sign and key rollover:
# every one must fail trust verification against the actual selected store.
tls=pathlib.Path('/tls-probe')
inventory=json.loads((tls/'provenance.json').read_text())
assert len(inventory['chains'])==16
for row in inventory['chains']:
    pem=tls/row['path']
    assert hashlib.sha256(pem.read_bytes()).hexdigest()==row['sha256']
    checked=subprocess.run(['openssl','verify','-attime',str(inventory['verificationTime']),
        '-purpose','sslserver','-CAfile',ca,
        '-untrusted',str(pem),str(pem)],capture_output=True,text=True)
    assert checked.returncode!=0 and 'unable to get local issuer certificate' in checked.stderr,checked.stdout+checked.stderr
root=tls/'amazon-root-ca-1.pem'
assert hashlib.sha256(root.read_bytes()).hexdigest()==inventory['positiveControl']['sha256']
subprocess.run(['openssl','verify','-attime',str(inventory['verificationTime']),
    '-CAfile',ca,str(root)],check=True,capture_output=True,text=True)
assert shutil.which('setpriv') == '/usr/bin/setpriv'
probe = subprocess.run(['/usr/bin/setpriv', '--no-new-privs', '--bounding-set=-all',
    '--inh-caps=-all', '--ambient-caps=-all', 'python3', '/opt/qsb/aws_entrypoint.py'],
    capture_output=True, text=True, env={**os.environ, 'AWS_EC2_METADATA_DISABLED':'true',
        'AWS_DEFAULT_REGION':'eu-west-1', 'AWS_BATCH_JOB_ID':'invalid'})
assert probe.returncode != 0 and 'Invalid Batch job id' in probe.stderr, probe.stderr
b = h.release_binding()
assert b['status'] == 'HOLD' and len(b['solverCommit']) == 40
receipt = json.loads(pathlib.Path('build-receipt.json').read_text())
assert receipt['binarySha256'] == b['files']['grind'] == hashlib.sha256(pathlib.Path('grind').read_bytes()).hexdigest()
for name in ('licenses/pqb-LICENSE', 'licenses/pqb-THIRD_PARTY_NOTICES.md', 'licenses/LICENSES.md',
             'source/research/pqb-ranked/grind.cu', 'source/vendor/pqb/provenance.json'):
    assert pathlib.Path(name).is_file(), name
assert not pathlib.Path('/opt/qsb/cpu').exists()
raw = pathlib.Path('/fixture/pin.txt').read_bytes().replace(b'gate_bits 12\n', b'gate_bits 24\n')
req = {'protocol': 'pqb-v1', 'stage': 'pinning', 'attempt': 0, 'searchVersion': 'pqb-ranked-v2',
       'problemBase64': base64.b64encode(raw).decode(), 'problemSha256': hashlib.sha256(raw).hexdigest(),
       'manifestHash': 'cd' * 32, 'kernelCommit': b['solverCommit']}
for bad in (dict(req, kernelCommit='0' * 40), dict(req, seed='00'), dict(req, searchVersion='ranked-v2')):
    try:
        h.handler({'input': bad})
        raise SystemExit('accepted a bad request')
    except ValueError:
        pass
# Architecture guard: the binding names the receipt's architecture, and with no GPU visible here the
# installed nvidia-smi query must refuse the request before the grinder is started.
assert b['cudaArchitecture'] in ('86', '89') and receipt['cudaArchitecture'] == b['cudaArchitecture'], b
native = b['cudaArchitecture'][0] + '.' + b['cudaArchitecture'][1] + '\n'
other = {'86': '8.9\n', '89': '8.6\n'}[b['cudaArchitecture']]
started, real_popen = [], h.subprocess.Popen
def recorded(command, *args, **kwargs):     # subprocess.run (the nvidia-smi query) also uses Popen
    started.append(command[0])
    return real_popen(command, *args, **kwargs)
with patch.object(h.subprocess, 'Popen', recorded):
    for query in (None, lambda: other, lambda: native + other, lambda: ''):
        try:
            h.handler({'input': req}, gpu_query=query)
            raise SystemExit('architecture guard accepted')
        except h.ArchitectureRefused:
            pass
assert started == ['nvidia-smi'] and not any(c.endswith('grind') for c in started), started
# Past the guard (simulated matching GPU), the real binary must still fail without a GPU, uncredited.
out = h.handler({'input': req}, gpu_query=lambda: native)
assert out['status'] == 'failed' and out['checkpoint'] != 'range-complete' and out['candidates'] == [], out
# Exercise the installed parser fix with simulated grinder output, keeping the real
# installed binding, request validation and full assigned unit. This is not native work.
from unittest.mock import patch
from types import SimpleNamespace
unit=h.work_range('pinning',0)
line='@range '+json.dumps(dict(kind='pin',seq=unit['sequence'],seq_count=unit['sequenceCount'],
    lt_start=unit['locktime'],lt_count=unit['locktimeCount'],zblocks=unit['count'],expected=unit['count'],
    hits=0,der_filter=1,gate_hits=3,exact_zblocks=0,complete=True))+'\n'
for duplicate in (True,False):
    def simulated(command,*,cwd,stdout,**kwargs):
        pathlib.Path(cwd,'hits.txt').write_text('')
        stdout.write((line if duplicate else '')+('@batch {}\n'*220000)+line)
        return SimpleNamespace(wait=lambda timeout:0,returncode=0)
    with patch.object(h.subprocess,'Popen',simulated):
        parsed=h.handler({'input':req},gpu_query=lambda:native)
    assert parsed['status']==('failed' if duplicate else 'completed'),parsed
print(json.dumps({'solverCommit': b['solverCommit'], 'binarySha256': receipt['binarySha256'],
                  'cudaArchitecture': b['cudaArchitecture'],
                  'architectureGuard': 'refused without a GPU and on a mismatch; grinder not started',
                  'installedWholeLogParserRegression':'passed; simulated grinder, >2 MiB log'}))
'''


def main():
    image = sys.argv[1]
    fixtures = __file__.rsplit('/worker/pqb/', 1)[0] + '/research/pqb-ranked/tests/fixtures'
    tls = __file__.rsplit('/worker/pqb/', 1)[0] + '/tests/fixtures/aws-tls'
    done = subprocess.run(['docker', 'run', '--rm', '--network', 'none', '--read-only', '--tmpfs', '/tmp',
                           '-v', fixtures + ':/fixture:ro', '-v',tls+':/tls-probe:ro',
                           '--entrypoint', 'python3', image, '-c', CHECK],
                          capture_output=True, text=True)
    sys.stdout.write(done.stdout)
    sys.stderr.write(done.stderr)
    if done.returncode:
        sys.exit(done.returncode)
    json.loads(done.stdout.strip().splitlines()[-1])


if __name__ == '__main__':
    main()
