"""Local audit for the LRRLL and LLRRL evidence. No long simulation."""
from pathlib import Path
import hashlib,subprocess,sys
if not __debug__:raise RuntimeError("Assertions required")
root=Path(__file__).resolve().parents[1];pub=Path(sys.argv[1]).resolve()
src=root/'src';e=root/'evidence'
def git(*args):
 return subprocess.check_output(['git',*args],cwd=pub,text=True).strip()
pin='8ee2b19378e7b21439b6668a0e0a8c8f6eeaa109'
if git('rev-parse','HEAD')!=pin:
 assert git('rev-parse','HEAD')=='a05d3d58912e9e3faad16dae0fbef57ad65d10e6' and not git('diff','--name-only',pin,'HEAD','--','studies',':(exclude)studies/verification/README.md')
assert not git('status','--porcelain','--','studies')
manifest=root/'SHA256SUMS'
if manifest.exists():
 found=set()
 for line in manifest.read_text().splitlines():
    digest,name=line.split(maxsplit=1)
    assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name
    found.add((root/name).resolve())
 assert found=={p.resolve() for p in root.rglob('*') if p.is_file() and p!=manifest and '__pycache__' not in p.parts}
 print('Manifest verified',len(found),'files')
else:
 assert '--draft' in sys.argv
 print('Pre-manifest draft')
def run(name,*args,expect=None):
 v=subprocess.check_output([sys.executable,'-B',str(src/name),*map(str,args)],cwd=root)
 if expect:assert v==expect.read_bytes()
 print(v.decode().strip())
run('accounts.py',pub)
run('finite.py')
run('gaps.py')
run('lift.py',pub)
run('padding.py')
assert (e/'minimum.txt').read_text().startswith('minimum 198 ')
assert 'minimum 198 greatest-at-min -3 first-positive-lower-bound 202' in (e/'lower.txt').read_text()
assert 'best 39 settled' in (e/'funding.txt').read_text()
assert (e/'stages').read_text().splitlines()[-1].endswith('3000000000000')
run('record.py',pub)
run('survival.py',pub)
run('check23.py',pub)
run('next24.py',pub,expect=root/'forecast24.txt')
run('golly_checks.py')
lines=(src/'axioms.txt').read_text().splitlines()
assert len(lines)==30 and len(set(lines))==30
for line in lines:
 assert line.endswith('does not depend on any axioms') or set(line.split('axioms: [')[1][:-1].split(', '))<={'propext','Classical.choice','Quot.sound'}
print('30 recorded Lean dependency reports within allowlist. Run rebuild.py to recheck the proofs.')
print('Light audit passed. Regenerate the long histories and searches separately.')
