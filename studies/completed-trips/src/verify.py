"""Local audit of the physical return and layer study. No long simulation."""
from pathlib import Path
import hashlib,subprocess,sys
if not __debug__:raise RuntimeError("Assertions required")
root=Path(__file__).resolve().parents[1];pub=Path(sys.argv[1]).resolve()
src=root/'src';e=root/'evidence'
def git(*args):return subprocess.check_output(['git',*args],cwd=pub,text=True).strip()
pin='396e1322c87e13c38cc2fb4b1e0bc19c77a313e3'
if git('rev-parse','HEAD')!=pin:
 assert git('rev-parse','HEAD')=='5058a88afffe65fd197f0cd167295e7648dea98c' and not git('diff','--name-only',pin,'HEAD','--','studies',':(exclude)studies/verification/README.md',':(exclude)studies/verification/studies.csv')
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
 out=subprocess.check_output([sys.executable,'-B',str(src/name),*map(str,args)],cwd=root)
 if expect:assert out==expect.read_bytes()
 print(out.decode().strip())
for l in (e/'holdout.txt').read_text().splitlines()[-5:]:
 digest,name=l.split(maxsplit=1)
 assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name
run('witness.py')
for opts in [[],['--extended']]:
 run('verify_schedules.py',*opts)
 run('pairs.py',*opts)
 run('events.py',pub,*opts)
run('flags.py',pub,'--extended')
run('gpu_check.py',pub)
run('density.py')
if '--partial' not in sys.argv:
 run('record.py',pub)
 run('survival.py',pub)
 run('check24.py',pub)
 run('next25.py',pub,expect=root/'forecast25.txt')
 run('golly_checks.py')
 run('view.py')
 assert 'Continuous moves verified 12884901888' in (e/'continuous.txt').read_text()
 assert (e/'stages').read_text().splitlines()[-1].endswith('6000000000000')
lines=(src/'axioms.txt').read_text().splitlines()
assert len(lines)==67 and len(set(lines))==67
for line in lines:
 assert line.endswith('does not depend on any axioms') or set(line.split('axioms: [')[1][:-1].split(', '))<={'propext','Classical.choice','Quot.sound'}
assert 'Kernel replay passed for 55 modules.' in (root/'kernel.txt').read_text()
print('67 new Lean dependencies checked against the allowlist. Run rebuild.py to replay the proofs.')
print('Light audit passed. Regenerate the long histories separately.')
