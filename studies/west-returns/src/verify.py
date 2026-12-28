"""Light audit. Run from a clean copy of this study with the pinned repo."""
import hashlib,subprocess,sys,csv,re
from pathlib import Path
if not __debug__:raise RuntimeError("Assertions required")
root=Path(__file__).resolve().parents[1]
pub=Path(sys.argv[1]).resolve()
if subprocess.check_output(['git','rev-parse','HEAD'],cwd=pub,text=True).strip()!='231b437491eb9401e117a2c39a59dbdb70f7afe7':raise RuntimeError("checkout mismatch")
E=root/'evidence'
def run(file,*args,match=None):
 text=subprocess.check_output([sys.executable,'-B',root/'src'/file,*args],cwd=root,text=True)
 if match:assert text==(root/match).read_text(),match
 print(text,end='')
if (root/'SHA256SUMS').exists():
 for entry in (root/'SHA256SUMS').read_text().splitlines():
    digest,p=entry.split(maxsplit=1)
    assert hashlib.sha256((root/p).read_bytes()).hexdigest()==digest,p
 print('Manifest passed')
run("check22.py",pub)
run("landings.py",pub/'studies/five-phases')
run("survival.py",pub)
run("small.py")
run("gates.py",pub)
run("adversary.py")
run("next23.py",pub,match="forecast23.txt")
west=E/'west'
t=0;total=0
for row in (west/'replay.txt').read_text().splitlines():
 m=re.match(r'p=2 moves=(\d+) blocks=(\d+) maxRadius=(\d+) maxHeavy=(\d+) end=(.*) matched ',row)
 assert m
 end,n=map(int,m.groups()[:2]);assert n==(end-t+262143)//262144;t=end;total+=n
assert t==750000000000 and total==(t+262143)//262144
print('Historical blocks',total)
proofs=(root/'src/axioms.txt').read_text().splitlines()
proofs+=(root/'src/prior-axioms.txt').read_text().splitlines()
assert len(proofs)==20
for line in proofs:
 assert line.endswith("does not depend on any axioms") or set(line.split('axioms: [')[1][:-1].split(', '))<={'propext','Classical.choice','Quot.sound'}
print('20 recorded axiom reports passed allowlist. Run rebuild.py for fresh kernel replay.')
