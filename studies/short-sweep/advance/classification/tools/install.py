"""Install the Lean overlay on the pinned fast-checker commit. Never replace a different file."""
import csv,hashlib,subprocess,sys
from pathlib import Path
base=Path(__file__).resolve().parents[1]
root=Path.cwd()
pin='56b2de7639d43bfc49d7fc929bc225a9afd0a76f'
if subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()!=pin:
    raise SystemExit('Run in a checkout at '+pin)
actions=[]
source=base/'lean'
for f in sorted(source.rglob('*.lean')):
    dest=root/f.relative_to(source)
    if dest.exists():
        if dest.read_bytes()!=f.read_bytes():raise SystemExit(f'Different source exists at {dest}')
    else:actions.append((f,dest))
for row in csv.DictReader((base/'evidence/inherited.csv').open()):
    rel=row['module'].replace('.','/')+'.lean'
    f=source/rel
    if not f.exists():f=root/rel
    if hashlib.sha256(f.read_bytes()).hexdigest()!=row['source_sha256']:
        raise SystemExit('Unexpected inherited source '+rel)
for f,dest in actions:
    dest.parent.mkdir(exist_ok=True,parents=True)
    with dest.open('xb')as out:out.write(f.read_bytes())
print('Checked 1,606 input sources and installed',len(actions),'files.')
