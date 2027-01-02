"""Build a fresh proof assembly without altering the upstream checkout."""
from pathlib import Path
import hashlib, sys, subprocess, shutil
here = Path(__file__).resolve().parent
repo, dest = (Path(a).resolve() for a in sys.argv[1:])
if dest.exists() or here in dest.parents or repo in dest.parents:
    raise SystemExit("Choose a fresh external path.")
span = repo/'studies/paired-exits/Paired/Span.lean'
if hashlib.sha256(span.read_bytes()).hexdigest() != 'a20dd9dd4a72be47d52af5ec4bc596aa9f3da85a83352363d8fdbb3258f0f3e6':
    raise SystemExit('Unexpected Paired.Span file')
subprocess.run([sys.executable,'-B',repo/'studies/mirror-half-plane/prepare.py',dest],check=True)
for study, name in [('paired-exits','Paired'),('coming-home','Home'),
                    ('never-start-over','Escape'),('lock-counts','Locks'),
                    ('mirror-bias','Bias'),('phase-transition','Phase')]:
    src = repo/'studies'/study
    shutil.copytree(src/name,dest/name)
    if name != 'Paired':
        shutil.copyfile(src/(name+'.lean'),dest/(name+'.lean'))
shutil.copytree(here/'Rate',dest/'Rate')
shutil.copyfile(here/'Rate.lean',dest/'Rate.lean')
shutil.copyfile(here/'checks/rate.toml',dest/'lakefile.toml')

