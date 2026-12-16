"""Second pass over the overlay and major import conclusions. Run in lake env."""
import subprocess
from pathlib import Path
base=Path(__file__).resolve().parents[1]
mods={'.'.join(f.relative_to(base/'lean').with_suffix('').parts)
      for f in (base/'lean').rglob('*.lean')}
for name in ['FiniteProgress','ReuseProgress']:
    mods.add('TurmiteLean.Highways.SingleRight.'+name)
for m in sorted(mods):
    subprocess.run(['leanchecker','--verbose',m],check=True)
print('Replayed',len(mods),'modules.')
