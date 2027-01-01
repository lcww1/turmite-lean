"""Compare saved records. This does not run either GPU."""
from pathlib import Path
import csv
assert __debug__
if not __debug__:raise RuntimeError('enable assertions')
p=Path('evidence')
def reports(f):
 return [x.split(' matched ')[0] for x in f.read_text().splitlines()]
def manifest(f):
 out={s.split()[1]:s.split()[0] for s in f.read_text().splitlines()}
 return out
a=reports(p/'lrrll/replay.txt')
assert len(a)==7688 and a==reports(p/'devices/vulkan.txt')
h=manifest(p/'devices/metal.sha256')
assert len(h)==15376 and h==manifest(p/'devices/chain.sha256')
d=p/'fortyeight'
assert (d/'metal.txt').read_text()==(d/'radeon.txt').read_text().replace('Vulkan','Metal')
for f in ('rare','edge'):
 assert len((p/f'lrrll/{f}.csv').read_text().splitlines())==1
print('Both GPU transcripts agree for both rules. LRRLL stage hashes agree.')
