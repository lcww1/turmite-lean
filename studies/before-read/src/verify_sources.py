from pathlib import Path
import csv
D=Path('proof/src'); P=D.parent
def rows(name):
 with (D/name).open() as f:return list(csv.DictReader(f))
units=rows('pieces.csv')
last=12405772
for n,x in enumerate(units,1):
 assert x['module']==f'Move{n:04d}' and int(x['first'])==last<int(x['last'])
 last=int(x['last'])
assert last==38724000 and len(units)==2943
order=(D/'full-order').read_text().split()
assert len(set(order))==len(order)==3049
assert set(p.stem for p in D.glob('*.lean'))==set(order)
for m in order:
 data=(D/(m+'.lean')).read_text()
 assert all(not l.startswith('import ') or l.split()[1] in order[:order.index(m)]+['Future','TwoWays','Passage'] for l in data.splitlines())
 assert all(k not in data for k in ['admit','sorry','native_decide','axiom '])
print(len(order),'modules.',len(units),'contiguous transition files, ending at',last)
for f in sorted((P/'reports').glob('*.txt')):
 x=f.read_text();assert 'sorryAx' not in x and 'error:' not in x
 print(f.stem,x.count('depends on axioms'))
