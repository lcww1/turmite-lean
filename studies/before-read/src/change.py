"""Check conservation of earlier representative and assignment records.
Summarise the new activation checks. Use fields through chosenHome, since
a later trip peak or a different maximum matching need not stay unchanged."""
from pathlib import Path
import csv,gzip,sys,collections
if not __debug__:raise RuntimeError("assertions required")
p=Path(__file__).resolve().parents[1]/'evidence'
prev=Path(sys.argv[1])/'evidence/twelve'
now=p/'twentyfour'
def plans(path):
 with gzip.open(path/'plan.csv.gz','rt') as f:
    return [tuple(row[:10]) for row in list(csv.reader(f))[1:]]
a,b=plans(prev),plans(now)
assert a==b[:len(a)] and len(set(r[9] for r in b))==len(b)
print("Earlier chosen trips retained",len(a),"new representatives",len(b)-len(a),"total",len(b))
for label,path in [('old',prev),('new',now)]:
 with (path/'bands.csv').open() as src:rows=list(csv.DictReader(src))
 for shift in ('0','1'):
    done=[int(r['k']) for r in rows if r['shift']==shift and int(r['stopByMove'])]
    assert done==list(range(1,len(done)+1))
    print(label,'permanently covered','AB'[int(shift)],max(done))
with (now/'flexible.csv').open() as f:records=[{k:int(v) for k,v in r.items()} for r in csv.DictReader(f)]
with (prev/'flexible.csv').open() as f:
    prior=[{k:int(v) for k,v in r.items()} for r in csv.DictReader(f)]
assert [r for r in records if r['move']<=12000000000000]==prior
with (p/'events.csv').open() as f:early=list(csv.DictReader(f))
assert {r['move'] for r in records if r['firstFit']==3}=={int(r['move']) for r in early}
for s in (0,1):
    group=[r for r in records if r['move']>12000000000000 and r['shift']==s]
    near=min(group,key=lambda r:(r['slack1'],r['move']))
    print('AB'[s],len(group),'new checks',dict(collections.Counter(r['firstFit'] for r in group)),'least single slack',near['slack1'],'at',near['move'],'k',near['k'],'demand',(s+1)*near['faces1'],'supply',near['lower1'])
    assert all(r['firstFit']==1 for r in group)
for n in ['adjacent.csv','last.csv']:
 assert (now/n).read_bytes()==(p/'historical'/n).read_bytes()
print('No new adjacent-height deficits since 12T')
