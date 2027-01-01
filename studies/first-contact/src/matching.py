"""Exact Hall deficits using only the first two reads of each activating site.
Assign each site once across all shells. Freeze choices at activation, or
allow the current trip to count too. The two graphs have different scopes."""
import csv,sys
from collections import defaultdict,Counter
from pathlib import Path
if not __debug__:raise RuntimeError('enable assertions')
D=Path(sys.argv[1])
with (D/'precursors.csv').open() as f:
 rows=[{k:int(v) for k,v in r.items()} for r in csv.DictReader(f)]
def options(r,mode):
 return {r[k] for k in ['trip1','trip2'] if mode=='all' or r[k]<r['trip']}
def solve(entries,mode,c):
 arcs={r['move']:options(r,mode) for r in entries}
 owner=defaultdict(set)
 def place(v,seen,seenV):
    if v in seenV:return False
    seenV.add(v)
    for u in sorted(arcs[v]):
        if u in seen:continue
        seen.add(u)
        if len(owner[u])<c:
            owner[u].add(v);return True
        for x in sorted(owner[u]):
            if place(x,seen,seenV):
                owner[u].remove(x);owner[u].add(v);return True
    return False
 lost=set();witness=[]
 for v in arcs:
    L=set();T=set()
    if not place(v,T,L):
        assert {u for x in L for u in arcs[x]}==T and len(L)>c*len(T)
        lost.add(v);witness.append((len(L),v,len(T),sorted(L),sorted(T)))
 match={x:y for y,S in owner.items() for x in S}
 assert len(match)==len(arcs)-len(lost)==sum(map(len,owner.values()))
 assert all(y in arcs[x] for x,y in match.items()) and all(len(S)<=c for S in owner.values())
 # Alternating closure from all unsatisfied vertices certifies optimality
 A=set(lost);B=set()
 while True:
    t={u for a in A for u in arcs[a]}
    if t==B:break
    B=t;A|={v for u in t for v in owner[u]}
 assert len(A)-c*len(B)==len(lost)
 return match,witness,(len(A),len(B))
print('active',len(rows),'face offsets',Counter((r['shell']-r['face1'],r['shell']-r['face2'],r['shell']-r['face3']) for r in rows))
print('trip coincidences',Counter((r['trip1']==r['trip2'],r['trip2']==r['trip']) for r in rows))
for mode in ('eligible','all'):
 for subset,group in [('entire',rows),('late',[r for r in rows if r['move']>38724000])]:
    for c in range(1,25):
        match,W,cert=solve(group,mode,c)
        print(subset,mode,'capacity',c,'deficiency',len(W),'certificate',cert,'example',str(min(W))[:132] if W else '-')
        if not W:
            with (D/f'assignment-{subset}-{mode}.csv').open('w') as f:
                print('move,assignedTrip,cap',file=f)
                for v in sorted(match):print(v,match[v],c,sep=',',file=f)
            break
for p in range(2):
 with (D/'charges.csv').open() as f:
    A=[tuple(map(int,r)) for r in list(csv.reader(f))[1:] if int(r[4])==p]
 for c in [1,2,3]:
    print('p',p,'c',c,'margin',min((c*r[6]-r[5],r[0],r[2]) for r in A),'late',min((c*r[6]-r[5],r[0],r[2]) for r in A if r[0]>38724000))
