"""Recompute the no-reassignment greedy rule from the first-four ledger.
All ring labels are one-based here. A job at k crosses the Lean cut d=k-1."""
import sys,csv,gzip
from collections import defaultdict, Counter
from pathlib import Path
from pairs import rows
from leaders import E,owner
if not __debug__:raise RuntimeError("enable assertions")
before=Path(sys.argv[1])/'studies/completed-trips/evidence/test'
old={a[:1]+a[2:4]:a[:12] for a in rows(before/'leaders.csv.gz')}
new={a[:1]+a[2:4]:a[:12] for a in rows(E/'leaders.csv.gz')}
assert old.items()<=new.items() and len(new)==sum(1 for _ in rows(E/'leaders.csv.gz'))
seen=set();visits=defaultdict(list);used=defaultdict(set)
m=0;extra=[];last=0
with gzip.open(E/'firstfour.csv.gz','rt') as src:
 for line in src:
    t,x,y,d,c,r,*Y=map(int,line.split(','))
    z=(x,y);u=owner(x,y)
    assert len(Y)==max(map(abs,u))==r and t>last and c==len(visits[z])<4
    last=t
    visits[z].append((t,Y))
    if c!=2 or u in seen:continue
    seen.add(u)
    for k in range(1,r):
        a,b,v=[(q[k-1]+1)//2 for _,q in visits[z]]
        assert all(q[k-1]%2 for _,q in visits[z])
        j=a+1
        while j in used[k]:j+=1
        assert j<v,(t,k,x,y)
        used[k].add(j)
        key=k,x,y
        assert new[key]==(k,j,x,y,*u,*[d for d,_ in visits[z]],a,b,v)
        m+=1
        assert (t<=1500000000000)==(key in old)
        if key not in old and k<22:extra.append((visits[z][0][0],k,j,x,y,a))
assert m==len(new)
counts={(x,y):n for x,y,n in rows(E/'sites.csv.gz')}
assert sum(counts.values())==3000000000000 and {z:min(n,4) for z,n in counts.items()}=={z:len(d) for z,d in visits.items()}
print('Read sites',len(counts),'first-four events',sum(map(len,visits.values())))
print('Preserved',len(old),'new',m-len(old),'total',m,'new deep requests',len(extra))
if '--requests' in sys.argv:
 with open('work/wanted','w') as f:
    for a in sorted(extra):print(*a,file=f)
else:
 assert set(rows(before/'pairs.csv.gz'))<=set(rows(E/'pairs.csv.gz'))
 print('Earlier physical switch dates unchanged')
