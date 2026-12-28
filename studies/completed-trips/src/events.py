"""Check first-read histories against published records and independent compact replay."""
import csv,gzip,sys,lzma,struct
from collections import Counter,defaultdict
from pathlib import Path
from allocate import load
from leaders import E
from pairs import rows
if not __debug__:raise RuntimeError('assertions required')
base=Path(sys.argv[1])/'studies/return-costs/evidence'
def public():
 it=iter(lzma.decompress((base/'prefix.xz').read_bytes()))
 t=0
 for v in it:
    inc=0;shift=0
    while v>=128:
        inc+=(v-128)<<shift;shift+=7;v=next(it)
    t+=inc+(v<<shift)
    x=next(it)-48;b=next(it);y=b%128-48
    yield t,x,y,(x+y)%2+2*(b//128)
 if '--extended' in sys.argv:
    for t,x,y,d,c,r,w in rows(E/'exterior.csv.gz'):
        assert r>=22
        if r<28:continue
        yield t,x,y,d

def main():
 with gzip.open(E/'firstfour.csv.gz','rt') as f:events,tr=load(f)
 observed={e[0]:e for a in events.values() for e in a}
 snapshots=defaultdict(dict)
 for t,x,y,n in rows(base/'sites.csv.gz'):snapshots[t][x,y]=n
 end=10**12
 if '--extended' in sys.argv:
    end=1500000000000
    for x,y,n in rows(E/'sites.csv.gz'):snapshots[end][x,y]=n
    b=(E/'test.end').read_bytes()[16:]
    assert len(b)==9216 and all(snapshots[end].get((i%96-48,i//96-48),0)%5==v for i,v in enumerate(b))
 for t,h in snapshots.items():
    assert sum(h.values())==t
    assert {z:min(n,4) for z,n in h.items()}=={z:sum(e[0]<=t for e in a) for z,a in events.items() if a[0][0]<=t}
 totals=Counter();g=Counter();Y=Counter();indices=Counter()
 for (x,y),n in snapshots[end].items():totals[max(-x,x+1,-y,y+1)]+=2*(n//5)+min(max(0,n%5-2),2)
 for t,x,y,d,c,r,*v in sorted(observed.values()):
    assert d in range(4) and d%2==(x+y)%2==(t-1)%2
    for k,n in enumerate(v,1):
        assert indices[k]<=n<=totals[k]
        indices[k]=n
 switches={t:(k,n,x,y,d,c) for k,n,t,x,y,d,c in rows(E/'pairs.csv.gz')}
 retired={};seen=set();matched=nm=count=0;last=0;floor=1
 for t,x,y,d in public():
    r=max(-x,x+1,-y,y+1);c=g[x,y]%5
    assert t>last and t<=end and r>=floor
    count+=1;last=t
    g[x,y]+=1
    if c in (2,3):Y[r]+=1
    if g[x,y]<=4:
        e=observed[t];assert e[:6]==[t,x,y,d,c,r]
        assert all(Y[k]==e[k+5] for k in range(floor,r+1)),(t,r,floor,[(k,Y[k],e[k+5]) for k in range(floor,r+1) if Y[k]!=e[k+5]])
        matched+=1;seen.add(t)
    if t in switches:
        assert c in (2,3) and switches[t]==(r,Y[r],x,y,d,c)
        nm+=1
    while floor<28 and Y[floor]>=20000:retired[floor]=t;floor+=1
 assert floor==28 and all(retired.get(e[5],end)<t for t,e in observed.items() if t not in seen)
 assert all(Y[k]==totals[k] for k in range(28,48))
 assert nm==sum(n<=Y[k] for k,n,*_ in switches.values())
 assert all(g[x,y]==n for (x,y),n in snapshots[end].items() if max(-x,x+1,-y,y+1)>=28)
 print('LLRRL',end,'matched',len(snapshots),'site tables,',len(events),'sites,',matched,'of',len(observed),'first-four reads retained;',count,'compact events,',nm,'retained assigned switches')
if __name__=='__main__':main()
