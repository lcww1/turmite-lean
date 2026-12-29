"""Score the unchanged V inequality on the later 1.5 trillion moves.
Keep actual open and completed unopened counts separate."""
import sys,struct,gzip
from functools import lru_cache
from pathlib import Path
from collections import Counter
from pairs import rows
from leaders import E,write
if not __debug__:raise RuntimeError('assertions required')
def norm(z):return max(abs(z[0]),abs(z[1]))
@lru_cache(None)
def ends(z):
 x,y=z
 a,b=(((x,y),(x+1,y+1)) if (x+y)%2==0 else ((x+1,y),(x,y+1)))
 if norm(a)<norm(b):a,b=b,a
 return a,b
@lru_cache(None)
def ports(f):
 x,y=f
 k=(3 if x<=0 else 1) if abs(x)>=abs(y) else (0 if y<=0 else 2)
 v=[(x,y),(x-1,y),(x-1,y-1),(x,y-1)]
 return v[k:]+v[:k]
def turns(n):return 2*(n//5)+max(0,min(n%5-2,2))
def check():
 base=Path(sys.argv[1])/'studies/completed-trips/evidence/test'
 T=1500000000000
 g=Counter({(x,y):n for x,y,n in rows(base/'sites.csv.gz')})
 final={(x,y):n for x,y,n in rows(E/'sites.csv.gz')}
 full={ends(z)[0] for z in final}
 Y=Counter();seen={ends(z)[0] for z in g}
 for z,n in g.items():Y[norm(ends(z)[0])]+=turns(n)
 top=max(map(norm,full))
 upper={k:sum(norm(f)>k for f in full) for k in range(1,top+1)}
 floor=next(k for k in range(1,top+1) if 2*Y[k]<17*upper[k])
 assert floor>=22
 # Use a global count certificate for saturated inner cuts and replay
 # every change in a remaining numerator or denominator exactly.
 def shape(f):
    a,b,c,d=(g[z] for z in ports(f))
    active=(a%5==4 or b%5==4) and (c%5 not in (1,2) or d%5 not in (1,2))
    return (int(active),int(active and c<3 and d<3))
 scores={f:shape(f) for f in seen if norm(f)>floor}
 V=Counter();H=Counter();O=Counter();peak={};change=Counter()
 def observe(k,t):
    assert 17*V[k]<=2*Y[k],(t,k,V[k],Y[k])
    O[k]=max(O[k],V[k]-H[k])
    change[k]+=1
    if k not in peak or (Y[k]>0 and V[k]*max(1,peak[k][1])>peak[k][0]*Y[k]):peak[k]=(V[k],Y[k],t)
 for f,(s,c) in scores.items():
    for k in range(floor,norm(f)):
        V[k]+=s;H[k]+=c
 for k in range(floor,top+1):observe(k,T)
 unopened=set();count=0;last=T
 for t,x,y,d,c,r,w in rows(E/'exterior.csv.gz'):
    z=x,y;far,near=ends(z);pre=x+(d in (2,3)),y+(d in (1,2))
    assert t>last and 22<=r==norm(far) and w==norm(pre) and pre in (far,near) and g[z]%5==c
    count+=1;last=t;g[z]+=1;seen.add(far)
    if c in (2,3):Y[r]+=1
    if r<floor:continue
    post=(near if pre==far else far) if c in (2,3) else pre
    for f in (far,near):
        rad=norm(f)
        if rad<=floor or f not in seen:continue
        a,b=shape(f);s,l=scores.get(f,(0,0))
        if b and f!=post:unopened.add(f)
        if (a,b)==(s,l):continue
        scores[f]=a,b
        for k in range(floor,rad):
            V[k]+=a-s;H[k]+=b-l
            # Both affected faces must have been updated before measuring.
    for k in range(floor,r):observe(k,t)
    if c in (2,3):observe(r,t)
 assert seen==full and all(g[z]==n for z,n in final.items() if norm(ends(z)[0])>=22)
 out=[['k','endpointFaces','endY','peakV','atY','move','peakOpened','checks']]
 for k in range(1,top+1):
    total=sum(turns(n) for z,n in final.items() if norm(ends(z)[0])==k)
    if k>=floor:
        assert total==Y[k] and V[k]==sum(shape(f)[0] for f in full if norm(f)>k)
    out.append([k,upper[k],total,*peak.get(k,('','','')),O[k] if k>=floor else '',change[k]])
 write(E/'flags.csv',out)
 print('Later exterior moves',count,'inner cuts certified by size',floor-1,'checks',sum(change.values()))
 print('17V <= 2Y passed. Peak on explicitly replayed cuts',max(peak.items(),key=lambda a:a[1][0]/max(a[1][1],1)))
 print('New completed unopened examples seen beyond the size bound',len(unopened),sorted(unopened)[:6])
if __name__=='__main__':check()
