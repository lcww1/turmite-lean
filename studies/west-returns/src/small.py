"""Check the earliest local ring deficit and first zero at active cuts."""
from collections import defaultdict
if not __debug__:raise RuntimeError("assertions required")
g=defaultdict(int);x=y=d=R=0;best=[0]*2;first=None;zero=None
for t in range(1,535):
 c=g[x,y];r=max(-x,x+1,-y,y+1)
 def totals():
    b=[0]*10
    for (a,v),o in g.items():b[max(-a,a+1,-v,v+1)]+=(0,-2,-4,-1,2)[o]
    return b
 if c in (2,3):
    a=totals()
    for j in range(r):
        assert sum(a[j+1:])<=(-16 if c==2 else -19)
        if not best[c-2] and sum(a[j+1:])==(-16 if c==2 else -19):best[c-2]=(t,j,x,y,d)
 if t==534:print('Move 534 before',R,x,y,d,c,'ring',r,'exterior beyond 4',sum(totals()[5:]))
 g[x,y]=(c+1)%5;d=(d+(1 if c in (2,3) else -1))%4
 x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d];R=max(R,abs(x),abs(y))
 b=totals()
 if any(v>0 for v in b) and not first:first=t;print('First positive ring',t,b[:R+2],sum(b))
 for j in range(R):
    assert sum(b[j+1:])<=0
    if not zero and not sum(b[j+1:]):zero=(t,j,R)
 if t==28:print('Move 28',b[:R+2],sum(b))
assert zero==(534,4,5) and [a[0] for a in best]==[9,13]
print('First tightest examples',best,'first zero',zero)
