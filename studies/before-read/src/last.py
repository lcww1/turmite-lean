"""Independent aggregation of exact two-height payments after the Lean prefix.
Find a later trip with either exact peak and certify that it became eligible.
That closes the group for good. A bounded record alone does not establish
that an observed last increase is final."""
from pathlib import Path
import csv,sys,re,gzip,io
from bisect import bisect_left,bisect_right
from collections import defaultdict
from heapq import merge
if not __debug__:raise RuntimeError("enable assertions")
root=Path(__file__).resolve().parents[1]
D=Path(sys.argv[1])
source=Path(sys.argv[2])
H=[];T=[];R=defaultdict(list)
with gzip.open(D/'heights.csv.gz','rt') as f:
    next(f);t=h=0
    for row in f:
        a,b,r=map(int,row.split(','))
        assert min(a,b,r)>0
        t+=a;h+=b;T.append(t);H.append(h);R[r].append(h)
last=list(map(int,re.search(r'last\[\]=\{([^}]*)\}',(root/'src/walk.cpp').read_text()).group(1).split(',')))
def safe(k):
    if k+3>=len(last):return H[-1]
    return H[bisect_right(T,last[k+3])-1]
# Full event counts on the two shells. A tuple of (time,home,shell) per new owner.
faces=set();acts=defaultdict(list)
with gzip.open(D/'firstfour.csv.gz','rt') as f:
    for row in f:
        t,x,y,d,c,s,b,*_=map(int,row.split(','))
        if c!=2 or s<2:continue
        f0=[(i,j) for i in (x,x+1) for j in (y,y+1) if (i+j)%2==0 and max(abs(i),abs(j))==s]
        assert len(f0)==1 and b%2
        if f0[0] in faces:continue
        faces.add(f0[0])
        acts[s].append((t,(b+1)//2,s))
with (source/'adjacent.csv').open() as f:
    selected=[tuple(map(int,r.values())) for r in csv.DictReader(f) if int(r['move'])>2561920 and int(r['k'])>=13]
keys=defaultdict(list)
for p,k,t,C,r,x,y,F,G,m,n,a,b,margin,third,high,ex,ey in selected:
    assert ex==ey==1 and a>0 and b-a==margin
    keys[p,k,m+n].append((t,C,F,G,m,n,margin))
out=[['shift','k','credits','increases','last','trip','innerFaces','outerFaces','peakK','peakKplus1','spare','nextPeakTrip','eligibleBy']]
for (p,k,j),hits in keys.items():
    t,h,F,G,m,n,margin=hits[-1]
    i=k+p+1
    assert F==bisect_right(acts[i],(t,10**18,i))
    assert G==bisect_right(acts[i+1],(t,10**18,i+1))
    assert margin==j-(p+1)*(F+G)
    assert m==bisect_left(R[k],h) and n==bisect_left(R[k+1],h)
    seq=list(merge(R[k],R[k+1]));u=seq[j]
    assert u>=h and u<min(safe(k),safe(k+1))
    by=T[bisect_right(H,u)]
    assert by>t
    # A later recorded home number makes trip u eligible. No increase in
    # either of these shells can have intervened at the same paired supply.
    for s in (i,i+1):
        for v,g,_ in acts[s]:
            if t<v<=by:assert g>u
    out.append([p,k,j,len(hits),t,h,F,G,m,n,margin,u,by])
buf=io.StringIO();csv.writer(buf,lineterminator='\n').writerows(out)
dest=source/'last.csv'
if '--write' in sys.argv:dest.write_text(buf.getvalue())
else:assert dest.read_text()==buf.getvalue()
print('Candidates',len(selected),'closed groups',len(keys),'distinct trips',len(set(r[5] for r in out[1:])),'empty second shell',sum(r[7]==0 for r in out[1:]))
print('Min spare',min(r[10] for r in out[1:]),'last closed by',max(r[12] for r in out[1:]))
