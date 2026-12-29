"""Assemble or check the physical returns. See REPRODUCE.md for input provenance."""
import gzip,csv,sys
from pathlib import Path
from collections import Counter,defaultdict
from leaders import E,write
if not __debug__:raise RuntimeError('assertions required')
def rows(path):
 with gzip.open(path,'rt') as f:
    next(f)
    for line in f:yield tuple(map(int,line.split(',')))
def extract(src,path,requested):
 prior=Path(sys.argv[1])/'studies/completed-trips/evidence/test/pairs.csv.gz'
 ans={(k,n):v for k,n,*v in rows(prior) if k<22}
 for l in open(src):
    k,n,*v=map(int,l.split(','))
    assert (k,n) in requested and k<22 and (k,n) not in ans
    ans[k,n]=v
 y=Counter()
 def observe(t,x,b,d,c,r,f):
    if r>=22 and c in (2,3):
        y[r]+=1
        if (r,y[r]) in requested:
            assert (r,y[r]) not in ans and f==r-y[r]%2
            ans[r,y[r]]=[t,x,b,d,c]
 for row in rows(path):observe(*row)
 if '--extended' in sys.argv:
    for name in sys.argv[sys.argv.index('--extract')+3:]:
        for l in open(name):observe(*map(int,l.split(',')))
 assert ans.keys()==requested
 write(E/'pairs.csv.gz',[['k','switch','move','x','y','d','old']]+[[*z,*ans[z]] for z in sorted(ans)])
def main():
 group=list(rows(E/'leaders.csv.gz'))
 required={(k,j) for k,h,*_ in group for j in (2*h-1,2*h)}
 assert len(required)==2*len(group)
 if '--extract' in sys.argv:
    i=sys.argv.index('--extract')
    extract(sys.argv[i+1],sys.argv[i+2],required)
 pairs={};last=Counter();ticks=set()
 for k,n,t,x,y,d,c in rows(E/'pairs.csv.gz'):
    assert (k,n) in required and (k,n) not in pairs
    assert n>last[k] and t not in ticks and c in (2,3)
    last[k]=n;ticks.add(t)
    assert max(-x,x+1,-y,y+1)==k
    assert max(abs(x+(d in (2,3))),abs(y+(d in (1,2))))==k-n%2
    u=(d+1)%4
    a=x+(0,1,0,-1)[u];b=y+(1,0,-1,0)[u]
    assert max(abs(a+(u in (2,3))),abs(b+(u in (1,2))))==k-1+n%2
    pairs[k,n]=t
 assert required==pairs.keys()
 span=[]
 for k,h,x,y,fx,fy,t1,t2,t3,a,b,c,*_ in group:
    l=pairs[k,2*h-1];r=pairs[k,2*h]
    assert t1<l<r<t3 and a<h<c
    span.append((r-l+1,k,h,l,r))
 print('Verified trip pairs',len(group),'distinct switches',len(ticks),'longest assigned trip',max(span))
if __name__=='__main__':main()
