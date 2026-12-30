"""Reconstruct the actual landings from the monitored checkpoint blocks."""
from pathlib import Path
from collections import Counter,defaultdict
import csv,sys,struct
if not __debug__:raise RuntimeError("assertions required")
here=Path(__file__).resolve().parent.parent
e=here/'evidence/lrrll'
base=Path(sys.argv[1])/'studies/home-trips/evidence/lrrll'
def csvrows(p):
 with p.open() as f:return list(csv.DictReader(f))
def ints(p):return [tuple(map(int,r.values())) for r in csvrows(p)]
def boardrows(p):
 out=defaultdict(dict)
 for a in csvrows(p/'grid.csv'):
    r=int(a['R'])
    for x,c in enumerate(a['colours'],-r):out[r][x,int(a['y'])]=int(c)
 return out
boards={**boardrows(base),**boardrows(e)}
rec={row[0]:row[1:5] for s in (base,e) for row in ints(s/'records.csv')}
fmt=struct.Struct('<iiii16384s')
def seed(p):
 x,y,d,pad,b=fmt.unpack(p.read_bytes());assert pad==0 and max(b)<5
 return x,y,d,bytearray(b)
def trace(r):
 t,x,y,d=rec[r];g=boards[r].copy();out=[]
 for i in range(170):
    c=g.get((x,y),0);l='LRRLL'[c]
    out.append((x,y,d,c,l));d=(d+(-1 if l=='L' else 1))%4;g[x,y]=(c+1)%5
    x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
 return out
def run(p):
 rare=ints(e/'rare.csv')
 observed=[];newrec=[];visits=[]
 for start,n,count,before,after in rare:
    assert (start-24000000000000)%1048576==0
    x,y,d,b=seed(e/f'block-{start}.bin')
    R=before;h=0;home=[];seen=[]
    for t in range(start+1,start+n+1):
        assert -63<x<63 and -63<y<63
        r=max(abs(x+(0,0,1,1)[d]),abs(y+(0,1,1,0)[d]))
        if r==0:home.append(t)
        j=(y+64)*128+x+64;c=b[j];b[j]=(c+1)%5
        if x<=-47:
            h+=1;observed.append((t,x,y,d,c,r))
        d=(d+(1 if c in (1,2) else -1))%4
        x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
        if max(abs(x),abs(y))>R:
            R+=1;newrec.append(R);seen.append(t)
            assert rec[R]==(t,x,y,d)
            assert all(b[(v+64)*128+u+64]==c for (u,v),c in boards[R].items())
            assert len(boards[R])==(2*R+1)**2 and sum(b)==sum(boards[R].values())
    assert (x,y,d,b)==seed(e/f'block-{start}-end.bin')
    assert h==count and R==after
    for t in seen:
        a=max([i for i in home if i<=t],default=0)
        z=min([i for i in home if i>t],default=0)
        if a and z:print('Record',t,'home moves',a,z,'absent',z-a-1)
 assert observed==ints(e/'edge.csv') and newrec==sorted(r for r in rec if r>=54)
 print('All',len(rare),'rare blocks,',len(observed),'reads at x <= -47, records',newrec)
 for r in sorted(k for k in rec if k>=54):
    t,x,y,d=rec[r]; n=r-26
    curr=trace(r);old=trace(r-1)
    def diff(fn):return next((i for i,(u,v) in enumerate(zip(old,curr)) if fn(u,v)),None)
    turn=diff(lambda u,v:u[4]!=v[4])
    pos=diff(lambda u,v:(u[0]-1,u[1]+1)!=v[:2])
    first=diff(lambda u,v:u[3]!=v[3])
    print('R',r,t,x,y,'NESW'[d],'first colour',first,'changed turn',turn,'changed position',pos)
    if r==54:
        print('Pose hit',(x,y,d)==(-54,33,3),'word hit',''.join(z[4] for z in curr[:115])=='LLRR'*28+'LLL','offsets hit',(turn,pos)==(110,111))
        print('Prelanding', [z[:5] for z in observed if t-1<=z[0]<=t])
run(e)
