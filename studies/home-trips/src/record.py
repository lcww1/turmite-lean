"""Reconstruct the actual landings from the monitored checkpoint blocks."""
from pathlib import Path
from collections import Counter,defaultdict
import csv,sys,struct
if not __debug__:raise RuntimeError("assertions required")
here=Path(__file__).resolve().parent.parent
e=here/'evidence/lrrll'
base=Path(sys.argv[1])/'studies/return-costs/evidence/lrrll'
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
    assert (start-6000000000000)%1048576==0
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
 assert observed==ints(e/'edge.csv') and newrec==sorted(r for r in rec if r>=53)
 print('All',len(rare),'rare blocks,',len(observed),'reads at x <= -47, records',newrec)
 for r in sorted(k for k in rec if k>=53):
    t,x,y,d=rec[r]; n=r-26
    assert (x,y,d)==(-r,r-21,3)
    if r==53:
        prev=seed(Path(sys.argv[1])/'studies/completed-trips/evidence/lrrll/end.bin')[3]
        assert [prev[128*(v+64)+12] for v in range(31,-24,-1)]==[1]*54+[0]
    assert [z[:5] for z in observed if z[1]==x+1 and t-1<=z[0]<=t]==[(t-1,x+1,y-1,3,1),(t,x+1,y,0,0)]
    curr=trace(r);old=trace(r-1)
    first=next(i for i,(u,v) in enumerate(zip(old,curr)) if u[3]!=v[3])
    print('R',r,t,x,y,'NESW'[d],'first colour',first,old[first],curr[first])
    for i in [4*n-2,4*n-1,4*n+2]:print('offset',i,old[i],curr[i])
    assert ''.join(z[4] for z in curr[:4*n+3])=='LLRR'*n+'LLL'
    assert curr[4*n+2]==(-r+1,30-r,1,0,"L")
    turn=next(i for i,(u,v) in enumerate(zip(old,curr)) if u[4]!=v[4])
    pos=next(i for i,(u,v) in enumerate(zip(old,curr)) if (u[0]-1,u[1]+1)!=v[:2])
    assert (turn,pos)==(4*n-2,4*n-1)
    print('R',r,'different turn, position, break',turn,pos,4*n+2)
run(e)
