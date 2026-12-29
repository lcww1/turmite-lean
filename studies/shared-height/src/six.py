"""Short independent check for the two exceptional intervals in the literal LLRRL walk.
The Lean certificates use their own evaluator and do not depend on these files."""
import csv,io,sys,hashlib
from pathlib import Path
from collections import Counter
D=Path(__file__).resolve().parents[1]/'evidence'
def verify(n,rows):
 f=io.StringIO()
 csv.writer(f,lineterminator='\n').writerows(rows)
 if '--write' in sys.argv:(D/n).write_text(f.getvalue())
 assert (D/n).read_bytes()==f.getvalue().encode()
if not __debug__:raise RuntimeError('run without -O')
x=y=d=j=peak=arr=0
seen=Counter();active=Counter();first={};owners={};peaks=Counter();past=[];groups={};trips={}
summary=[['move','peak','first','both','lower','shared','upper','needA','needB','minimum','shortage']]
keys=[(k,p) for k in range(4,8) for p in range(2)]
for k,p in keys:groups[k,p]=[[],[]]
events=[['test','k','move','trip','siteX','siteY','heading','oldColour','faceX','faceY','firstMove','firstTrip','cost1','cost2','cost3','trips1','trips2','trips3','missing','added','margin','afterFirstTrip']]
gaps=[['test','k','begin','end','startTrip','endTrip','recoveryTrip','finalPeak','minimum','firstMin','lastMin','minLength']]
prices=[['test','move','peak','trip','start','last','followingDeparture','afterFirstTrip']]
def prices_now(k,p):
 q=p+1
 return [q*sum(active[k+p+u] for u in range(1,w+1)) for w in (1,2,3)], [sum(peaks[k+u] for u in range(w)) for w in (1,2,3)]
def pose(x,y,d):return x+int(d in (2,3)),y+int(d in (1,2))
for t in range(1,142868):
 z=x,y;n=seen[z];c=n%5;r=max(-x,x+1,-y,y+1)
 incoming='NESW'[d];old=pose(x,y,d);peak=max(peak,max(map(abs,old)))
 if n==0:first[z]=t,j
 seen[z]+=1
 d=(d+(-1 if c in [0,1,4] else 1))%4
 x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
 new=pose(x,y,d)
 assert (new!=old)==(c in [2,3])
 left=old==(0,0) and old!=new
 if left:
    trips[j]=(arr,t-1,peak)
    past.append((j,arr,t-1,peak));peaks[peak]+=1;j+=1;peak=0;arr=t
 born=False
 if n==2:
    u=max((old,new),key=lambda a:max(map(abs,a)))
    assert max(map(abs,u))==r
    if u not in owners:
        owners[u]=t;active[r]+=1;born=True
 if not (born or left):continue
 for k,p in keys:
    cost,sup=prices_now(k,p)
    M=[a-b for a,b in zip(sup,cost)]
    assert M[2]>=0
    a,b=groups[k,p]
    if max(M[:2])<0:
        assert max(active)==k+p+2 and cost[1]==cost[2]
        if not a or a[-1][1] is not None:a.append([t,None,j])
        if not b or b[-1][1]!=M[2]:b.append((t,M[2]))
        if born and k+p<r<=k+p+3:
            ft,fj=first[z];eligible=[l for l in past if l[3]==k+2]
            assert len(eligible)==sup[2]-sup[1]
            events.append(['AB'[p],k,t,j,*z,incoming,c,*u,ft,fj,*cost,*sup,-M[1],len(eligible),M[2],sum(h>fj for h,*_ in eligible)])
            v=k+p;num=active[v+1];both=num+active[v+2]
            lower,middle,upper=peaks[v-1],peaks[v],peaks[v+1]
            A=min(num,max(0,both-upper))
            B=0 if lower>=2*num else max(0,2*both-lower)
            assert middle<max(A,B) and max(A,B)-middle==-M[1]
            summary.append([t,v,num,both,lower,middle,upper,A,B,max(A,B),max(A,B)-middle])
            if t in (5340,51809):
                for h,l,v,w in eligible:prices.append(['AB'[p],t,w,h,l,v,v+1,int(h>fj)])
    elif a and a[-1][1] is None:
        assert left and k<=trips[j-1][2]<=k+1
        lo,_,start=a[-1];a[-1][1]=t-1
        small=min(m for _,m in b)
        idx=[i for i,(dt,m) in enumerate(b) if m==small]
        assert len(idx)==1
        i=idx[0];u=b[i][0];v=b[i+1][0]-1 if i+1<len(b) else t-1
        gaps.append(['AB'[p],k,lo,t-1,start,j-1,j,trips[j-1][2],small,u,v,v-u+1])
        b.clear()
assert len(events)==17 and len(gaps)==3
assert [l[2:4] for l in gaps[1:]]==[[5336,5539],[46098,62240]]
assert [l[-3:-1] for l in gaps[1:]]==[[5340,5359],[51809,52703]]
assert max(active)==11
assert all(prices_now(k,p)[1][0]>=(p+1)*4*(k+p+1) for k,p in keys)
specific=[['homeTrip','start','last','peak','activations','firstMove','lastMove']]
for h in sorted(set(r[3] for r in events[1:])):
    evt=[r[2] for r in events[1:] if r[3]==h]
    specific.append([h,*trips[h],len(evt),evt[0],evt[-1]])
assert [n[0] for n in specific[1:]]==[327,2648,2672,2952,3233,3401]
assert len(prices)==21 and sum(a[-1] for a in prices[3:])==6
for name,rows in [('events.csv',events),('intervals.csv',gaps),('reserves.csv',prices),('six-trips.csv',specific)]:verify(name,rows)
for row in gaps[1:]:print(*row)
print('142867 moves, 16 activations on six trips, 20 supplying trips at the minima. OK')

assert len(summary)==17
verify('shared.csv',summary)
