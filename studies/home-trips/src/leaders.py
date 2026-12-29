"""The changing unit of account is the farther face.
All deadlines and start dates are inclusive in the matching routines."""
import bisect,csv,gzip,sys,io
from collections import defaultdict
from pathlib import Path
from allocate import load,interval,match
if not __debug__:raise RuntimeError('enable assertions')
E=Path(__file__).resolve().parents[1]/'evidence'
if '--extended' in sys.argv:E=E/'test'
def owner(x,y):
 p=[(x,y),(x+1,y+1)] if (x+y)%2==0 else [(x+1,y),(x,y+1)]
 return max(p,key=lambda f:max(map(abs,f)))
def write(p,rows):
 f=io.StringIO();csv.writer(f,lineterminator='\n').writerows(rows)
 raw=f.getvalue().encode()
 if '--write' in sys.argv:p.write_bytes(gzip.compress(raw,mtime=0) if p.suffix=='.gz' else raw)
 assert (gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())==raw
def peak(rows):
 # For each right endpoint, inspect all attained left endpoints, beginning
 # with the latest. These dominate any choices in the intervening gaps.
 lo=[];v=0;w=1;l=0;r=0
 for a,b,c,d,x,y,t in rows:
    bisect.insort(lo,a)
    if d<a:return (1,0,a,d)
    for j,i in enumerate(reversed(lo),1):
        width=d-i+1
        if width*v>=len(lo)*w:break
        if j*w>v*width:v,w,l,r=j,width,i,d
 assert sum(l<=a and d<=r for a,b,c,d,x,y,t in rows)==v and r-l+1==w
 return v,w,l,r
def assign(events):
 reps={};f4=defaultdict(list);rows=defaultdict(list)
 for z,h in events.items():
    if len(h)<3:continue
    f=owner(*z)
    if f not in reps or h[2][0]<events[reps[f]][2][0]:reps[f]=z
    if len(h)==4:f4[f].append(z)
 for f,z in sorted(reps.items(),key=lambda j:events[j[1]][2][0]):
    h=events[z];t=h[2][0];r=h[2][5]
    assert max(map(abs,f))==r and len(f4[f])<=2
    for k in range(1,r):
        a,b,c=[(e[5+k]+1)//2 for e in h[:3]]
        rows[k].append((a+1,b,c,c-1,*z,t))
 return rows
def main():
 with gzip.open(E/'firstfour.csv.gz','rt') as f:events,_=load(f)
 rows=assign(events)
 stats=[['ring','faces','firstLastGap','unpaid','twoMissing','contactCapacity','secondStartMiss','peakCount','peakWidth','firstTrip','lastTrip']]
 members=[['k','trip','x','y','faceX','faceY','first','second','third','trip1','trip2','trip3','actualTrip','obstruction']]
 for k in sorted(rows):
    R=rows[k];lo=min(z[2]-z[0]+1 for z in R)
    S=interval(R,1)
    two=interval([u for u in R for _ in range(2)],1)
    delay=interval([(b+1,b,c,d,x,y,t) for a,b,c,d,x,y,t in R],1)
    touch=[sorted({a-1,b,c}) for a,b,c,d,x,y,t in R]
    last=set()
    for q in range(1,len(touch)+1):
        direct,W=match(touch,q)
        if not W:break
        last=W
    stats.append([k,len(R),lo,S.count(0),two.count(0),q,delay.count(0),*peak(R)])
    for i,(a,b,c,d,x,y,t) in enumerate(R):
        members.append([k,S[i],x,y,*owner(x,y),*[z[0] for z in events[x,y][:3]],a-1,b,c,direct[i],int(i in last)])
 write(E/'leaders.csv.gz',members);write(E/'limits.csv',stats)
 print('Grouped',len(members)-1,'payments across',len(rows),'rings;',sum(r[3] for r in stats[1:]),'misses')
 print('Least separation',min(r[2] for r in stats[1:]),'peak',max(stats[1:],key=lambda r:r[7]/max(1,r[8])))
 print('Missing if two trips per claim',[(r[0],r[4]) for r in stats[1:] if r[4]])
 print('Misses if start postponed to just after read two',sum(r[6] for r in stats[1:]),'largest minimum contact capacity',max(r[5] for r in stats[1:]))
if __name__=='__main__':main()
