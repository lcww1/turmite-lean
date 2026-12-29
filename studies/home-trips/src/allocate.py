"""Regenerate interval, contact and crossing schedules from firstfour.csv.gz.
Positions in a schedule are one-based trip numbers. A zero uses a spare."""
from pathlib import Path
from collections import defaultdict, Counter, deque
import sys,csv,io,gzip
if not __debug__:raise RuntimeError('enable assertions')
E=Path(__file__).resolve().parents[1]/'evidence'
if '--extended' in sys.argv:E=E/'test'
def load(path):
 a=defaultdict(list);tr=defaultdict(list);before=0
 for line in path:
    vals=list(map(int,line.split(',')))
    t,x,y,d,c,r=vals[:6]
    assert len(vals)==6+r and r==max(-x,x+1,-y,y+1)
    assert t>before and c==len(a[x,y])<4 and all(j%2==1 for j in vals[6:-1])
    before=t
    a[x,y].append(vals)
    if c==3:
        for k in range(1,r):
            four=tuple((z[5+k]+1)//2 for z in a[x,y])
            assert list(four)==sorted(four) and four[0]>0
            tr[k].append(four+(x,y,t))
 return a,tr

def interval(rows,q):
 # Fourth-read time is already nondecreasing deadline order.
 parent={};sol=[]
 def get(i):
    p=i
    while p in parent:p=parent[p]
    while i!=p:parent[i],i=p,parent[i]
    return p
 for a,b,c,d,x,y,t in rows:
    j=get(a*q)
    if j>=(d+1)*q:sol.append(0)
    else:parent[j]=get(j+1);sol.append(j//q)
 return sol

def match(options,q):
 # Augment the current matching via a shortest alternating path.
 # Retain the first failed search as a verifiable lower bound.
 owners=defaultdict(set);paid=[0]*len(options);first=set()
 for i in range(len(options)):
    queue=deque([i]);pred={};seen={i};free=0
    while queue and not free:
        j=queue.popleft()
        for h in options[j]:
            if h in pred:continue
            pred[h]=j
            if len(owners[h])<q:
                free=h;break
            for v in sorted(owners[h]):
                if v not in seen:
                    seen.add(v);queue.append(v)
    if free:
        while free:
            j=pred[free];owners[free].add(j)
            old=paid[j];paid[j]=free
            if old:owners[old].remove(j)
            free=old
    elif not first:
        assert len(seen)>q*len(pred)
        first=seen
 return paid,first
def best(rows,which):
 opts=[tuple(dict.fromkeys(r[which])) for r in rows]
 fail=set()
 for q in range(1,1+len(rows)):
    paid,why=match(opts,q)
    if not why:return q,paid,fail
    fail=why
 raise ValueError

def produce(f):
 a,tr=load(f)
 print(len(a),'read sites;',sum(len(s) for s in a.values()),'early reads;',sum(map(len,tr.values())),'charges')
 schedule=[['k','x','y','interval1','interval2','contact','right','lowerContact','lowerRight']]
 stats=[['k','claims','q1miss','q2miss','contact','right','latest','singleTrip','maxSingle','firstMiss']]
 conflicts=[['k','trip','x','y','t4']]
 for k in sorted(tr):
    rows=tr[k]
    one=interval(rows,1);two=interval(rows,2)
    q,S,F=best(rows,slice(0,4));p,A,G=best(rows,slice(2,4))
    counts=Counter(z[3] for z in rows)
    small=Counter(z[0] for z in rows if z[0]==z[3])
    l=[k,len(rows),one.count(0),two.count(0),q,p,max(counts.values()),sum(small.values()),max(small.values(),default=0),next((r[-1] for r,y in zip(rows,one) if not y),0)]
    stats.append(l);print(*l,flush=True)
    for i,(a,b,c,d,x,y,t) in enumerate(rows):
        schedule.append([k,x,y,one[i],two[i],S[i],A[i],int(i in F),int(i in G)])
        if a==d and small[a]>1:conflicts.append([k,a,x,y,t])
 for name,rows in [('capacities.csv',stats),('conflicts.csv',conflicts),('schedule.csv.gz',schedule)]:
    blob=io.StringIO();csv.writer(blob,lineterminator='\n').writerows(rows)
    data=blob.getvalue().encode()
    p=E/name
    if '--write' in sys.argv:p.write_bytes(gzip.compress(data,mtime=0) if name.endswith('.gz') else data)
    assert (gzip.decompress(p.read_bytes()) if name.endswith('.gz') else p.read_bytes())==data
if __name__=='__main__':
 with gzip.open(E/'firstfour.csv.gz','rt') as f:produce(f)
