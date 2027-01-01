"""Independent, streaming verification of the reservation, two-height and congestion tests.
Reads literal first-four data and delta-coded peaks, without nested.py or the main analysers."""
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction
import csv,sys,gzip,re
D,A=map(Path,sys.argv[1:])
if not __debug__:raise RuntimeError("enable assertions")
def rows(f):
 with (A/f).open() as h:yield from csv.DictReader(h)
def profile():
 t=h=0
 with gzip.open(D/'heights.csv.gz','rt') as f:
    next(f)
    for l in f:
        dt,dh,q=map(int,l.split(','));h+=dh;t+=dt
        assert min(dt,dh,q)>0
        yield h,t,q
def owner(x,y):
 i=(x+y)&1
 v=[(x,y+i),(x+1,y+1-i)]
 return max(v,key=lambda p:max(abs(p[0]),abs(p[1])))
P=profile()
last=list(map(int,re.search(r'last\[\]=\{([^}]*)\}',Path(__file__).with_name('walk.cpp').read_text()).group(1).split(',')))
assert len(last)==26
h,u,r=next(P)
prev=0;peaks=Counter();N=Counter();seen=set();history=defaultdict(list)
result=[];sample=[];closest=[];one=[];assign={int(row['move']):int(row['assignedTrip']) for row in rows('assignment-entire-eligible.csv')}
assert max(Counter(assign.values()).values())==5
fives=[];count=0;bursts=Counter()
with gzip.open(D/'firstfour.csv.gz','rt') as f:
 for line in f:
    t,x,y,d,c,s,b=map(int,line.split(',')[:7]);j=(b+1)//2
    if s<2:continue
    assert prev<t and b==2*j-1 and c==len(history[x,y]);prev=t
    history[x,y].append(j)
    o=owner(x,y)
    assert max(map(abs,o))==s
    if (o,c) in seen:continue
    seen.add((o,c));N[s,c]+=1
    if c==3:continue
    while h<j:
        assert u<t
        peaks[r]+=1
        h,u,r=next(P)
    if c==1 and s>=3:
        # The floor becomes permanently 23. Up to last[k+3], all peaks
        # of height k at least are also included in the shorter prefix.
        g=peaks[s-2];n=N[s,c]
        exact=s-2>=23 or t<=last[s+1]
        assert g>=n
        result.append((t,s,n,g,int(exact)))
    if c!=2:continue
    count+=1;bursts[j]+=1
    opts=set(history[x,y][:2])-{j}
    assert assign.pop(t) in opts
    if 188206953478<=t<=188206953510:
        assert opts=={5400082255}
        fives.append((t,s,x,y,j,*history[x,y][:2]))
    if N[s,2]!=1 or s<25:continue
    for k in range(23,s-2):
        a=sum(v for z,v in peaks.items() if z>=k)+1
        m=sum(v for z,v in peaks.items() if z>=k+2)+1
        assert a>=2*m
        one.append((s,k,a,m))
        if s%2 and k%2:sample.append((s,k,a,m))
    if s%2:
        assert j+1>=2**((s-25)//2)
assert len(fives)==5 and not assign
original=[(int(r['move']),int(r['shell']),int(r['cumulative']),int(r['g'])) for r in rows('reserves.csv') if r['read']=='2']
assert len(original)==len(result)
for q,v in zip(result,original):
 assert v[:3]==q[:3] and v[2]<=v[3]<=q[3] and (not q[4] or v[3]==q[3])
assert one==[(int(r['shell']),int(r['k']),int(r['near'])+1,int(r['far'])+1) for r in rows('ladder-2.csv') if int(r['k'])>=23]
for name,columns,values in [('staircase','shell k nearPlusOne farPlusOne',sample),('blocked','move shell x y trip trip1 trip2',fives)]:
 with (A/(name+'.csv')).open('w') as f:
    w=csv.writer(f,lineterminator='\n');w.writerow(columns.split());w.writerows(values)
print('matched',count,'forced',len(fives),'max burst',max(bursts.values()))
print('reserves',len(result),'proved by lower bound only',sum(not z[-1] for z in result),'tight',[(t,s,g) for t,s,n,g,e in result if n==g])
for title,U in [('all',one),('sample',sample)]:
 print(title,len(U),'min ratio',min((Fraction(a,m),s,k,a,m) for s,k,a,m in U),'worst margin',min((a-2*m,s,k) for s,k,a,m in U))
