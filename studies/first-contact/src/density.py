"""First contact or reservation per shell. At and above 23 all recorded peaks are complete.
Read a full evidence directory or append approved complete groups to its prefix.
Only count trips strictly before the reservation trip, even within a burst.
"""
from collections import Counter
from pathlib import Path
from itertools import groupby,chain
from fractions import Fraction
import gzip,csv,sys
if not __debug__:raise RuntimeError('assertions required')
D=Path(sys.argv[1]);A=Path(sys.argv[2]);A.mkdir(exist_ok=True,parents=True)
contact="--contact" in sys.argv
extra=int(sys.argv[3]) if len(sys.argv)>3 and sys.argv[3].isdigit() else 0
active=[Path('work/fortyeight')/f'{i:03}' for i in range(1,extra+1)]
for p in active:assert (p/'ok').exists()
def reads():
 with gzip.open(D/'firstfour.csv.gz','rt') as f:yield from f
 for d in active:
    with open(d/'ext.csv') as f:yield from f
def peaks():
 with gzip.open(D/'heights.csv.gz','rt') as f:
    next(f)
    j=0
    for line in f:
        _,b,h=map(int,line.split(','));j+=b
        if h>=23:yield j,h
 for d in active:
    with open(d/'ext.peaks') as f:
        for line in f:
            _,j,h=map(int,line.split(',')[:3])
            assert h>=23
            yield j,h
def trips():
 j=0
 for k,group in groupby(peaks(),lambda v:v[0]):
    assert k>j;j=k
    yield j,max(h for _,h in group)
def getface(x,y,d):
 a=(x+(d in (2,3)),y+(d in (1,2)))
 b=(2*x+1-a[0],2*y+1-a[1])
 return max((a,b),key=lambda p:max(map(abs,p)))
signals={};opens={};arrive={};prev=0
for r in reads():
    t,x,y,d,c,s,z=map(int,r.split(',')[:7])
    assert t>prev;prev=t
    if s<25 or c>2:continue
    assert z%2 and s==max(-x,x+1,-y,y+1)
    item=t,(z+1)//2,x,y,d,getface(x,y,d)
    (arrive,signals,opens)[c].setdefault(s,item)
for s in opens:assert signals[s][0]<opens[s][0]
for s in signals:assert arrive[s][0]<signals[s][0]
if contact:signals=arrive
P=trips();p=next(P,None);H=Counter();conditions=[];rows=[]
for s,(t,j,x,y,d,v) in sorted(signals.items(),key=lambda it:it[1][0]):
    while p and p[0]<j:
        H[p[1]]+=1;p=next(P,None)
    op=opens.get(s)
    gap=op[0]-t if op else ''
    equal=int(op[-1]==v) if op else ''
    passed=0
    for k in range(23,s-2):
        a=sum(r for i,r in H.items() if i>=k)+1
        b=a-H[k]
        assert a>=b>=1
        flag=int(2*a>=3*b)
        passed+=flag
        rows.append([s,k,a,b,2*a-3*b,flag])
    m=s-25
    required=int(m%3==0)
    assert 2**(passed//2)<=sum(H.values())+1<=j
    conditions.append([s,t,j,x,y,d,op[0] if op else '',gap,equal,m,passed,required,2*(m//3) if required else '',passed-2*(m//3) if required else ''])
def write(name,head,data):
 with (A/name).open('w') as f:
    w=csv.writer(f,lineterminator='\n');w.writerow(head.split());w.writerows(data)
write('signal.csv','shell move trip x y d opening lead sameOwner total good sampled required slack',conditions)
write('step.csv','shell k nearPlusOne farPlusOne margin passed',rows)
for sampled in [True,False]:
 S={r[0] for r in conditions if not sampled or (r[-3] and r[9])}
 X=[r for r in rows if r[0] in S]
 print('sampled' if sampled else 'all',sorted(S),'steps',sum(r[-1] for r in X),'of',len(X),'min ratio',min((Fraction(a,b),s,k) for s,k,a,b,*_ in X))
print('failures',[r for r in conditions if r[-3] and r[-1]<0])
print('late',conditions[-3:])
