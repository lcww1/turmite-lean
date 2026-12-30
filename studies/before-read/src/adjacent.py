"""Three-height supplies counted by exact trip maxima. Recover the sparse profile
and cap claims before a recording gap could have hidden a disqualifying peak."""
import sys,gzip,csv,io,re
from pathlib import Path
from bisect import bisect_left,bisect_right
from collections import defaultdict
from fractions import Fraction
from heapq import merge
from nested import demands
import nested
if not __debug__:raise RuntimeError('enable assertions')
D=Path(sys.argv[1])
def run():
 nested.birth={}
 with gzip.open(D/'firstfour.csv.gz','rt') as src:L=demands(src)
 recorded=defaultdict(list);dates=[];homes=[]
 with gzip.open(D/'heights.csv.gz','rt') as src:
    next(src);t=h=0
    for l in src:
        a,b,r=map(int,l.split(','))
        assert min(a,b,r)>0
        t+=a;h+=b;dates.append(t);homes.append(h);recorded[r].append(h)
 last=list(map(int,re.search(r'last\[\]=\{([^}]*)\}',Path(__file__).with_name('walk.cpp').read_text()).group(1).split(',')))
 def safe(height):
    # The floor cannot exceed height until the final third read on shell height+3.
    # Never use the last observed home number. It might still be live.
    if height+3>=len(last):return homes[-1]
    return homes[bisect_right(dates,last[height+3])-1]
 def supply(k,w):
    cutoff=safe(k+w)
    return [j for j in merge(*(recorded[r] for r in range(k,k+w))) if j<cutoff]
 # Prove a safe lower bound on each of the two distinct peak counts.
 # A cutoff chosen for the combined pair need not be safe for its first term.
 out=[['shift','k','move','trip','shell','ownerX','ownerY','innerFaces','outerFaces','innerTripsLower','outerTripsLower','missingUpper','spareLower','marginLower','thirdFaces','highest','innerExact','outerExact']]
 stats=[]
 for p in [0,1]:
    q=p+1
    for k in range(8,max(z[2] for z in L)+1):
        g=supply(k,1);h=supply(k+1,1)
        f1=f2=f3=allchecks=0
        ma=0;first=lastcheck=0;floor=None
        for a,t,r,x,y,A,C,fx,fy in L:
            ma=max(ma,r+1)
            if r==k+p+2:f3+=1
            if r==k+p:f1+=1
            elif r==k+p+1:f2+=1
            else:continue
            m=bisect_left(g,C);n=bisect_left(h,C)
            if m+n>=q*4*(2*k+2*p+3):continue
            allchecks+=1
            delta=m-q*f1
            first=first or t;lastcheck=t
            if delta>=0:continue
            rem=n-q*f2
            out.append([p,k,t,C,r+1,fx,fy,f1,f2,m,n,-delta,rem,rem+delta,f3,ma,int(C<=safe(k)),int(C<=safe(k+1))])
            floor=min(rem+delta,floor) if floor!=None else rem+delta
        stats.append([p,k,allchecks,first,lastcheck,floor])
    for lo in (0,142867,12000000000000):
        cases=[r for r in out[1:] if r[0]==p and r[2]>lo]
        if not cases:continue
        closest=min(cases,key=lambda z:z[13])
        print('Test',p,'after',lo,'cases',len(cases),'trips',len(set(z[3] for z in cases)),'smallest margin',closest[13],'move',closest[2],'last',max(z[2] for z in cases))
        print('exact inputs',sum(z[16]*z[17] for z in cases),'third occupied',sum(z[14]>0 for z in cases))
 for name,items in [('adjacent.csv',out),('counts.csv',[['shift','k','twoHeightChecks','first','last','minMarginLower']]+stats)]:
    f=io.StringIO();csv.writer(f,lineterminator='\n').writerows(items)
    dest=Path(sys.argv[2])/name
    if '--write' in sys.argv:dest.write_text(f.getvalue())
    else:assert dest.read_text()==f.getvalue()
 assert all(v[13]>=0 for v in out[1:])
if __name__=='__main__':run()
