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
D=Path(__file__).resolve().parents[1]/'evidence'/('twentyfour' if '--twentyfour' in sys.argv else 'six' if '--six' in sys.argv else 'test')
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
 out=[['shift','k','faces','supplyLower','stopAfter','stopByMove','atRisk','firstRisk','worstSlack','move','n','mLower','worstNumerator','worstDenominator','ratioMove','newRisk','newSlack','newMove','newN','newMLower']]
 split=12000000000000 if '--twentyfour' in sys.argv else 3000000000000 if '--six' in sys.argv else 1500000000000
 high=max(z[2] for z in L)+1
 adapt=[['shift','k','move','shell','trip','faces1','faces2','faces3','lower1','lower2','lower3','slack1','slack2','slack3','firstFit']]
 for w in (1,2,3):
    for p in (0,1):
        failures=[];sealed=[];stress=[];count=0;hold=0;active=0;fresh=[];firstfail=None
        for k in range(1,high+1):
            extra=2*int(k==2 and p==0)
            stop=(p+1)*sum(4*r for r in range(k+p+1,k+p+1+w))-extra
            g=supply(k,w)
            if w==3 and k>=4:
                lists=[supply(k,1),supply(k,2),g]
                ns=[0,0,0]
            sat=0;near=();late=();worst=();risk=[];m=0;n=0;error=False
            if len(g)>=stop:
                sealed.append(k);sat=dates[bisect_right(homes,g[stop-1])]
            for a,t,r,x,y,A,C,*_ in L:
                if not k+p<=r<k+p+w:continue
                n+=1;m=bisect_left(g,C);z=m+extra-(p+1)*n
                if m<stop:risk.append(t)
                if w==3 and k>=4:
                    for i in range(3):ns[i]+=int(r<k+p+i+1)
                    assert ns[2]==n and not extra
                    if m<stop:
                        ms=[bisect_left(h,C) for h in lists]
                        balance=[v-(p+1)*b for v,b in zip(ms,ns)]
                        assert balance[-1]==z and z>=0
                        fit=next(i+1 for i,u in enumerate(balance) if u>=0)
                        adapt.append([p,k,t,r+1,C,*ns,*ms,*balance,fit])
                if z<0:
                    error=True
                    firstfail=min(firstfail or (t,k,n,m),(t,k,n,m))
                item=(z,t,n,m)
                near=min(near or item,item)
                if t>split:late=min(late or item,item)
                ratio=(Fraction((p+1)*n,m+extra) if m+extra else 999,-t,n,m,k)
                worst=max(worst or ratio,ratio)
            if error:failures.append(k)
            if w<3:continue
            if worst:stress.append(worst)
            if late:fresh.append((*late,k))
            if risk:active+=1
            new=sum(z>split for z in risk);count+=len(risk);hold+=new
            out.append([p,k,n,len(g),stop,sat,len(risk),min(risk,default=0),*(near or ('',)*4),
                *((worst[2],worst[3],-worst[1]) if worst else ('',)*3),new,*(late or ('',)*4)])
        print('Width',w,'shift',p,'shortfalls',failures,'earliest',firstfail)
        if w==3:
            assert not failures
            print(' Permanently covered',sealed,'risk tests',count,'fresh',hold,'worst fraction',max(stress),'fresh min slack',min(fresh,default=None))
 f=io.StringIO();csv.writer(f,lineterminator='\n').writerows(out)
 p=D/'bands.csv'
 if '--write' in sys.argv:p.write_text(f.getvalue())
 else:assert p.read_text()==f.getvalue()
 f=io.StringIO();csv.writer(f,lineterminator='\n').writerows(adapt)
 path=D/'flexible.csv'
 if '--write' in sys.argv:path.write_text(f.getvalue())
 else:assert path.read_text()==f.getvalue()
 for j in range(2):
    a=[row for row in adapt[1:] if row[0]==j]
    for lo in (0,split):
        group=[row for row in a if row[2]>lo]
        print('Adaptive',j,'after',lo,'by width',[sum(z[-1]==i for z in group) for i in (1,2,3)],'require three at',sorted({z[1] for z in group if z[-1]==3}))
if __name__=='__main__':run()
