"""Reproduce the height tests. The saved profile is a sparse lower bound.
Within every assignment window it includes every eligible home trip, since
the recording floor stays below the required height until read three."""
import sys, csv, gzip, io, itertools, re
from fractions import Fraction
from pathlib import Path
from collections import Counter
from bisect import bisect_left,bisect_right
from nested import read,solve
if not __debug__:raise RuntimeError("enable assertions")
D=Path(__file__).resolve().parents[1]/'evidence/test'
old=1500000000000
if '--six' in sys.argv:
 D=D.parent/'six'
 old=3000000000000
if '--twentyfour' in sys.argv:
 D=D.parent/'twentyfour'
 old=12000000000000
def write(name,out):
 f=io.StringIO();csv.writer(f,lineterminator='\n').writerows(out)
 p=D/name
 if '--write' in sys.argv:
    if name.endswith('.gz'):p.write_bytes(gzip.compress(f.getvalue().encode(),mtime=0))
    else:p.write_text(f.getvalue())
 else:
    data=gzip.decompress(p.read_bytes()).decode() if name.endswith('.gz') else p.read_text()
    assert data==f.getvalue(),name
def events(names):
 for p in names:
    with open(p) as f:yield from f
def save():
 names=sys.argv[sys.argv.index('--save')+1:]
 with gzip.open(D/'firstfour.csv.gz','rt') as f:L,H=read(f,events(names))
 # Retain only the earliest date of the largest recorded height per home number.
 with gzip.GzipFile(filename=str(D/'heights.csv.gz'),mode='wb',mtime=0,compresslevel=6) as f:
    f.write(b'deltaMove,deltaHome,height\n')
    t=h=0
    for j,(r,u,*_) in H.items():
        assert u>t and j>h
        f.write(f'{u-t},{j-h},{r}\n'.encode())
        t=u;h=j
def profile():
 with gzip.open(D/'heights.csv.gz','rt') as f:
    assert next(f).strip()=='deltaMove,deltaHome,height'
    t=h=0
    for line in f:
        u,j,r=map(int,line.split(','))
        assert u>0 and j>0 and r>0
        t+=u;h+=j
        assert h<=t<=old*2
        yield f'{t},{h},{r},0,0,0,0,2'
def run():
 with gzip.open(D/'firstfour.csv.gz','rt') as f:L,H=read(f,profile())
 assert all(a[1]<b[1] for a,b in zip(L,L[1:]))
 last=list(map(int,re.search(r'last\[\]=\{([^}]*)\}',Path(__file__).with_name('walk.cpp').read_text()).group(1).split(',')))
 rings=Counter();end={}
 with gzip.open(D/'firstfour.csv.gz','rt') as f:
    for row in f:
        t,x,y,d,c,r,*v=map(int,row.split(','))
        if c==2:rings[r]+=1;end[r]=t
 for k in range(1,len(last)):
    assert rings[k]==8*k-4 and end[k]==last[k],(k,end[k])
 before=sum(b<=old for a,b,*_ in L)
 print('Representatives',before,'to',len(L),'recorded home trips',len(H))
 maxk=max(z[2] for z in L)
 levels={k:[j for j,v in H.items() if v[0]>=k] for k in range(1,maxk+1)}
 table=[['shift','height','faces','maxDeficit','atMove','F','Mlower','peakF','peakMlower','peakMove','freshPeakF','freshPeakMlower','freshPeakMove']]
 for p in [0,1]:
    scores=[];short=[]
    for k,seq in levels.items():
        n=0;peak=(Fraction(0),0,0,0);late=peak;delta=(-10**18,)
        for a,t,r,x,y,A,C,*_ in L:
            if r<k+p:continue
            n+=1;m=bisect_left(seq,C)
            assert m and H[seq[m-1]][1]<t
            item=(Fraction(n,m),-t,n,m)
            peak=max(peak,item)
            if t>old:late=max(late,item)
            delta=max(delta,(n-m,-t,n,m))
            assert (n<=m+2 if p==0 else 2*n<=m),(p,k,t,n,m)
        if not n:continue
        table.append([p,k,n,delta[0],-delta[1],*delta[2:],*peak[2:],-peak[1],*late[2:],-late[1]])
        scores.append((peak,k));short.append((delta,k))
    print('Shift',p,'largest F/M bound',max(scores),'largest F-M bound',max(short))
 write('density-home.csv',table)
 cert=[['first','third','shell','x','y','homeFirst','homeThird','fx','fy','chosenHome','height','move','choices','skipped','exactCapacityTwo']]
 plans={};bad=[['miss','shell','demand','supply','thirdMoves','homeTrips']]
 for p,q in [(0,1),(0,2),(1,1)]:
    X,V,W=solve(L,H,p,q);plans[p,q]=X
    assert max(Counter(X.values()).values())<=q
    for i,j in X.items():
        a,t,k,x,y,A,C,*_=L[i]
        assert A<j<C and H[j][0]>=k-p and a<H[j][1]<t
    print('Max matching shift',p,'capacity',q,'unpaid',sum(i<before for i in V),'to',len(V))
    for i,(I,U) in zip(V,W):
        assert len(I)>q*len(U)
        N=set()
        for b in I:
            a,t,k,x,y,A,C,*_=L[b];seq=levels[max(1,k-p)]
            N.update(seq[bisect_right(seq,A):bisect_left(seq,C)])
        assert N==set(U)
        bad.append([L[i][1],L[i][2]+1,len(I),len(U),' '.join(str(L[b][1]) for b in I),' '.join(map(str,U))])
 I=set().union(*(set(z[4].split()) for z in bad[1:]))
 U=set().union(*(set(z[5].split()) for z in bad[1:]))
 print('Independent lower certificate',len(I),len(U),'difference',len(I)-len(U))
 assert len(I)-len(U)==len(L)-len(plans[0,1])
 write('obstructions.csv',bad)
 write('exact.csv.gz',[['third','home']]+[[L[i][1],v] for i,v in sorted(plans[0,1].items())])
 for direction in ['early','late']:
    used=set();skips=[];loss=[];where=[]
    for i,z in enumerate(L):
        a,t,k,x,y,A,C,*_=z
        seq=levels[max(1,k-1)];lo=bisect_right(seq,A);hi=bisect_left(seq,C)
        window=range(lo,hi) if direction=='early' else range(hi-1,lo-1,-1)
        for b,u in enumerate(window):
            j=seq[u]
            if j not in used:
                used.add(j);skips.append(b)
                if direction=='early':
                    assert a<H[j][1]<t and A<j<C
                    cert.append([a,t,k+1,*z[3:],j,*H[j][:2],hi-lo,b,plans[0,2].get(i,0)])
                break
        else:loss.append(t)
    print(direction,'misses',sum(z<=old for z in loss),'to',len(loss),'first',loss[:1],'max skipped',max(skips))
 write('plan.csv.gz',cert)
if __name__=='__main__':
 if '--save' in sys.argv:save()
 run()
