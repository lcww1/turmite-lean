"""Generate untrusted candidates for verification against the literal walk in Lean."""
from collections import Counter,defaultdict
from pathlib import Path
import sys,csv,itertools,io
if not __debug__:raise RuntimeError('Assertions required')
root=Path(__file__).resolve().parents[1]
base=root/'src'
ns='TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay'
def header(mod):
 return f"""import {mod}
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace {ns}
open Ant Window Finset
open scoped Classical
"""
def finish():return 'end '+ns+'\n'
def ledger(ts,N):
 x=y=d=home=top=0
 cols={};cnt=Counter();H=[];reps={};active=Counter();current=[];X=defaultdict(list);obs=[];cases=[];end={};visits=defaultdict(list)
 def lit():
    rows=','.join(f'({-u},['+','.join(f'({-v},{w+1})' for v,w in L.items())+'])' for u,L in cols.items())
    return f'⟨⟨({-x},{-y}),.{ "NWSE"[d] },[{rows}],{cnt[1]},{cnt[4]},{cnt[5]}⟩,{top},{H}⟩'
 def supply(k,w):return (H[k-1] if len(H)>=k else 0) - (H[k+w-1] if len(H)>=k+w else 0)
 def demand(k,p,w):return sum(active[k+p+u] for u in range(1,w+1))
 def mark(k,p,t):
    X[k,p].append([t]+[demand(k,p,j) for j in (1,2,3)]+[supply(k,j) for j in (1,2,3)])
 for k in range(8,19):
    for p in range(2):mark(k,p,0)
 rec={0:lit()};arr=0
 for t in range(1,N+1):
    r=max(-x,x+1,-y,y+1)
    v=(x+(d in (2,3)),y+(d in (1,2)))
    top=max(top,max(map(abs,v)))
    z=x,y
    L=cols.setdefault(x,{})
    n=L.get(y,0);L[y]=n+1;c=n%5
    if n<3:visits[z].append((home,t,d))
    if c in (2,3):cnt[r]+=1
    d=(d+(1 if c in (2,3) else -1))%4
    x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
    w=(x+(d in (2,3)),y+(d in (1,2)))
    assert (v!=w)==(c in (2,3))
    if v==(0,0) and w!=v:
        current.append((home,arr,t-1,top))
        home+=1;arr=t
        if len(H)<top:H.extend([0]*(top-len(H)))
        for i in range(top):H[i]+=1
        for k in range(max(8,top-2),min(19,top+1)):
            if k<=top<=k+2:
                for p in [0,1]:
                    mark(k,p,t)
                    if k<=17 and supply(k,1)>=(p+1)*4*(k+p+1):end.setdefault((k,p),t)
        top=0
    assert home==(cnt[1]+1)//2
    if n==2 and r>=2:
        u=max((v,w),key=lambda f:max(map(abs,f)))
        assert max(map(abs,u))==r
        if u not in reps:
            reps[u]=t;active[r]+=1
            for p in [0,1]:
                for k in range(max(4,r-p-3),r-p):
                    C=[demand(k,p,j) for j in [1,2,3]]
                    B=[supply(k,j) for j in [1,2,3]]
                    m=[b-(p+1)*a for a,b in zip(C,B)]
                    if 8<=k<19:mark(k,p,t)
                    assert m[2]>=0
                    if k>=8:assert max(m[:2])>=0
                    if max(m[:2])<0:
                        cases.append((t,k,p,home,*C,*B,*m))
                        pass
    if t in ts:rec[t]=lit()
 return rec,X,cases,obs,end,current
HORIZON=12405772
START=2561920
def spans():
    _,X,_,_,E,H=ledger(set(),HORIZON)
    print(E,'height',max(r for j,a,b,r in H))
    allspans={};critical=[]
    for k,p in sorted(X):
        if k<13 or k>17:continue
        q=p+1;seq=X[k,p];stop=E.get((k,p),HORIZON+1)
        seq.append([HORIZON+1]+[0]*6)
        i=0;W=[]
        while seq[i+1][0]<=START:i+=1
        seq[i]=[START]+seq[i][1:]
        if stop<START:stop=START
        while seq[i][0]<stop:
            a=seq[i][0];m=seq[i][4:6]
            def valid(e):return e[0]<stop and any(q*e[o+1]<=m[o] for o in range(2))
            j=i
            while j+1<len(seq) and valid(seq[j]):j+=1
            assert j>i,(k,p,seq[i])
            b=seq[j][0]-1;w=1 if q*seq[j-1][1]<=m[0] else 2
            W.append((a,b,w));i=j
        allspans[k,p]=W
        print(k,p,len(W),sum(w==2 for a,b,w in W),seq[i][4],stop)
    return allspans,E



milestones=[5013456,9035760,HORIZON]
probes=[3389922,3505573,3624913,11146567,11972373,12254041]
def make():
 M,E=spans()
 req={START,*milestones,*probes}
 for key,W in M.items():
    for a,b,w in W:req.update((a,b))
    if key in E:req.add(max(START,E[key]))
 seq=[START]
 for t in sorted(req)[1:]:
    while t-seq[-1]>1750:seq.append(seq[-1]+1500)
    seq.append(t)
 rec,X,*_=ledger(set(seq),HORIZON)
 links=[];lines=[];n=0;init=prev=START;parts=[]
 for t in seq[1:]:
    parts.append((prev,t));prev=t
    if t in req or t-init>=9000:
        n+=1;label=f'Piece{n:04d}'
        s=header('Passage')+f'def init{init} : Book := {rec[init]}\n'
        for a,b in parts:s+=f'def literal{b} : Book := {rec[b]}\n'
        s+=f'theorem segment{t} (h : book {init} = init{init}) : book {t} = literal{t} := by\n'
        for a,b in parts:
            s+=f'  have j{b} : book {b} = literal{b} := joined (n:={b-a}) '+('h' if a==init else 'j'+str(a))+' (by decide +kernel)\n'
        s+=f'  exact j{t}\n'
        (base/(label+'.lean')).write_text(s+finish())
        links.append((label,init,t,int(t in req)))
        init=t;parts=[]
 (base/'pieces.csv').write_text('module,first,last,checkpoint\n'+''.join(f'{n},{a},{b},{i}\n' for n,a,b,i in links))
 (base/'coverage.csv').write_text('k,shift,first,last,width\n'+''.join(f'{k},{p},{a},{b},{w}\n' for (k,p),v in M.items() for a,b,w in v))
 (base/'ready.csv').write_text('k,shift,at\n'+''.join(f'{k},{p},{max(START,E[k,p])}\n' for (k,p) in M if (k,p) in E))
 print('Generated',len(links),'pieces',len(req),'key points')
 for i in milestones:print(i,next(n for n,a,b,f in links if b==i))
 for k,p in [(15,0),(14,1),(16,1)]:
    for row in X[k,p]:
        if row[0] in probes:print(k,p,row)
if __name__=='__main__':make()
