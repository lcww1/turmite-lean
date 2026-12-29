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
 for k in range(4,13):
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
        for k in range(4,13):
            if k<=top<=k+2:
                for p in [0,1]:
                    mark(k,p,t)
                    if k<8 and supply(k,3)>=(1+p)*12*(k+p+2):end.setdefault((k,p),t)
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
                    if k<13:mark(k,p,t)
                    assert m[2]>=0
                    if max(m[:2])<0:
                        cases.append((t,k,p,home,*C,*B,*m))
                        obs.append((home,t,r,z,u,tuple(visits[z]),max(active),sorted([j for j,a,b,peak in current if peak==k+2])))
    if t in ts:rec[t]=lit()
 return rec,X,cases,obs,end,current
def emit(a,b,S):
 return f"""def snap{b} : Book := {S}
theorem at{b} : book {b} = snap{b} := by
  exact joined (n:={b-a}) at{a} (by decide +kernel)
"""
def demo(step):
 s=header("Passage")
 rec,*_=ledger({0,8,step},step)
 s+='def snap0 : Book := '+rec[0]+'\ntheorem at0 : book 0 = snap0 := rfl\n'
 s+=emit(0,8,rec[8])+emit(8,step,rec[step])+finish()
 (base/'Probe.lean').write_text(s)
if __name__=='__main__' and len(sys.argv)>1:demo(int(sys.argv[1]))
def schedule(events,end,p):
    out=[];q=p+1
    i=0
    while events[i][0]<end:
        a,*v=events[i];n=v[:3];m=v[3:]
        def good(x,y):return [j for j in [0,1] if x[j]*q<=y[j]]
        cheap=good(n,m)
        def fits(y):
            t,*z=y
            ns=z[:3];ms=z[3:]
            return t<end and q*ns[2]<=m[2] and (bool(good(ns,m)) if cheap else not good(n,ms) and ns[1]==ns[2])
        j=i
        while j<len(events) and fits(events[j]):j+=1
        assert j>i,(p,events[i])
        b=events[j][0]-1
        paid=good(events[j-1][1:4],m)
        out.append((a,b,paid[0]+1 if paid else 0))
        i=j
    assert events[i][0]==end
    return out
def data():
    _,X,C,O,E,H=ledger(set(),143000)
    scheduleMap={k:schedule(X[k],E[k],k[1]) for k in sorted(E)}
    times={0}
    for k in sorted(E):
        assert next(r[4] for r in X[k] if r[0]==E[k])>=4*(k[1]+1)*(k[0]+k[1]+1)
        for a,b,u in scheduleMap[k]:times.update((a,b))
        times.add(E[k])
    for t,*_ in C:times.update([t-1,t])
    times.update([5539,62240])
    seq=[0]
    for t in sorted(times)[1:]:
        while t-seq[-1]>1750:seq.append(seq[-1]+1500)
        seq.append(t)
    return seq,scheduleMap,C,O,E,H
def modules():
    seq,schedules,C,O,E,H=data()
    rec,*_=ledger(set(seq),max(seq))
    (root/'evidence').mkdir(exist_ok=True)
    with (root/'evidence/segments.csv').open('w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['k','shift','first','last','shortWidth'])
        for k,p in schedules:
            for a,b,u in schedules[k,p]:w.writerow([k,p,a,b,u])
    n=0;mods=[];prev='Passage';a=0;start=0
    s=header(prev)+'def snap0 : Book := '+rec[0]+'\ntheorem at0 : book 0 = snap0 := rfl\n'
    for b in seq[1:]:
        s+=emit(a,b,rec[b]);a=b
        if b-start>=2300 or b==seq[-1] or len(s)>72000:
            n+=1;name=f'Step{n:03}';mods.append(name)
            (base/(name+'.lean')).write_text(s+finish())
            prev=name;s=header(prev);start=b
    (base/'steps').write_text('\n'.join(mods)+'\n')
    print(len(mods),'modules',len(seq),'snapshots',max(seq),'last')
    for k,v in schedules.items():print(k,len(v),[z for z in v if z[2]==0],E[k])
    return prev
if __name__=='__main__' and len(sys.argv)==1:modules()
