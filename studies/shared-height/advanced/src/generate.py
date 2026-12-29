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
                    if k<=12 and supply(k,1)>=(p+1)*4*(k+p+1):end.setdefault((k,p),t)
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
HORIZON=2561920
START=142867
def spans():
    _,X,_,_,E,H=ledger(set(),HORIZON)
    print(E,'height',max(r for j,a,b,r in H))
    allspans={};critical=[]
    for k,p in sorted(X):
        if k>14:continue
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


def make():
    M,E=spans()
    end=HORIZON
    req={START,500543,1531790,end}
    for key,W in M.items():
        for a,b,w in W:req.update((a,b))
        if key in E:req.add(max(START,E[key]))
    ts=[START]
    for t in sorted(req)[1:]:
        while t-ts[-1]>1750:ts.append(ts[-1]+1500)
        ts.append(t)
    rec,*_=ledger(set(ts),end)
    mods=[];prev='Step049';start=a=START;s=header(prev)
    for b in ts[1:]:
        s+=emit(a,b,rec[b]);a=b
        if b-start>=2700 or b==ts[-1]:
            name='Reach'+str(len(mods)+1).zfill(3);mods.append(name)
            (base/(name+'.lean')).write_text(s+finish())
            prev=name;s=header(prev);start=b
    (base/'chain').write_text(''.join(m+'\n' for m in mods))
    (base/'coverage.csv').write_text('k,shift,first,last,width\n'+''.join(f'{k},{p},{a},{b},{w}\n' for (k,p),v in M.items() for a,b,w in v))
    print(len(mods),'modules',len(ts),'checkpoints')
    write_claims(prev,M,E)
def write_claims(prev,M,E):
    s=header(prev+'\nimport OldTrips')
    s+="""
theorem ready {d p t a : ℕ} {s : Book} (l : a ≤ t) (e : book a = s)
    (h : (p+1)*(4*(d+p+2)) ≤ supply s 1 d) : ¬ Gap d p t := by
  rw [← e, ← supply_eq] at h
  intro g
  exact g.1 ((Nat.mul_le_mul_left (p+1) (single_limit (d+p) t)).trans
    (h.trans (card_le_card (trips_mono 1 d l))))

"""
    for (k,p),W in M.items():
        d=k-1
        lim='' if k<=12 else f' (stop : t ≤ {HORIZON})'
        s+=f'theorem settled{k}x{p} (t : ℕ){lim} : ¬ Gap {d} {p} t := by\n'
        s+=f'  by_cases v : t ≤ {START}\n  · exact outside{p} t v {d} (by decide)\n'
        for a,b,w in W:
            if b==HORIZON:
                s+=f'  exact fun g => g.{w} (enough (a:={a}) (by omega) stop at{a} at{b} (by decide +kernel))\n'
            else:
                s+=f'  by_cases m{b} : t ≤ {b}\n  · exact fun g => g.{w} (enough (a:={a}) (by omega) m{b} at{a} at{b} (by decide +kernel))\n'
        if k<=12:
            a=max(START,E[k,p])
            s+=f'  exact ready (a:={a}) (by omega) at{a} (by decide +kernel)\n'
        s+='\n'
    s+=f"""theorem ceiling15 (i : ℕ) (l : i ≤ {HORIZON}) : row i ≤ 15 := by
  have e : (activations 1 14 {HORIZON}).card = 0 := by
    rw [demand_eq,at{HORIZON}]
    decide +kernel
  exact (empty_iff _ _).mp e i l

theorem deep_absent {{d p t : ℕ}} (a : 14 ≤ d) (lim : t ≤ {HORIZON}) : ¬ Gap d p t := by
  have m : (activations 1 (d+p) t).card = 0 := by
    apply (empty_iff _ _).mpr
    intro i h
    have := ceiling15 i (h.trans lim)
    omega
  intro h
  apply h.1
  simp [OK,PaidBand,m]

"""
    for p in [0,1]:
        s+=f"""theorem safe{p} (t d : ℕ) (a : 7 ≤ d) (b : d < 12) : ¬ Gap d {p} t := by
  interval_cases d
"""
        for k in range(8,13):s+=f'  · exact settled{k}x{p} t\n'
        s+=f"""
theorem initial{p} (t : ℕ) (stop : t ≤ {HORIZON}) (d : ℕ) (a : 7 ≤ d) : ¬ Gap d {p} t := by
  by_cases b : d < 12
  · exact safe{p} t d a b
  by_cases c : 14 ≤ d
  · exact deep_absent c stop
  interval_cases d
  · exact settled13x{p} t stop
  · exact settled14x{p} t stop

"""
    s+=f"""
theorem both (t : ℕ) (h : t ≤ {HORIZON}) (d : ℕ) : Allow 2 d t ∧ Enough d t :=
  ⟨atA t (initial0 t h) d,atB t (initial1 t h) d⟩

theorem closestA :
    summary 11 0 500543 = ⟨28421,25,25,25,19,29,29⟩ := by
  rw [inspect_eq at500543]
  decide +kernel

theorem closestB :
    summary 11 1 1531790 = ⟨87475,34,52,52,64,107,135⟩ := by
  rw [inspect_eq at1531790]
  decide +kernel

def Remaining (p : ℕ) := ∀ d ≥ 12, ∀ t > {HORIZON}, AtRisk p d t → Helps p d t

theorem reduce_more (p : ℕ) (hp : p ≤ 1) (m : Remaining p) : Later p := by
  intro d a t _ risk
  by_cases small : d < 12
  · have u : ¬ Gap d p t := by
      interval_cases p
      · exact safe0 t d a small
      · exact safe1 t d a small
    apply (exact_shortage risk.1).mp
    exact Classical.byContradiction fun g => u ⟨mt (first d p t).mp (not_le_of_gt risk.1),g⟩
  by_cases early : t ≤ {HORIZON}
  · have u : ¬ Gap d p t := by
      interval_cases p
      · exact initial0 t early d a
      · exact initial1 t early d a
    apply (exact_shortage risk.1).mp
    exact Classical.byContradiction fun g => u ⟨mt (first d p t).mp (not_le_of_gt risk.1),g⟩
  exact m d (by omega) t (by omega) risk

"""
    (base/'Twelve.lean').write_text(s+finish())
if __name__=='__main__':make()
