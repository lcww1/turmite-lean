"""Connect independently checked transitions to the actual blank history.
Select intervals from coverage.csv. The kernel checks both the chain and all
the endpoint inequalities including permanent stops. No generator is trusted."""
from generate import *
def plan():
    def read(name):
        with (base/name).open() as f:
            f=csv.reader(f);next(f)
            return list(f)
    groups=read("pieces.csv")
    queue=[];order=[];last="Joined";records=[];dep=[];n=0
    times=set(milestones+[3624913])
    for name,a,b,is_req in groups:
        order.append(name)
        queue.append((name,int(a),int(b)))
        if len(queue)<32 and int(b) not in times and name!='Piece0003':continue
        n+=1;label=f'Cord{n:03d}'
        s=header(last+'\n'+''.join('import '+j+'\n' for j,_,_ in queue))
        for j,x,y in queue:
            s+=f'theorem at{y} : book {y} = literal{y} := segment{y} at{x}\n'
        (base/(label+'.lean')).write_text(s+finish())
        records.append((label,queue[0][0],name))
        last=label;queue=[];order.append(last)
        if int(b)==3624913:
            make_twin(last)
            records.append(('Twin',label,label));order.append("Twin")
        if int(b) in milestones:
            newlabel='Extent'+str(milestones.index(int(b))+1)
            limits={(int(k),int(p)):int(t) for k,p,t in read("ready.csv")}
            W=defaultdict(list)
            for k,p,x,y,w in read('coverage.csv'):
                if int(x)<=int(b):W[int(k),int(p)].append((int(x),min(int(y),int(b)),int(w)))
            extent(newlabel,last,int(b),limits,W)
            records.append((newlabel,label,label));order.append(newlabel)
    assert not queue
    (base/'order').write_text(''.join(n+'\n' for n in order))
    (base/'cords').write_text(''.join(f'{n} {first} {last}\n' for n,first,last in records))

def make_twin(prev):
    t=3624912
    rec,*_=ledger({t},t)
    s=header(prev+'\nimport SharedHeight')
    s+=f'def beforeTwin : Book := {rec[t]}\n'
    s+="""
theorem twin_before : book 3624912 = beforeTwin := by
  have m : book 3624073 = literal3624073 := joined (n:=1500) at3622573 (by decide +kernel)
  exact joined (n:=839) m (by decide +kernel)

theorem twin_data :
    summary 14 0 3624913 = ⟨207189,29,29,29,27,42,42⟩ ∧
    summary 13 1 3624913 = ⟨207189,29,29,29,57,84,99⟩ ∧
    (activations 2 14 3624912).card = 28 := by
  rw [inspect_eq at3624913,inspect_eq at3624913,demand_eq,twin_before]
  decide +kernel

theorem twin_shape {t : ℕ}
    (aa : summary 14 0 t = ⟨207189,29,29,29,27,42,42⟩)
    (bb : summary 13 1 t = ⟨207189,29,29,29,57,84,99⟩)
    (e : (activations 2 14 (t-1)).card = 28) :
    AtRisk 0 14 t ∧ Helps 0 14 t ∧ AtRisk 1 13 t ∧ Helps 1 13 t ∧
    fees 14 t = 27 ∧ fees 15 t = 15 ∧ fees 13 t = 57 := by
  have firstA := congrArg Tally.f1 aa
  have nextA := congrArg Tally.f2 aa
  have a := congrArg Tally.m1 aa
  have b := congrArg Tally.m2 aa
  have c := congrArg Tally.m1 bb
  change (activations 1 14 t).card = 29 at firstA
  change (activations 2 14 t).card = 29 at nextA
  change fees 14 t = 27 at a
  change (trips 2 14 t).card = 42 at b
  change fees 13 t = 57 at c
  have other : (activations 1 15 t).card = 0 := by
    have i := split_faces 1 14 t
    have j := split_faces 1 15 t
    have k := split_faces 2 14 t
    norm_num at i j k
    omega
  have v := add_fees 14 t
  have w := add_fees 13 t
  unfold AtRisk Helps bill
  norm_num at v w ⊢
  omega

/-- One move strains both first-height tests. The very same 27 trips
form A's short first height and B's ample second height. These are
alternative estimates, not a simultaneous assignment of the same trips. -/
theorem twin :
    AtRisk 0 14 3624913 ∧ Helps 0 14 3624913 ∧
    AtRisk 1 13 3624913 ∧ Helps 1 13 3624913 ∧
    fees 14 3624913 = 27 ∧ fees 15 3624913 = 15 ∧ fees 13 3624913 = 57 :=
  twin_shape twin_data.1 twin_data.2.1 twin_data.2.2

/-- A needs 14 at height 15 and B needs 1, because the neighbouring
heights already provide 15 and 57 respectively. The actual count is 27. -/
theorem both_thresholds : requiredA 13 3624913 = 14 ∧ requiredB 13 3624913 = 1 ∧
    required 13 3624913 = 14 ∧ fees 14 3624913 = 27 := by
  unfold required requiredA requiredB shellOne shellPair fees
  simp only [demand_eq,supply_eq,at3624913]
  decide +kernel
"""
    (base/'Twin.lean').write_text(s+finish())

def extent(n,prev,T,lim,W):
    s=header(prev)+'namespace '+n+'\n'
    L={0:12,1:12}
    for k in range(13,18):
        for p in range(2):
            fixed=lim.get((k,p),T+1)<=T
            if fixed:L[p]=k
            stop='' if fixed else f' (stop : t ≤ {T})'
            d=k-1
            s+=f'theorem checked{k}x{p} (t : ℕ){stop} : ¬ Gap {d} {p} t := by\n'
            s+=f'  by_cases l : t ≤ {START}\n  · exact initial{p} t l {d} (by decide)\n'
            for a,b,w in W[k,p]:
                if b==T:
                    s+=f'  exact fun g => g.{w} (enough (a:={a}) (by omega) stop at{a} at{b} (by decide +kernel))\n'
                else:
                    s+=f'  by_cases b{b} : t ≤ {b}\n  · exact fun g => g.{w} (enough (a:={a}) (by omega) b{b} at{a} at{b} (by decide +kernel))\n'
            if fixed:
                a=lim[k,p]
                s+=f'  exact ready (a:={a}) (by omega) at{a} (by decide +kernel)\n'
            s+='\n'
    s+=f"""
theorem ceiling (i : ℕ) (l : i ≤ {T}) : row i ≤ 18 := by
  have e : (activations 1 17 {T}).card = 0 := by
    rw [demand_eq,at{T}]
    decide +kernel
  exact (empty_iff _ _).mp e i l

theorem far {{d p t : ℕ}} (a : 17 ≤ d) (lim : t ≤ {T}) : ¬ Gap d p t := by
  have m : (activations 1 (d+p) t).card = 0 := by
    apply (empty_iff _ _).mpr
    intro i h
    have := ceiling i (h.trans lim)
    omega
  intro h
  apply h.1
  simp [OK,PaidBand,m]

"""
    for p in range(2):
        s+=f"""theorem safe{p}ext (t d : ℕ) (lo : 7 ≤ d) (hi : d < {L[p]}) : ¬ Gap d {p} t := by
  by_cases b : d < 12
  · exact safe{p} t d lo b
  interval_cases d
"""
        for i in range(13,L[p]+1):
            s+=f"  · exact checked{i}x{p} t\n"
        s+=f"""
theorem prefix{p} (t : ℕ) (h : t ≤ {T}) (d : ℕ) (lo : 7 ≤ d) : ¬ Gap d {p} t := by
  by_cases b : d < {L[p]}
  · exact safe{p}ext t d lo b
  by_cases c : 17 ≤ d
  · exact far c h
  interval_cases d
"""
        for i in range(L[p]+1,18):s+=f"  · exact checked{i}x{p} t h\n"
        s+=f"""
def Need{p} := ∀ d ≥ {L[p]}, ∀ t > {T}, LastCritical d {p} t →
    (trips 3 d t).card < Limit {p} {p+1} d → Payment {p} d t

theorem reduce{p} (m : Need{p}) : RescueTest {p} := by
  intro d g t _ v x
  by_cases b : d < {L[p]}
  · exact (safe{p}ext t d (by omega) b v.1.1).elim
  by_cases h : t ≤ {T}
  · exact (prefix{p} t h d (by omega) v.1.1).elim
  exact m d (by omega) t (by omega) v x
"""
    s+=f"""
theorem every_height (t : ℕ) (h : t ≤ {T}) (d : ℕ) : Allow 2 d t ∧ Enough d t :=
  ⟨atA t (prefix0 t h) d,atB t (prefix1 t h) d⟩

theorem conditionalA (m : Need0) (d t : ℕ) : Allow 2 d t := rescuedA (reduce0 m) d t
theorem conditionalB (m : Need1) (d t : ℕ) : Enough d t := rescuedB (reduce1 m) d t
"""
    s+='end '+n+'\n'
    (base/(n+'.lean')).write_text(s+finish())
if __name__=='__main__':plan()
