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
    queue=[];order=[];last="Future";records=[];dep=[];n=0
    times=set(milestones+[3624913])
    for name,a,b,is_req in groups:
        order.append(name)
        queue.append((name,int(a),int(b)))
        if len(queue)<32 and int(b) not in times and name!='Piece0003':continue
        n+=1;label=f'Knot{n:03d}'
        s=header(last+'\n'+''.join('import '+j+'\n' for j,_,_ in queue))
        for j,x,y in queue:
            s+=f'theorem at{y} : book {y} = literal{y} := segment{y} at{x}\n'
        (base/(label+'.lean')).write_text(s+finish())
        records.append((label,queue[0][0],name))
        last=label;queue=[];order.append(last)
        if int(b) in milestones:
            newlabel='ReachMore'+str(milestones.index(int(b))+1)
            limits={(int(k),int(p)):int(t) for k,p,t in read("ready.csv")}
            W=defaultdict(list)
            for k,p,x,y,w in read('coverage.csv'):
                if int(x)<=int(b):W[int(k),int(p)].append((int(x),min(int(y),int(b)),int(w)))
            extent(newlabel,last,int(b),limits,W)
            records.append((newlabel,label,label));order.append(newlabel)
    assert not queue
    (base/'order').write_text(''.join(n+'\n' for n in order))
    (base/'cords').write_text(''.join(f'{n} {first} {last}\n' for n,first,last in records))

def extent(n,prev,T,lim,W):
    s=header(prev)+'namespace '+n+'\n'
    L={0:14,1:14}
    for k in range(15,21):
        for p in range(2):
            fixed=lim.get((k,p),T+1)<=T
            if fixed:L[p]=k
            stop='' if fixed else f' (stop : t ≤ {T})'
            d=k-1
            s+=f'theorem checked{k}x{p} (t : ℕ){stop} : ¬ Gap {d} {p} t := by\n'
            s+=f'  by_cases l : t ≤ {START}\n  · exact Extent3.prefix{p} t l {d} (by decide)\n'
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
theorem ceiling (i : ℕ) (l : i ≤ {T}) : row i ≤ 21 := by
  have e : (activations 1 20 {T}).card = 0 := by
    rw [demand_eq,at{T}]
    decide +kernel
  exact (empty_iff _ _).mp e i l

theorem far {{d p t : ℕ}} (a : 20 ≤ d) (lim : t ≤ {T}) : ¬ Gap d p t := by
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
  by_cases b : d < 14
  · exact Extent3.safe{p}ext t d lo (by omega)
  interval_cases d
"""
        for i in range(15,L[p]+1):
            s+=f"  · exact checked{i}x{p} t\n"
        s+=f"""
theorem prefix{p} (t : ℕ) (h : t ≤ {T}) (d : ℕ) (lo : 7 ≤ d) : ¬ Gap d {p} t := by
  by_cases b : d < {L[p]}
  · exact safe{p}ext t d lo b
  by_cases c : 20 ≤ d
  · exact far c h
  interval_cases d
"""
        for i in range(L[p]+1,21):s+=f"  · exact checked{i}x{p} t h\n"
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
