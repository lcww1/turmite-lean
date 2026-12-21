import Scan
namespace Sweeper.Memory.Affine.Census

def reads (n t : Nat) (e : Mark) :=
    Cap t ∧ safe e.x e.z ∧ atSite prepared t = point n e.x e.z ∧
    colour prepared t = e.c ∧ (S n : Int)+e.line.eval n = t

inductive Trace (n : Nat) : Nat → Nat → List Mark → Prop where
  | quiet {t u} : t≤u → (∀ i, t≤i → i<u → ¬Cap i) → Trace n t u []
  | one {t e} : reads n t e → Trace n t (t+1) [e]
  | seq {t u v a b} : Trace n t u a → Trace n u v b → Trace n t v (a++b)

theorem increasing {n t u w} (h : Trace n t u w) : t ≤ u := by
  induction h with
  | quiet a _ => exact a
  | one _ => omega
  | seq _ _ a b => omega

theorem plus_eval (a : Line) (m n : Nat) : (plus a m).eval n=a.eval n + m := by
  simp [plus,Line.eval];omega

theorem add_eval (a b : Line) (n : Nat) : (add a b).eval n=a.eval n+b.eval n := by
  simp only [add,Line.eval,Int.add_mul];omega

theorem less_eval (a b : Line) (n : Nat) : (less a b).eval n=a.eval n-b.eval n := by
  simp only [less,Line.eval,Int.sub_mul];omega

theorem relStep (n k : Nat) (hn : 60≤n) :
    (stepLine (n%3) k).eval n = (clockQ ((n-6+k)%3) (n-6+k) : Int) := by
  have h : (n%3+k)%3 = (n-6+k)%3 := by omega
  simp only [stepLine,Line.eval,h]
  rcases (show (n-6+k)%3=0 ∨ (n-6+k)%3=1 ∨ (n-6+k)%3=2 by omega) with r|r|r <;>
    rw [r] <;> simp only [clockQ] <;> omega

theorem relClock (n k : Nat) (hn : 60≤n) :
    (rel (n%3) k).eval n + S (n-6) = (S (n-6+k):Int) := by
  induction k with
  | zero => simp [rel,Line.eval]
  | succ k ih =>
    rw [rel,add_eval,relStep n k hn,show n-6+k.succ=n-6+k+1 by omega,Sstep]
    omega

theorem startClock (n k : Nat) (hn : 60≤n) :
    (S n:Int)+(openingTime (n%3) k).eval n = (S (n-6+k):Int) := by
  have b := relClock n 6 hn
  rw [show n-6+6=n by omega] at b
  have := relClock n k hn
  rw [openingTime,less_eval]
  omega

theorem finishClock (n k : Nat) (hn : 60≤n) :
    (S n:Int)+(closingTime (n%3) k).eval n =
    (S (n-6+k):Int)+lead ((n-6+k)%3)+24*((n:Int)-6+k)+216 := by
  have b := startClock n (k+1) hn
  rw [←Nat.add_assoc,Sstep,total _ _ (by omega)] at b
  have h : (n%3+k)%3 = (n-6+k)%3 := by omega
  rw [closingTime,less_eval,h]
  simp only [Line.eval,Int.zero_mul,Int.zero_add] at *
  omega

theorem traceWord {n k t : Nat} {a : Line} (w : List Event)
    (ok : ∀ i, ∀ v, w[i]?=some v →
      reads n (t+i) (attach k (plus a i) v)) :
    Trace n t (t+w.length) (stamps k a w) := by
  induction w generalizing t a with
  | nil => exact .quiet (by simp) (by simp;intros;omega)
  | cons e w ih =>
    have b := ok 0 e rfl
    have a0 : plus a 0 = a := by simp [plus]
    rw [Nat.add_zero,a0] at b
    have tail : Trace n (t+1) (t+1+w.length) (stamps k (plus a 1) w) := by
      apply ih
      intro i v h
      have r := ok (i+1) v (by simpa using h)
      have eq : plus (plus a 1) i=plus a (i+1) := by simp [plus];omega
      rw [eq,show t+1+i=t+(i+1) by omega]
      exact r
    rw [List.length_cons,show t+(w.length+1)=t+1+w.length by omega,stamps]
    exact Trace.seq (Trace.one b) tail

theorem markOK {n k m j i : Nat} {a : Line} {e : Event} (hn : 60≤n) (hk : k≤12)
    (hm : m=n-6+k) (bound : j<clockQ (m%3) m) (cp : capPos m j)
    (eq : (schedule (m%3) m)[j]?=some e)
    (tm : (S n:Int)+a.eval n+i=(S m:Int)+j) :
    reads n (S m+j) (attach k (plus a i) e) := by
  have v := actual bound eq
  have f := coord v
  have g := endInfo bound cp
  unfold geometry at g
  have s : safe (e.x-3*((k:Int)-6)) (e.z-((k:Int)-6)) := by unfold safe;omega
  refine ⟨(capAt bound).mpr cp,s,?_,v.2,?_⟩
  · rw [v.1]
    simp only [attach,point,Prod.mk.injEq]
    omega
  · simp only [attach,plus_eval]
    omega

theorem blockTrace {n k : Nat} (hn : 60≤n) (hk : k≤12) :
    Trace n (S (n-6+k)) (S (n-6+k+1)) (blocks (n%3) k) := by
  let m := n-6+k
  let q := m%3
  have hq : q<3 := by omega
  have ph : (n%3+k)%3=q := by unfold q m;omega
  let a:=lead q
  let b:=a+20*m+216+4*m
  have len : clockQ (m%3) m=b+tailLen q := total q m hq
  have step : S (m+1)=S m+b+tailLen q := by rw [Sstep,len];omega
  unfold blocks;rw [ph]
  have st : Trace n (S m) (S m+a) (stamps k (openingTime (n%3) k) (opening q)) := by
    have le : (opening q).length=a := ol q hq
    rw [←le]
    apply traceWord
    intro i v h
    have j := (List.getElem?_eq_some_iff.mp h).choose
    apply markOK hn hk (m:=m) rfl (by unfold b at len;omega) (.inl (by change i<a;omega))
    · change (schedule q m)[i]?=some v
      rw [beforeBottom q m hq (by unfold a at le;omega),first _ _ j];exact h
    · rw [startClock n k hn]
  have stop : Trace n (S m+b) (S (m+1)) (stamps k (closingTime (n%3) k) (closing q)) := by
    rw [step,←cl _ hq]
    apply traceWord
    intro i v h
    have j := (List.getElem?_eq_some_iff.mp h).choose
    rw [cl _ hq] at j
    rw [Nat.add_assoc]
    apply markOK hn hk (m:=m) rfl (by omega) (.inr (by change b≤b+i;omega))
    · change (schedule q m)[b+i]?=some v
      unfold schedule
      rw [later _ _ (by simp only [List.length_append,ol _ hq,dl,ul,rl,bl _ hq];unfold b a;omega)]
      simp only [List.length_append,ol _ hq,dl,ul,rl,bl _ hq]
      rw [show b+i-(lead q+20*m+216+4*m)=i by unfold b a;omega];exact h
    · have f := finishClock n k hn
      change _=(S m:Int)+lead q+24*((n:Int)-6+k)+216 at f
      unfold b a
      have mm : m=n-6+k := rfl
      omega
  have mid : Trace n (S m+a) (S m+b) [] := by
    apply Trace.quiet (by unfold b;omega)
    intro i l u h
    have hi : i-S m < clockQ (m%3) m := by omega
    rw [show i=S m+(i-S m) by omega,capAt hi] at h
    change i-S m<a ∨ b≤i-S m at h
    omega
  exact st.seq (mid.seq stop)

theorem wholeTrace {n k : Nat} (hn : 60≤n) (hk : k≤13) :
    Trace n (S (n-6)) (S (n-6+k)) (stream (n%3) k) := by
  induction k with
  | zero => exact .quiet (by simp) (by simp;intros;omega)
  | succ k ih =>
    rw [stream]
    exact (ih (by omega)).seq (blockTrace hn (by omega))

end Sweeper.Memory.Affine.Census
