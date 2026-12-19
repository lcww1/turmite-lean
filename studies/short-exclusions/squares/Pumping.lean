import Rows

namespace StripMotion
open StripGeometry

def blank : State Nat := ⟨⟨(0,0),(0,1)⟩,fun _ => 0⟩
def location (w : Word) (t : Nat) := (run w.physical blank t).head.loc
def Highway (w : Word) : Prop :=
  ∃ A P : Nat, 0<P ∧ ∃ v : Cell, v≠(0,0) ∧
    ∀ t, A≤t → location w (t+P) = add (location w t) v

theorem stride (X : Nat → Int) (A P : Nat) (u : Int)
    (ht : ∀ t, A ≤ t → X (t+P) = X t + u) (t : Nat) (h : A ≤ t) (j : Nat) :
    X (t+P*j) = X t + j*u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ht _ (by omega), ih, Int.natCast_succ, Int.add_mul]
    omega

/-- At multiples of the alleged period, three consecutive samples force
the second difference of the clock times the drift to be zero. -/
theorem quadratic (X : Nat → Int) (T a b : Nat) (x d : Int)
    (ha : a>0) (hb : b>0) (hd : d≠0)
    (sample : ∀ j : Nat, X (T+j*(a+b*j)) = x+d*j)
    (A P : Nat) (hP : P>0) (u : Int)
    (ht : ∀ t, A≤t → X (t+P) = X t+u) : False := by
  have pat (j : Nat) (hj : A ≤ j) :
      x+d*(P:Int)*j = X (T+P*A) + (((j:Int)*(a+b*P*j)-A)*u) := by
    have hp : A ≤ P*A := Nat.le_mul_of_pos_left A hP
    let m := j*(a+b*P*j)
    have hm : A ≤ m := Nat.le_trans hj (Nat.le_mul_of_pos_right j (by omega))
    have eq := stride X A P u ht (T+P*A) (by omega) (m-A)
    rw [Nat.add_assoc,← Nat.mul_add, Nat.add_sub_of_le hm] at eq
    have c : P*m = P*j*(a+b*(P*j)) := by unfold m; grind
    rw [c, sample, Int.natCast_sub hm] at eq
    unfold m at eq
    simp only [Int.natCast_mul, Int.natCast_add] at eq
    grind
  have g := pat A (by omega)
  have h := pat (A+1) (by omega)
  have k := pat (A+2) (by omega)
  simp only [Int.natCast_add, Int.natCast_one] at h k
  have e : 2*(b:Int)*P*u = 0 := by grind
  have hu : u = 0 := (Int.mul_eq_zero.mp e).resolve_left
    ((Int.mul_ne_zero (by omega) (by omega)))
  rw [hu, Int.mul_zero] at g h
  have : d*(P:Int) = 0 := by grind
  exact Int.mul_ne_zero hd (by omega) this

theorem noHighway {w : Word} (T a b : Nat) (y d : Int)
    (ha : a>0) (hb : b>0) (hd : d≠0)
    (sample : ∀ j : Nat, (location w (T+j*(a+b*j))).2 = y+d*j) :
    ¬Highway w := by
  rintro ⟨A,P,hP,v,_,tail⟩
  exact quadratic (fun t => (location w t).2) T a b y d ha hb hd sample A P hP v.2
    (fun t ht => congrArg Prod.snd (tail t ht))

theorem zero_panel (c : Panel) : Packed.inflate c ⟨blank.head,0⟩ = blank := by
  suffices h : c.decode 0 = fun _=>0 by simp [Packed.inflate,h,blank]
  funext z
  simp [Panel.decode,Panel.digit,Nat.shiftRight_eq_div_pow]

theorem from_packed {w : Word} {c : Panel} {s t : Packed} {n : Nat}
    (h : Packed.replay c w.cyclic 254 (fun _=>true) n s=some t) :
    run (raw w.cyclic) (Packed.inflate c s) n=Packed.inflate c t :=
  (Packed.sound (by decide) (fun _ _ => rfl) h).1

theorem northLaw {w : Word} {p : Plan} (f : Certificate p (raw w.cyclic))
    (T a b : Nat) (origin : run (raw w.cyclic) blank T = f.entrance)
    (north : f.corner.north=true)
    (outside : ∀ z,p.Exterior f.margin z → f.entrance.tape z=f.blank)
    (time : ∀ n, f.duration n n = a + b + 2*b*n) (j : Nat) :
    (location w (T+j*(a+b*j))).2 = f.entrance.head.loc.2 + p.step*j := by
  have clock : f.clock 0 0 j = j*(a+b*j) := by
    induction j with
    | zero => simp [Certificate.clock]
    | succ i ih =>
      rw [Certificate.clock, Nat.zero_add, ih, time]
      grind
  have h := (f.iterate 0 0 _ (f.original outside) j).1.1
  have proj : w.project blank = blank := by simp [blank,Word.project]
  unfold location
  rw [← clock, ← proj, ← Word.run_project,run_add,origin]
  change (run (raw w.cyclic) f.entrance _).head.loc.2 = _
  rw [h]
  simp [Corner.shift, Pose.shift, add, north, signed, span,Int.mul_comm]
end StripMotion

theorem StripMotion.chain {σ : Type} {w : StripMotion.Rule σ} {s t u : StripMotion.State σ}
    {n m : Nat} (h : run w s n=t) (k : run w t m=u) : run w s (n+m)=u := by
  rw [run_add,h,k]
