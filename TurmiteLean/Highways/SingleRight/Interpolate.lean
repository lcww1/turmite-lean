import TurmiteLean.Highways.SingleRight.PairMachine
import TurmiteLean.Highways.SingleRight.GridSound

/-!
# Interpolation between two orbits

Weight a goes to the low endpoint, b to the high endpoint. Integer
identities avoid division. Only strict comparisons *before* the winning
corner are required, which preserves all ties in the correct order.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Interval

structure Weights where
  a : Nat
  b : Nat
  pos : 0 < a+b

def Mix (w : Weights) (x y z : Nat) := (w.a+w.b)*z = w.a*x + w.b*y

variable {w : Weights} {x y z u v r : Nat}

theorem Mix.const (w : Weights) (n : Nat) : Mix w n n n := Nat.add_mul _ _ _

theorem Mix.add (h : Mix w x y z) (g : Mix w u v r) :
    Mix w (x+u) (y+v) (z+r) := by
  unfold Mix at *
  simp only [Nat.mul_add,h,g]; omega

theorem Mix.le (h : Mix w x y z) (g : Mix w u v r) (a : x ≤ u) (b : y ≤ v) :
    z ≤ r := by
  apply Nat.le_of_mul_le_mul_left _ w.pos
  rw [h,g]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ b)

theorem Mix.lt (h : Mix w x y z) (g : Mix w u v r) (a : x < u) (b : y < v) :
    z < r := (h.add (.const _ 1)).le g a b

theorem Mix.sub (h : Mix w x y z) (g : Mix w u v r) (a : u ≤ x) (b : v ≤ y) :
    Mix w (x-u) (y-v) (z-r) := by
  have ha := Nat.mul_le_mul_left w.a a
  have hb := Nat.mul_le_mul_left w.b b
  unfold Mix at *
  simp only [Nat.mul_sub,h,g]
  omega

theorem Mix.earlier (h : Mix w x y z) (g : Mix w u v r) (a : u < x) (b : v < y) :
    Mix w ((x-u).pred) ((y-v).pred) ((z-r).pred) := by
  simp only [Nat.pred_eq_sub_one]
  exact (h.sub g (by omega) (by omega)).sub (.const _ 1) (by omega) (by omega)

theorem Mix.four (h : Mix w x y z) : Mix w (4*x) (4*y) (4*z) := by
  simpa only [show 4 = 1+1+(1+1) by rfl,Nat.add_mul,Nat.one_mul] using (h.add h).add (h.add h)

theorem Mix.unique (h : Mix w x y z) (g : Mix w x y r) : z = r :=
  Nat.le_antisymm (h.le g (by omega) (by omega)) (g.le h (by omega) (by omega))

structure Quad (w : Weights) (x y z : Four) : Prop where
  a : Mix w x.a y.a z.a
  b : Mix w x.b y.b z.b
  c : Mix w x.c y.c z.c
  d : Mix w x.d y.d z.d

inductive Index where
  | a | b | c | d

def Wins (v : Four) : Index → Prop
  | .a => v.a ≤ v.b ∧ v.a ≤ v.c ∧ v.a ≤ v.d
  | .b => v.b < v.a ∧ v.b ≤ v.c ∧ v.b ≤ v.d
  | .c => v.c < v.a ∧ v.c < v.b ∧ v.c ≤ v.d
  | .d => v.d < v.a ∧ v.d < v.b ∧ v.d < v.c

theorem winner (v : Four) : ∃ i, Wins v i := by
  by_cases a : Wins v .a
  · exact ⟨_,a⟩
  by_cases b : Wins v .b
  · exact ⟨_,b⟩
  by_cases c : Wins v .c
  · exact ⟨_,c⟩
  exact ⟨.d,by simp only [Wins] at *; omega⟩

local notation "L" => Parity.turnLeft

def formula (s : Nat) (h : Side) (v : Four) : Index → Result
  | .a => ⟨h,⟨s,v.b-v.a,v.c-v.a,v.d-v.a⟩,4*v.a⟩
  | .b => ⟨L h,⟨(v.a-v.b).pred,s,v.c-v.b,v.d-v.b⟩,4*v.b+1⟩
  | .c => ⟨L (L h),⟨(v.a-v.c).pred,(v.b-v.c).pred,s,v.d-v.c⟩,4*v.c+2⟩
  | .d => ⟨L (L (L h)),⟨(v.a-v.d).pred,(v.b-v.d).pred,(v.c-v.d).pred,s⟩,4*v.d+3⟩

private theorem small (a b : Nat) : smaller a b = min a b := by
  simp only [smaller,Bool.cond_eq_ite,Nat.ble_eq,Nat.min_def]

theorem compute {v : Four} {i : Index} (p : Wins v i) (h : Side) (s : Nat) :
    sweep s h v = formula s h v i := by
  simp only [sweep,small,Nat.sub_eq,Nat.mul_eq,Nat.add_eq,Bool.cond_eq_ite,Nat.beq_eq]
  cases i <;> simp only [Wins,formula] at *
  · rw [show min (min v.a v.b) (min v.c v.d) = v.a by omega,ite_eq_left (by omega)]
  · rw [show min (min v.a v.b) (min v.c v.d) = v.b by omega,
        ite_eq_right (by omega),ite_eq_left (by omega)]
  · rw [show min (min v.a v.b) (min v.c v.d) = v.c by omega,
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  · rw [show min (min v.a v.b) (min v.c v.d) = v.d by omega,
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

variable {X Y Z : Four} {i j : Index} {h : Side}

theorem same {s t : Nat} (e : (formula s h X i).heading = (formula t h Y j).heading) :
    i = j := by
  cases i <;> cases j <;> cases h <;> first | rfl | contradiction

theorem middle (q : Quad w X Y Z) (p : Wins X i) (r : Wins Y i) : Wins Z i := by
  cases i <;> simp only [Wins] at *
  · exact ⟨q.a.le q.b p.1 r.1,q.a.le q.c p.2.1 r.2.1,q.a.le q.d p.2.2 r.2.2⟩
  · exact ⟨q.b.lt q.a p.1 r.1,q.b.le q.c p.2.1 r.2.1,q.b.le q.d p.2.2 r.2.2⟩
  · exact ⟨q.c.lt q.a p.1 r.1,q.c.lt q.b p.2.1 r.2.1,q.c.le q.d p.2.2 r.2.2⟩
  · exact ⟨q.d.lt q.a p.1 r.1,q.d.lt q.b p.2.1 r.2.1,q.d.lt q.c p.2.2 r.2.2⟩

theorem interpolate (q : Quad w X Y Z) (s : Mix w x y z)
    (e : (sweep x h X).heading = (sweep y h Y).heading) :
    (sweep x h X).heading = (sweep z h Z).heading ∧
    Mix w (sweep x h X).moves (sweep y h Y).moves (sweep z h Z).moves ∧
    Quad w (sweep x h X).vals (sweep y h Y).vals (sweep z h Z).vals := by
  obtain ⟨i,p⟩ := winner X
  obtain ⟨j,r⟩ := winner Y
  rw [compute p,compute r] at e
  have eq := same e
  subst j
  rw [compute p,compute r,compute (middle q p r)]
  cases i <;> simp only [Wins,formula] at *
  · exact ⟨trivial,q.a.four,s,q.b.sub q.a p.1 r.1,q.c.sub q.a p.2.1 r.2.1,q.d.sub q.a p.2.2 r.2.2⟩
  · exact ⟨trivial,q.b.four.add (.const _ 1),q.a.earlier q.b p.1 r.1,s,
      q.c.sub q.b p.2.1 r.2.1,q.d.sub q.b p.2.2 r.2.2⟩
  · exact ⟨trivial,q.c.four.add (.const _ 2),q.a.earlier q.c p.1 r.1,
      q.b.earlier q.c p.2.1 r.2.1,s,q.d.sub q.c p.2.2 r.2.2⟩
  · exact ⟨trivial,q.d.four.add (.const _ 3),q.a.earlier q.d p.1 r.1,
      q.b.earlier q.d p.2.1 r.2.1,q.c.earlier q.d p.2.2 r.2.2,s⟩

end TurmiteLean.Highways.SingleRight.KernelMachine.Interval
