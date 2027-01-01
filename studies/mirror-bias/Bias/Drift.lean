import Bias.Price
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}

open scoped symmDiff

def charge (v : Word) (l : Rotor) (x y : Mask) :=
  if (number x : ℤ)%2 = 0 then chance v l * (1 - free y) else 1 - held l y

theorem ch01 (v : Word) (r : Rotor) : chance v r ∈ Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩

theorem charge01 (v : Word) (l : Rotor) (x : Mask) : UnitF (charge v l x) := by
  intro y
  have a := free01 y
  have b := held01 l y
  unfold charge
  split
  · exact ⟨mul_nonneg (ch01 v l).1 (sub_nonneg.mpr a.2), (mul_le_of_le_one_right (ch01 v l).1
      (by linarith [a.1] : 1-free y ≤ 1)).trans (ch01 v l).2⟩
  · exact ⟨by linarith [b.2],by linarith [b.1]⟩

theorem refund (V : Both v) (l : Rotor) {x} (k : AnyKey v x)
    (odd : (number x : ℤ)%2 ≠ 0) :
    1 - chance v l * free x ≤ predict V (charge v l) x := by
  have t := nextHeld V k l
  unfold predict P charge
  simp only [ite_eq_right odd]
  rw [integral_sub (integrable_const _) (integr (held01 l))]
  simpa [P] using sub_le_sub_left t (1:ℝ)

theorem gain_even (V : Both v) {x} (even : (number x : ℤ)%2 = 0) :
    predict V (credit V) x = P V (predict V short) x := by
  rw [predict,show credit V x = predict V short by funext y;exact ite_eq_left even]

theorem lockedCost (V : Both v) {x} (k : Locks.Good v x)
    (e : (number x : ℤ)%2 = 0) {z} (i : ((0,0),z) ∈ x) :
    chance v z + chance v z ^ 2 ≤ predict V short x + predict V (credit V) x := by
  obtain ⟨f,h⟩ := nonempty_of_measure_ne_zero k.1
  have ok : can x z := by rw [← show f (0,0) = z from h _ i];exact can_one h
  have j := firstCost V k ok
  rw [ite_eq_left i,pow_one] at j
  have a := atPoint V (sh01 x) x (dest x z)
  rw [show short x (dest x z) = 1 from ite_eq_left ⟨z,rfl⟩,mul_one] at a
  rw [gain_even V e]
  exact add_le_add (j.trans a) ((gains V k ok).trans
    (atPoint V (f:=predict V short) (fun y => upP V (sh01 y) y) _ _))

theorem freeCost (V : Both v) {x} (k : Locks.Good v x)
    (e : (number x : ℤ)%2 = 0) (u : (0,0) ∉ x.image Prod.fst)
    (r l : Rotor) (ne : r ≠ l) :
    let c := chance v r ^ 2 + chance v l ^ 2
    2*c ≤ predict V short x + predict V (credit V) x ∧
    chance v l * c ≤ predict V (charge v l) x := by
  have ok (z) : can x z := fun _ i => (u (Finset.mem_image_of_mem _ i)).elim
  have a (z) : chance v z ^ 2 ≤ (kernel v x (dest x z)).toReal := by
    have h := firstCost V k (ok z)
    rwa [ite_eq_right (show ((0,0),z) ∉ x from fun i => u (Finset.mem_image_of_mem _ i))] at h
  have t := distinct x ne
  have b := twoPoints V (sh01 x) x _ _ t
  have s (z) : short x (dest x z) = 1 := ite_eq_left ⟨z,rfl⟩
  rw [s,s,mul_one,mul_one] at b
  have h := (add_le_add (a r) (a l)).trans b
  dsimp only
  constructor
  · rw [gain_even V e,two_mul]
    exact add_le_add h ((add_le_add (gains V k (ok r)) (gains V k (ok l))).trans
      (twoPoints V (f:=predict V short) (fun y => upP V (sh01 y) y) x _ _ t))
  · have g (z) : charge v l x (dest x z) = chance v l := by
      have i : ((0,0),z) ∈ dest x z := Finset.mem_symmDiff.mpr (.inr
        ⟨by simp [pairMask],fun j => u (Finset.mem_image_of_mem _ j)⟩)
      simp [charge,e,free,show (0,0) ∈ (dest x z).image Prod.fst from Finset.mem_image_of_mem _ i]
    have j := twoPoints V (charge01 v l x) x _ _ t
    rw [g,g,← add_mul,mul_comm] at j
    exact (mul_le_mul_of_nonneg_left (add_le_add (a r) (a l)) (ch01 v l).1).trans j


theorem bothWeights {r l : Rotor} (ne : r ≠ l) (v : Word) :
    chance v r + chance v l = 1 := by
  have a := congrArg ENNReal.toReal (choices v)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at a
  unfold chance
  cases r <;> cases l <;> first | contradiction | exact a | rwa [add_comm]

theorem reward (V : Both v) {r l : Rotor} (ne : r ≠ l) (le : chance v l ≤ chance v r)
    {x} (k : Locks.Good v x) (e : (number x : ℤ)%2 = 0) :
    let a := chance v r
    let b := chance v l
    2-5*a*b ≤ predict V short x + predict V (credit V) x +
      2*(a-b)*(held l x - b + predict V (charge v l) x) := by
  dsimp only
  have ab := bothWeights ne v
  have t : 0 ≤ 2*(chance v r - chance v l) := by linarith
  have p := mul_nonneg t (upP V (charge01 v l x) x).1
  change 0 ≤ _ * predict V (charge v l) x at p
  by_cases h : (0,0) ∈ x.image Prod.fst
  · obtain ⟨⟨c,z⟩,i,u⟩ := Finset.mem_image.mp h
    change c = (0,0) at u
    subst c
    rcases (show z = l ∨ z = r by cases z <;> cases l <;> cases r <;> simp_all) with m|m
    · subst z
      rw [held,ite_eq_left i]
      linarith only [lockedCost V k e i,p,
        congrArg (fun w => w * (2 + chance v l)) ab,ab,
        congrArg (fun w => w * chance v r) ab]
    · subst z
      have y := mul_nonneg t (held01 l x).1
      linarith only [lockedCost V k e i,p,y,ab,
        congrArg (fun w => w * chance v r) ab,congrArg (fun w => w * chance v l) ab]
  obtain ⟨a,b⟩ := freeCost V k e h r l ne
  have j := mul_le_mul_of_nonneg_left b t
  have y := mul_nonneg t (held01 l x).1
  have d : 0 ≤ chance v r * chance v l *
      (1 - 4*chance v l*(chance v r - chance v l)) := by
    apply mul_nonneg (mul_nonneg (ch01 v r).1 (ch01 v l).1)
    nlinarith [sq_nonneg (4*chance v l-1),congrArg (fun w => w * chance v l) ab]
  generalize chance v r = A, chance v l = B at *
  have eq : A = 1-B := by linarith only [ab]
  rw [eq] at a j y d ⊢
  linarith only [a,j,y,d]

end
end TurmiteLean.Redraw.Probability.Bias
