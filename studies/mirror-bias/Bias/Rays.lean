import Bias.MoveNet
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {p q : ℝ} {E T A B S U : Patch} {s : Rotor} {x y z u w c e : Cell}
variable {m n : ℕ} {i j : ℤ} {a b d : Cell}

def squareV (m : ℕ) : Patch :=
  Finset.Icc (-(m:ℤ)) (m:ℤ) ×ˢ Finset.Icc (-(m:ℤ)) (m:ℤ)

def squareE (m : ℕ) : Patch :=
  Finset.Ico (-(m:ℤ)) (m:ℤ) ×ˢ Finset.Ico (-(m:ℤ)) (m:ℤ)

theorem sqV : x ∈ squareV m ↔
    -(m:ℤ) ≤ x.1 ∧ x.1 ≤ m ∧ -(m:ℤ) ≤ x.2 ∧ x.2 ≤ m := by
  simp [squareV,and_assoc]

theorem sqE : c ∈ squareE m ↔
    -(m:ℤ) ≤ c.1 ∧ c.1 < m ∧ -(m:ℤ) ≤ c.2 ∧ c.2 < m := by
  simp [squareE,and_assoc]

theorem sqInternal (s : Rotor) (m : ℕ) : internal s (squareV m) = squareE m := by
  ext c
  rw [bothEnds,sqE,sqV,sqV]
  by_cases h : rising s c <;> simp [lo,hi,h] <;> omega

theorem sqLink (l : link s c x y) : c ∈ squareE m ↔ x ∈ squareV m ∧ y ∈ squareV m := by
  rw [← sqInternal s m,inLink l]

theorem sqInc : incident s (squareV m) ⊆ squareE (m+1) := by
  intro c h
  rw [nearEnd,sqV,sqV] at h
  rw [sqE]
  by_cases b : rising s c <;> simp [lo,hi,b] at h <;> omega

theorem sqGrow (h : m ≤ n) : squareV m ⊆ squareV n := by
  intro c t
  rw [sqV] at *
  omega

theorem edgeGrow (h : m ≤ n) : squareE m ⊆ squareE n := by
  intro c t
  rw [sqE] at *
  omega

def ray (z u w : Cell) : ℤ :=
  (if u.2 = z.2 ∧ z.1 < u.1 ∧ u.2 < w.2 then 1 else 0) -
  (if w.2 = z.2 ∧ z.1 < w.1 ∧ w.2 < u.2 then 1 else 0)

def atRow (z u : Cell) : ℤ := if u.2 = z.2 ∧ z.1 < u.1 then 1 else 0

theorem diagonalStep (l : link s c x y) :
    (y.1 = x.1+1 ∨ x.1 = y.1+1) ∧ (y.2 = x.2+1 ∨ x.2 = y.2+1) := by
  have h := (bondData l).1
  simp [diagonals,Prod.ext_iff] at h
  omega

theorem orderPreserved (l : link .right c x y) (h : link .left d u w)
    (ne : c ≠ d) (a : u.2 = x.2) (b : w.2 = y.2) : u.1 < x.1 ↔ w.1 < y.1 := by
  have z := (bondData l).2
  have r := (bondData h).2
  have j := diagonalStep l
  have i := diagonalStep h
  have p := endValid l
  have q := endValid h
  simp [rising,tileBetween,Prod.ext_iff] at p q z r ne
  omega

theorem oneRayUp (l : link .right c x y) (h : link .left d u w)
    (ne : c ≠ d) (a : y.2 = x.2+1) (b : w.2 = u.2+1) :
    ray w x y - ray u x y = atRow w x - atRow w y := by
  have r : u.2 = x.2 → (u.1 < x.1 ↔ w.1 < y.1) :=
    fun m => orderPreserved l h ne m (by omega)
  unfold ray atRow
  split_ifs <;> omega

theorem oneRay (l : link .right c x y) (h : link .left d u w)
    (ne : c ≠ d) (b : w.2 = u.2+1) :
    ray w x y - ray u x y = atRow w x - atRow w y := by
  rcases (diagonalStep l).2 with a|a
  · exact oneRayUp l h ne a b
  have k := oneRayUp (revBond l) h ne a b
  unfold ray at *
  omega

end
end TurmiteLean.Redraw.Probability.Bias
