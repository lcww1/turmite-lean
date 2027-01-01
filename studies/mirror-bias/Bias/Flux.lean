import Bias.Rays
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

def level (i j : ℤ) : ℤ := if i < j then 1 else 0

theorem levelStep (h : j = i+1) (k : ℤ) :
    level j k - level i k = -(if k = j then 1 else 0) := by
  unfold level;split_ifs <;> omega

def distant (n : ℕ) (x y z : Cell) :=
  if z.1 < -(n:ℤ) then level z.2 y.2 - level z.2 x.2 else 0

theorem rayFar (l : link .right c x y) (a : c ∈ squareE n) (j : z ∉ squareV n) :
    ray z x y = distant n x y z := by
  obtain ⟨b,h⟩ := (sqLink l).mp a
  rw [sqV] at j b h
  have r := (diagonalStep l).2
  unfold ray distant level
  split_ifs <;> omega

theorem pathFlux (e : A ⊆ squareE n) (t : Net .right A x y) :
    ∃ F : Cell → ℤ, (∀ z ∉ squareV n, F z = distant n x y z) ∧
      ∀ d ∉ A, ∀ u w, link .left d u w → w.2 = u.2+1 →
        F w - F u = atRow w x - atRow w y := by
  induction t with
  | self =>
    exact ⟨fun _ => 0,by simp [distant],by simp⟩
  | @step b y c h a l ih =>
    obtain ⟨F,f,g⟩ := ih
    refine ⟨fun z => F z + ray z b y,?_,?_⟩
    · intro z j
      dsimp only
      rw [f z j,rayFar l (e a) j]
      unfold distant;split <;> omega
    · intro d r u w z k
      have p := oneRay l z (by rintro rfl;contradiction) k
      have q := g d r u w z k
      dsimp only
      omega

def SidePair (m : ℕ) (x y : Cell) : Prop :=
  x ∈ squareV m ∧ y ∈ squareV m ∧ x.1 = -(m:ℤ) ∧ y.1 = (m:ℤ) ∧
  rising .right x ∧ rising .right y

def referenceFlux (m : ℕ) (x y z : Cell) : ℤ :=
  if z.1 ≤ -(m:ℤ) then level z.2 y.2 - level z.2 x.2
  else if (m:ℤ) ≤ z.1 then 0
  else level z.2 y.2 - level z.2 0

theorem outsideSector (h : SidePair m x y) (mn : m ≤ n) (j : z ∉ squareV n) :
    referenceFlux m x y z = distant n x y z := by
  obtain ⟨a,b,_,_,_,_⟩ := h
  rw [sqV] at a b j
  unfold distant referenceFlux level
  split_ifs <;> omega

theorem exteriorJump (h : SidePair m x y) (p : 0 < m)
    (l : link .left d u w) (k : w.2 = u.2+1) (a : d ∉ squareE m) :
    referenceFlux m x y w - referenceFlux m x y u = atRow w x - atRow w y := by
  obtain ⟨b,g,e,f,r,t⟩ := h
  rw [sqLink l,sqV,sqV] at a
  rw [sqV] at b g
  have i := (diagonalStep l).1
  have v := endValid l
  have q := endValid (revBond l)
  simp only [rising,ite_eq_right (show Rotor.left ≠ Rotor.right by decide),ite_true] at r t v q
  unfold atRow referenceFlux level
  omega

end
end TurmiteLean.Redraw.Probability.Bias
