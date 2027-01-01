import Bias.ProductLaws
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

def spinPoint : Cell ≃ Cell where
  toFun z := (-z.2,z.1)
  invFun z := (z.2,-z.1)
  left_inv z := by simp
  right_inv z := by simp

def spinTile : Cell ≃ Cell where
  toFun z := (-z.2-1,z.1)
  invFun z := (z.2,-z.1-1)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

def swivel (s : Rotor) : Warp s s where
  pt := spinPoint
  tileMap := spinTile
  edge := by
    intro c u w
    have h : rising s (spinTile c) ↔ ¬rising s c := by
      cases s <;> simp [rising,spinTile] <;> omega
    simp only [link,hi,lo,h]
    by_cases a : rising s c <;> simp [a,spinTile,spinPoint,Prod.ext_iff] <;> omega

theorem squareSpinV (m : ℕ) : (squareV m).image spinPoint = squareV m := by
  ext z
  obtain ⟨w,rfl⟩ := spinPoint.surjective z
  simp [sqV,spinPoint]
  omega

theorem squareSpinE (m : ℕ) : (squareE m).image spinTile = squareE m := by
  ext z
  obtain ⟨w,rfl⟩ := spinTile.surjective z
  simp [sqE,spinTile]
  omega

def sideArm (s : Rotor) (m n : ℕ) (f : Cell → ℤ) (A : Patch) : Prop :=
  ∃ x ∈ squareV m, f x = (m:ℤ) ∧ rising s x ∧
    farNet s (squareV n) x (A \ squareE m)

def missed (s : Rotor) (m n : ℕ) (f : Cell → ℤ) (A : Patch) :=
  bit (¬ sideArm s m n f A)

theorem sideMono (s : Rotor) (m n : ℕ) (f : Cell → ℤ) : Antitone (missed s m n f) := by
  intro A B h
  refine bitLe fun j z => j ?_
  obtain ⟨x,a,b,r,t⟩ := z
  exact ⟨x,a,b,r,farGrow (Finset.sdiff_subset_sdiff h (Finset.Subset.refl _)) t⟩

theorem spinMiss (s : Rotor) (m n : ℕ) (f : Cell → ℤ) (A : Patch) :
    missed s m n f (A.image spinTile) = missed s m n (fun z => f (spinPoint z)) A := by
  have r (x) : rising s (spinPoint x) ↔ rising s x := by
    simp [rising,spinPoint];omega
  have e : A.image spinTile \ squareE m = (A \ squareE m).image spinTile := by
    rw [Finset.image_sdiff _ _ spinTile.injective,squareSpinE]
  have b (x) : farNet s (squareV n) (spinPoint x) ((A \ squareE m).image spinTile) ↔
      farNet s (squareV n) x (A \ squareE m) := by
    simpa only [swivel,squareSpinV] using
      (warpFar (r:=swivel s) (U:=squareV n) (x:=x) (A:=A \ squareE m))
  unfold missed sideArm
  rw [e]
  conv_lhs => rw [← squareSpinV m]
  simp only [Finset.exists_mem_image,r,b]

theorem spinMean (s : Rotor) (p : ℝ) (m n : ℕ) (f : Cell → ℤ) :
    av p (squareE (n+1)) (missed s m n f) =
      av p (squareE (n+1)) (missed s m n (fun z => f (spinPoint z))) := by
  conv_lhs => rw [← squareSpinE (n+1),avMap]
  exact avEq p fun A _ => spinMiss _ _ _ _ A

end
end TurmiteLean.Redraw.Probability.Bias
