import Bias.Rays
import Bias.ProductLaws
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

def classOfNet (A : Patch) (x : Cell) := {y | Net .right A x y}

def mergeInto (B : Patch) (V : Set Cell) := {y | ∃ x ∈ V, Net .right B x y}

theorem mergeClass (h : A ⊆ B) (x : Cell) :
    mergeInto B (classOfNet A x) = classOfNet B x := by
  ext y
  exact ⟨by rintro ⟨z,r,t⟩;exact appendNet (liftNet h r) t,fun j => ⟨x,Net.self,j⟩⟩

theorem classIff : classOfNet A x = classOfNet A y ↔ Net .right A x y := by
  constructor
  · intro h
    change y ∈ classOfNet A x
    rw [h]
    exact Net.self
  · intro h
    ext z
    exact ⟨appendNet (reverseNet h),appendNet h⟩

def classCount (U A : Patch) := (U.image (classOfNet A)).card
def benefit (U A : Patch) := -(classCount U A : ℝ)

theorem classMerge (h : A ⊆ B) (U : Patch) :
    classCount U B = ((U.image (classOfNet A)).image (mergeInto B)).card := by
  simp [Finset.image_image,Function.comp_def,mergeClass h,classCount]

theorem moreBenefit (U : Patch) : Monotone (benefit U) := by
  intro A B h
  unfold benefit
  apply neg_le_neg
  rw [classMerge h]
  exact_mod_cast Finset.card_image_le

theorem benefitBounds (U A : Patch) : benefit U A ∈ Icc (-(U.card:ℝ)) 0 := by
  refine ⟨neg_le_neg ?_,neg_nonpos.mpr (Nat.cast_nonneg _)⟩
  exact Nat.cast_le.mpr Finset.card_image_le

theorem mergeGain (h : A ⊆ B) (a : x ∈ U) (b : y ∈ U)
    (r : ¬ Net .right A x y) (t : Net .right B x y) :
    1 ≤ benefit U B - benefit U A := by
  have j : classCount U B < classCount U A := by
    rw [classMerge h,classCount]
    refine lt_of_le_of_ne Finset.card_image_le fun eq => ?_
    have i := Finset.card_image_iff.mp eq
    exact r (classIff.mp (i (Finset.mem_image_of_mem _ a) (Finset.mem_image_of_mem _ b)
      (by rw [mergeClass h,mergeClass h];exact classIff.mpr t)))
  have u : (classCount U B : ℝ) + 1 ≤ classCount U A := by exact_mod_cast j
  unfold benefit
  linarith

def fringe (n : ℕ) := squareV (n+1) \ squareV n

theorem sqSize (m : ℕ) : (squareV m).card = (2*m+1)^2 := by
  rw [squareV,Finset.card_product,Int.card_Icc,pow_two]
  congr 1 <;> omega

theorem fringeSize (n : ℕ) : (fringe n).card = 8*(n+1) := by
  rw [fringe,Finset.card_sdiff_of_subset (sqGrow (Nat.le_succ _)),sqSize,sqSize]
  apply Nat.sub_eq_of_eq_add
  simp only [Nat.succ_eq_add_one]
  ring

theorem hitFringe (m : x ∈ squareV n) (h : farNet .right (squareV n) x A) :
    ∃ z ∈ fringe n, Net .right (A ∩ squareE (n+1)) x z := by
  obtain ⟨z,b,t⟩ := (localFar sqInc).mpr h
  have w : z ∈ squareV (n+1) := by
    apply netStays (sqGrow (Nat.le_succ _) m) (s:=.right) (A:=A)
    rw [sqInternal];exact t
  exact ⟨z,Finset.mem_sdiff.mpr ⟨w,b⟩,t⟩

end
end TurmiteLean.Redraw.Probability.Bias
