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

def trapped (s : Rotor) (S U A : Patch) := bit (∀ x ∈ S, ¬ farNet s U x A)
def failure (s : Rotor) (p : ℝ) (S U : Patch) :=
  av p (incident s U) (trapped s S U)

theorem trapLocal (r : incident s U ⊆ E) (S A : Patch) :
    trapped s S U (A ∩ E) = trapped s S U A := by
  simp only [trapped,localFar r]

theorem trapLaw (p : ℝ) (S : Patch) (h : incident s U ⊆ E) :
    av p E (trapped s S U) = failure s p S U :=
  avIgnore p h _ (trapLocal (Finset.Subset.refl _) S)

theorem failureRange (hp : p ∈ Icc (0:ℝ) 1) (s : Rotor) (S U : Patch) :
    failure s p S U ∈ Icc (0:ℝ) 1 :=
  ⟨avPos hp fun _ => (bitRange _).1,avUnit hp fun _ => (bitRange _).2⟩

theorem trapGrow (h : T ⊆ U) : trapped s S T A ≤ trapped s S U A :=
  bitLe fun b x m a => b x m (farShrink h a)

theorem trapAnti (s : Rotor) (S U : Patch) : Antitone (trapped s S U) :=
  fun _ _ sub => bitLe fun a x m y => a x m (farGrow sub y)

theorem failureGrow (hp : p ∈ Icc (0:ℝ) 1) (h : T ⊆ U) :
    failure s p S T ≤ failure s p S U := by
  rw [← trapLaw p S (nearGrow h)]
  exact avMono hp fun _ _ => trapGrow h

theorem warpFail (s : Rotor) (p : ℝ) (r : Warp s s) (S U : Patch) :
    failure s p (S.image r.pt) (U.image r.pt) = failure s p S U := by
  rw [failure,(warpNear r U).1,avMap,failure]
  exact avEq p fun A _ => by simp only [trapped,Finset.forall_mem_image,warpFar]

theorem shiftFail (s : Rotor) (p : ℝ) (r : Warp s s) (S U : Patch) :
    failure s p (S.image r.pt) U = failure s p S (U.image r.pt.symm) := by
  simpa [Finset.image_image,Function.comp_def] using warpFail s p r S (U.image r.pt.symm)

def moveBy (s : Rotor) (n : ℕ) : Warp s s where
  pt := Equiv.addRight ((2*(n:ℤ),0) : Cell)
  tileMap := Equiv.addRight ((2*(n:ℤ),0) : Cell)
  edge := by
    intro c a b
    have h : rising s (c + ((2*(n:ℤ),0) : Cell)) ↔ rising s c := by
      simp only [rising,Prod.fst_add,Prod.snd_add];omega
    simp only [link,Equiv.coe_addRight,lo,hi,h]
    split <;> simp [Prod.ext_iff] <;> omega

theorem separateCopies (s : Rotor) (E : Patch) :
    ∃ r : Warp s s, Disjoint E (E.image r.tileMap) := by
  obtain ⟨n,h⟩ := boxBound E 0
  refine ⟨moveBy s (n+1),Finset.disjoint_left.mpr ?_⟩
  intro x a b
  obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp b
  have t := h _ a
  have u := h y m
  simp [taxicab,moveBy] at t u
  omega

theorem trapPair (hp : p ∈ Icc (0:ℝ) 1) {D V : Patch}
    (a : T ⊆ U) (b : V ⊆ U) (d : Disjoint (incident s T) (incident s V)) :
    failure s p (S ∪ D) U ≤ failure s p S T * failure s p D V +
      (failure s p S U - failure s p S T) + (failure s p D U - failure s p D V) := by
  let E := incident s U
  have i := nearGrow (s:=s) a
  have j := nearGrow (s:=s) b
  rw [← trapLaw p S i,← trapLaw p D j,
    ← avTwo p i j d _ _ (trapLocal (Finset.Subset.refl _) S)
      (trapLocal (Finset.Subset.refl _) D)]
  · unfold failure
    rw [← avSub,← avSub,← avAdd,← avAdd]
    refine avMono hp fun A _ => ?_
    have x := trapGrow (s:=s) (S:=S) (A:=A) a
    have y := trapGrow (s:=s) (S:=D) (A:=A) b
    have z : trapped s (S ∪ D) U A = trapped s S U A * trapped s D U A := by
      simp only [trapped,Finset.forall_mem_union,bitMul]
    rw [z]
    have n : trapped s D U A ≤ 1 := (bitRange _).2
    have l : trapped s S T A ≤ 1 := (bitRange _).2
    nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr n),
      mul_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr l)]

end
end TurmiteLean.Redraw.Probability.Bias
