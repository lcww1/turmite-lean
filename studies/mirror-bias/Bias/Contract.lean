import Bias.Reached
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

theorem gatewayExit (m : x ∈ S) (n : y ∉ S) (t : component s S x A = T)
    (b : Net s A x y) :
    ∃ c ∈ incident s S, gateways s S T c ∧ Net s (A \ incident s T) (otherBank s S c) y := by
  subst T
  obtain ⟨c,o,u,g,w,i,l,a⟩ := lastOutside b (compHas m)
    (fun j => n (compSub _ _ _ _ j))
  obtain ⟨j,k⟩ := Finset.mem_filter.mp g
  have r : w ∉ S := fun wS => i (Finset.mem_filter.mpr ⟨wS,
    .step k (Finset.mem_inter.mpr ⟨o,(inLink l).mpr ⟨j,wS⟩⟩) l⟩)
  exact ⟨c,(nearLink l).mpr (.inl j),⟨u,g,w,r,l⟩,by rw [farEnd j r l];exact a⟩

theorem partCost (hp : p ∈ Icc (0:ℝ) 1) (h : incident s S ⊆ E) (m : x ∈ S)
    (n : y ∉ S) (sub : T ⊆ S) {b : ℝ}
    (r : ∀ c ∈ incident s S, av p E (connect s (otherBank s S c) y) ≤ b) :
    av p E (fun A => bit (component s S x A = T) * connect s x y A) ≤
    av p E (fun A => bit (component s S x A = T) * outlets s S x (A ∩ internal s S)) * b := by
  let G := fun A => bit (component s S x A = T)
  let H := fun c A => bit (gateways s S T c) * (G A * connect s (otherBank s S c) y (A \ incident s T))
  let D := fun c => bit (gateways s S T c)
  have u : av p E (fun A => G A * outlets s S x (A ∩ internal s S)) =
      (∑ c ∈ incident s S, D c) * av p E G := by
    rw [← avMul]
    apply avEq
    intro A _
    by_cases e : component s S x A = T
    · rw [countDoors m,e,mul_comm]
    · simp [G,bit,e]
  rw [u]
  refine le_trans (b:=av p E (fun A => ∑ c ∈ incident s S, H c A)) ?_ ?_
  · apply avMono hp
    intro A _
    have nn (c) (_ : c ∈ incident s S) : 0 ≤ H c A :=
      mul_nonneg (bitRange _).1 (mul_nonneg (bitRange _).1 (bitRange _).1)
    rw [connect,← bitMul]
    unfold bit
    split
    · rename_i a
      obtain ⟨c,d,f,j⟩ := gatewayExit m n a.1 a.2
      exact le_trans (by simp [H,G,bit,connect,f,j,a.1] : (1:ℝ) ≤ H c A)
        (Finset.single_le_sum nn d)
    · exact Finset.sum_nonneg nn
  · rw [avSum p E _ H,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun c d => ?_
    dsimp only [H,D]
    rw [avMul,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((avAvoid hp h m sub _).trans ?_) (bitRange _).1
    exact mul_le_mul_of_nonneg_left (r c d) (avPos hp fun _ => (bitRange _).1)

theorem contraction (hp : p ∈ Icc (0:ℝ) 1) (h : incident s S ⊆ E) (m : x ∈ S)
    (n : y ∉ S) {b : ℝ} (r : ∀ c ∈ incident s S, av p E (connect s (otherBank s S c) y) ≤ b) :
    av p E (connect s x y) ≤ toll s p S x * b := by
  rw [toll,← avProject p (nearOfIn.trans h),← avGroup p E S _ (compSub s S x) (connect s x y),
    ← avGroup p E S _ (compSub s S x) (fun A => outlets s S x (A ∩ internal s S)),Finset.sum_mul]
  exact Finset.sum_le_sum fun _ a => partCost hp h m n (Finset.mem_powerset.mp a) r

end
end TurmiteLean.Redraw.Probability.Bias
