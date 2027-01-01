import Phase.Transfer
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}

/-- On a circuit event P, one mirror interval has more incoming ports X
    than possible local exits Y. A trace outside Y witnesses J. -/
def pocket (I : Finset ℤ) (P : EventP) (J : ℤ → EventP) (E : Patch) :=
  ∀ A ⊆ E, P A → ∃ X ⊆ I, ∃ Y : Finset ℤ, Y.card < X.card ∧
    ∃ f : ℤ → ℤ, Set.InjOn f X ∧ ∀ i ∈ X, f i ∉ Y → J i A

theorem throughPort {I : Finset ℤ} {P : EventP} {J : ℤ → EventP} (h : pocket I P J E)
    (a : A ⊆ E) (m : P A) : ∃ i ∈ I, J i A := by
  obtain ⟨X,b,Y,c,f,k,d⟩ := h A a m
  by_contra! g
  have sub : X.image f ⊆ Y := by
    intro y r
    obtain ⟨i,t,rfl⟩ := Finset.mem_image.mp r
    exact Classical.byContradiction fun l => g i (b t) (d i t l)
  exact c.not_ge ((Finset.card_image_of_injOn k).symm.le.trans (Finset.card_le_card sub))

theorem pocketBound {I : Finset ℤ} {P : EventP} {J : ℤ → EventP} (hp : p ∈ Icc (0:ℝ) 1)
    (h : pocket I P J E) (u : ∀ i ∈ I, prob p E (J i) ≤ t)
    (d : (E.card:ℝ)*(2*p-1)^2 ≤ 1/2) :
    prob (1/2) E P ^ 2 / 2 ≤ I.card * t := by
  refine (stableTransfer hp P E d).trans ?_
  let F := fun i A => Bias.bit (J i A)
  calc
    prob p E P ≤ av p E (fun A => ∑ i ∈ I, F i A) := by
      apply avMono hp
      intro A a
      have z (i) (_ : i ∈ I) : 0 ≤ F i A := (bitRange _).1
      by_cases m : P A
      · obtain ⟨i,b,r⟩ := throughPort h a m
        exact (bitLe (fun _ => r)).trans (Finset.single_le_sum z b)
      · rw [Bias.bit,ite_eq_right m]; exact Finset.sum_nonneg z
    _ ≤ _ := by
      rw [avSum p E I F]
      simpa [F,prob] using Finset.sum_le_sum u

end
end TurmiteLean.Redraw.Probability.Phase
