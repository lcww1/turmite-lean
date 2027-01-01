import Bias.Subcritical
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


theorem spanMeas : Measurable spanOf := by
  let P (g : Tiles) := ∃ n, Ended g n
  have u (n : ℕ) : MeasurableSet {g | Ended g n} := by
    apply byMasks
    intro g h
    obtain ⟨d,m,a⟩ := sameArc h .right
    exact ⟨d,m,fun f t => (a f t).1⟩
  have p : MeasurableSet {g | P g} := by
    simp only [P,Set.ofPred_exists]
    exact MeasurableSet.iUnion u
  apply measurable_to_countable'
  intro n
  have eq : spanOf ⁻¹' {n} = {g | Ended g n} ∪ (if n = 0 then {g | P g}ᶜ else ∅) := by
    ext g
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_ofPred_eq]
    constructor
    · intro e
      by_cases h : P g
      · obtain ⟨k,t⟩ := h
        rw [spanEq t] at e
        exact .inl (e ▸ t)
      · rw [spanOf,dite_eq_right h] at e
        exact .inr (by simp [e.symm,h])
    · rintro (t|t)
      · exact spanEq t
      · split at t
        · rename_i a
          have k : ¬P g := t
          rw [spanOf,dite_eq_right k,a]
        · contradiction
  rw [eq]
  apply (u _).union
  split
  · exact p.compl
  · exact MeasurableSet.empty

theorem poseCode (s : Rotor) (a b : Position)
    (h : (Percolation.corner s a,a.2) = (Percolation.corner s b,b.2)) : a = b := by
  rcases a with ⟨⟨x,y⟩,d⟩
  rcases b with ⟨⟨u,w⟩,e⟩
  obtain ⟨p,rfl⟩ := Prod.mk.inj h
  cases s <;> cases d <;> simp [Percolation.corner] at p ⊢ <;> exact p

theorem spanSize (s : Rotor) (f : Tiles) : spanOf f ≤ 4*(arcCorners s f).card := by
  by_cases h : ∃ n, Ended f n
  · obtain ⟨n,b⟩ := h
    let D : Finset Side := {.north,.east,.south,.west}
    let F := fun i => (Percolation.corner s (path f i),(path f i).2)
    have m : (Finset.range n).image F ⊆ arcCorners s f ×ˢ D := by
      intro u a
      obtain ⟨i,l,rfl⟩ := Finset.mem_image.mp a
      apply Finset.mem_product.mpr
      refine ⟨arcMem s (by rw [spanEq b];exact (Finset.mem_range.mp l).le),?_⟩
      change (path f i).2 ∈ D
      cases (path f i).2 <;> simp [D]
    have q : Set.InjOn F (Finset.range n) := by
      intro i u j w a
      have g := poseCode s (path f i) (path f j) a
      exact le_antisymm (le_of_not_gt fun c => different b c (Finset.mem_range.mp u).le g.symm)
        (le_of_not_gt fun c => different b c (Finset.mem_range.mp w).le g)
    have k := Finset.card_le_card m
    rw [Finset.card_image_of_injOn q,Finset.card_range, Finset.card_product,
      show D.card = 4 by decide,mul_comm] at k
    rwa [spanEq b]
  · simp [spanOf,h]

/-- Physical moves, including the reflected reverse half of each lap. -/
def elapsed : ℕ → Mask → Weather → ℕ
  | 0,_,_ => 0
  | k+1,x,w => 2*spanOf (board x (w 0)) + elapsed k (advance x (w 0)) (rest w)

theorem elapsedM (k : ℕ) (x : Mask) : Measurable (elapsed k x) := by
  induction k generalizing x with
  | zero => exact measurable_const
  | succ k ih =>
    have m : Measurable (fun p : Mask × Weather => elapsed k p.1 p.2) :=
      measurable_from_prod_countable_right fun y => ih y
    exact (measurable_const.mul (spanMeas.comp ((boardM x).comp (measurable_pi_apply 0)))).add
      (m.comp (((advanceM x).comp (measurable_pi_apply 0)).prodMk
        (Measurable.of_eval fun i => measurable_pi_apply (i+1))))

end
end TurmiteLean.Redraw.Probability.Phase
