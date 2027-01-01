import Locks.Atoms
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open scoped Topology
variable {v : Word}

def few (x : Mask) (k : ℕ) (z : Mask) : ℝ := if x ⊆ z ∧ z.card ≤ x.card+k then 1 else 0

theorem few01 (x : Mask) (k : ℕ) : UnitF (few x k) := by
  intro y
  unfold few
  split <;> simp

theorem thin (V : Both v) {T : Stat} (h : Fair v T) (I : flat V T) (x : Mask) (k : ℕ) :
    T (few x k) = 0 := by
  induction k generalizing x with
  | zero =>
    have L : T (few x 0) ≤ point T x := by
      apply le_ciInf
      intro D
      have a := h.2 ℕ ∅ (fun _ => cp x D) (fun _ => 0) (few x 0) (cp x D) 1 1
        (fun _ => cp01 _ _) (few01 _ _) (cp01 _ _)
      simp only [Finset.sum_empty,zero_add,one_mul] at a
      apply a
      intro y _
      unfold few
      split
      next u =>
        have e := Finset.eq_of_subset_of_card_le u.1 u.2
        subst y
        simp [cp,near]
      · exact (cp01 _ _ _).1
    exact le_antisymm (L.trans (vanish V h I x).le) (h.1 _ (few01 _ _)).1
  | succ k ih =>
    have L : T (few x (k+1)) ≤ point T x := by
      apply le_ciInf
      intro D
      let s := D \ x
      let f := fun d => few (insert d x) k
      have a := h.2 (Cell × Rotor) s f (fun _ => -1) (few x (k+1)) (cp x D) 1 1
        (fun _ => few01 _ _) (few01 _ _) (cp01 _ _)
      simp only [f,ih,mul_zero,Finset.sum_const_zero,zero_add,one_mul] at a
      apply a
      intro y _
      have base := (cp01 x D y).1
      simp only [neg_one_mul,Finset.sum_neg_distrib]
      have b : 0 ≤ ∑ d ∈ s, f d y := Finset.sum_nonneg (fun _ _ => (few01 _ _ _).1)
      change -(∑ d ∈ s, f d y) + few x (k+1) y ≤ _
      by_cases g : x ⊆ y ∧ y.card ≤ x.card+(k+1)
      · by_cases c : y ∈ near x D
        · have e : cp x D y = 1 := by simp [cp,c]
          linarith [(few01 x (k+1) y).2]
        have ex : ∃ d ∈ s, d ∈ y := by
          by_contra no
          exact c fun d i => ⟨fun t => by
            by_contra miss
            exact no ⟨d,Finset.mem_sdiff.mpr ⟨i,miss⟩,t⟩, fun t => g.1 t⟩
        obtain ⟨d,i,t⟩ := ex
        have le : f d y ≤ ∑ d ∈ s, f d y :=
          Finset.single_le_sum (f := fun d => f d y) (fun _ _ => (few01 _ _ _).1) i
        have e : f d y = 1 := by
          unfold f few
          rw [ite_eq_left]
          exact ⟨Finset.insert_subset t g.1,by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i).2];omega⟩
        linarith [(few01 x (k+1) y).2]
      · rw [show few x (k+1) y = 0 from ite_eq_right g]
        linarith
    exact le_antisymm (L.trans (vanish V h I x).le) (h.1 _ (few01 _ _)).1

theorem disappear (V : Both v) (A : ℕ → Stat)
    (a : ∀ᶠ n in atTop, Fair v (A n))
    (b : ∀ x D, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      A n (P V (cp x D)) ≤ A n (cp x D) + ε)
    (k : ℕ) : Tendsto (fun n => A n (few ∅ k)) atTop (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U u
  obtain ⟨T,h,L⟩ := limitFair a U u
  have t : flat V T := by
    intro x D
    by_contra! bad
    let ε := (T (P V (cp x D)) - T (cp x D))/2
    have e := le_of_tendsto_of_tendsto (L _ (upP V (cp01 x D))) ((L _ (cp01 x D)).add_const ε)
      ((b x D ε (by unfold ε;linarith)).filter_mono u)
    unfold ε at e
    linarith
  simpa only [thin V h t] using L _ (few01 ∅ k)

end
end TurmiteLean.Redraw.Probability.Locks
