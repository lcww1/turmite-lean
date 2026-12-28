import Detour
/-! Exact integer form of the observed test, and sound retirement of a cut
on a finite evidence interval. The infinite hypothesis remains open. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window Filter Asymptotics
open scoped Classical
def Sharp (d t : ℕ) := 17 * visible (d+1) t ≤ 2 * crossesRing d t

theorem sharp_step {d t : ℕ} (p : Sharp d t) :
    930 * C (d+1) t ≤ 913 * C d t + 2380 := by
  unfold Sharp at p
  have z := from_board (d+1) t
  rw [snapshot_eq] at z
  have h := local_time d t
  have u := I_le (d+1) t
  have v := split_C d t
  omega

theorem stopped {s t T d : ℕ} (a : s ≤ t) (b : t ≤ T)
    (h : 17 * (faces 0 T).card ≤ 2 * crossesRing d s) : Sharp d t := by
  have v : crossesRing d s ≤ crossesRing d t := by
    unfold crossesRing
    apply Finset.sum_le_sum
    intro z _
    unfold turnsOf
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono a))
  have k : faces (d+1) t ⊆ faces 0 T := by
    apply Finset.image_mono
    intro z hz
    obtain ⟨e,m⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_,by omega⟩
    exact Finset.image_mono (fun i => (w i).p) (Finset.range_mono b) e
  have l : visible (d+1) t ≤ (faces 0 T).card :=
    (Finset.card_filter_le _ _).trans (Finset.card_le_card k)
  unfold Sharp
  omega

theorem sharp_enough (p : ∀ t, First t → ∀ d < R t, Sharp d t) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  apply Colours.return_iff.mp
  refine ⟨1,0,fun t ht => ?_⟩
  have v : ∀ d < R t, visible (d+1) t ≤ crossesRing d t := by
    intro d hd
    have := p t ht d hd
    unfold Sharp at this
    omega
  rw [Colours.full v];omega

end TurmiteLean.Highways.PhaseOne.Returns
