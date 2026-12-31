import MirrorProbability.Caps

/-! A stationary matching between opposite parities cannot leave an
unmatched set of just one parity. No mixing or moment assumption is needed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical

namespace Strip

theorem arc_parity {x : Tiles} {i j : ℤ} (a : Arc x i j) : i%2 ≠ j%2 := by
  have b : Arc (shift i x) 0 (j-i) := (arc_move _ _ _ _).mpr (by simpa using a)
  obtain ⟨n,t⟩ := b
  have pr := t.proper proper_home
  simp [Proper,exitPort] at pr
  omega

def marked (x : Tiles) (i : ℤ) := ∃ k : ℤ, k%2 = i%2 ∧ Esc x k

theorem marked_meas (i : ℤ) : MeasurableSet {x | marked x i} := by
  simp only [marked,Set.ofPred_exists,Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.inter
  · by_cases h : k%2 = i%2 <;> simp [h]
  · exact esc_meas _

theorem marked_move (x : Tiles) (i j : ℤ) :
    marked (shift j x) i ↔ marked x (i+j) := by
  constructor
  · rintro ⟨k,e,a⟩
    exact ⟨k+j,by omega,(esc_move _ _ _).mp a⟩
  · rintro ⟨k,e,a⟩
    exact ⟨k-j,by omega,(esc_move _ _ _).mpr (by simpa using a)⟩

/-- Send one unit along every finite arc whose target has the parity of
an escape. Almost surely all sources of opposite parity are matched.
Stationarity forces full reception on the marked parity as well. -/
theorem no_escape {v : Word} (V : Both v) : ∀ᵐ x ∂mix v, ¬ Esc x 0 := by
  let E := fun i j : ℤ => {x | Arc x i j ∧ marked x j}
  have m (i j : ℤ) : MeasurableSet (E i j) := (arc_meas i j).inter (marked_meas j)
  have cov (x : Tiles) (i j k : ℤ) : shift k x ∈ E i j ↔ x ∈ E (i+k) (j+k) := by
    simp only [E,mem_ofPred_eq,arc_move,marked_move]
  have inj (x : Tiles) (i j : ℤ) (a : x ∈ E i 0) (b : x ∈ E j 0) : i = j :=
    Arc.unique (Arc.symm a.1) (Arc.symm b.1)
  let A := {x | marked x 0}
  let B := ⋃ i, E i 0
  have sub : B ⊆ A := by
    intro x hx
    obtain ⟨i,h⟩ := mem_iUnion.mp hx
    exact h.2
  have le : mix v A ≤ mix v B := by
    rw [← (shift_mp v 1).measure_preimage (marked_meas 0).nullMeasurableSet]
    refine le_trans (measure_mono_ae ?_) (flow v E m cov inj)
    filter_upwards [one_parity V] with x hx h
    obtain ⟨k,hk,ek⟩ := (marked_move x 0 1).mp h
    have done : ¬Esc x 0 := fun a => (show (0:ℤ)%2 ≠ k%2 by omega) (hx _ _ a ek)
    obtain ⟨j,p⟩ := not_not.mp done
    have odd := arc_parity p
    exact mem_iUnion.mpr ⟨j,p,k,by omega,ek⟩
  filter_upwards [saturation sub (MeasurableSet.iUnion fun i => m i 0) le] with x hx a
  obtain ⟨i,b⟩ := mem_iUnion.mp (hx ⟨0,rfl,a⟩)
  exact a ⟨i,Arc.symm b.1⟩

/-- All ports for each checkerboard phase have finite partners. -/
theorem half_plane {v : Word} (V : Both v) (b : Bool) :
    ∀ᵐ r ∂plane v, ∀ i, ∃ j, Arc (paint b r) i j := by
  have every : ∀ᵐ x ∂mix v, ∀ i, ∃ j, Arc x i j := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(shift_mp v i).quasiMeasurePreserving.ae (no_escape V)] with x hx
    by_contra h
    exact hx ((esc_move x 0 i).mpr (by simpa [Esc] using h))
  apply ae_of_ae_map (paint_meas b).aemeasurable
    (p := fun x => ∀ i, ∃ j, Arc x i j)
  rcases ae_add_measure_iff.mp every with ⟨h,g⟩
  cases b
  · exact h
  · exact g

/-- Simultaneous in all ports and all finite changes of the original turns. -/
theorem edited_half_plane {v : Word} (V : Both v) :
    ∀ᵐ r ∂plane v, Robust (fun y => ∀ i, ∃ j, Arc (directed y) i j) r :=
  robust_plane V (half_plane V false)

end Strip

end
end TurmiteLean.Redraw.Probability.Ports
