import MirrorProbability.Crossings

/-! A stationary transport with at most one source per destination.
Reversal bounds the total measure of visits. A second transport saturates
every escaping port one row up. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical

namespace Strip

theorem flow (v : Word) (E : ℤ → ℤ → Set Tiles)
    (meas : ∀ i j, MeasurableSet (E i j))
    (cov : ∀ x i j k, shift k x ∈ E i j ↔ x ∈ E (i+k) (j+k))
    (inj : ∀ x i t, x ∈ E i 0 → x ∈ E t 0 → i = t) :
    mix v (⋃ j, E 0 j) ≤ mix v (⋃ i, E i 0) := by
  have dis : Pairwise (Function.onFun Disjoint (fun i => E i 0)) := by
    intro i t ne
    exact Set.disjoint_left.mpr fun x a b => ne (inj x i t a b)
  have tr (j : ℤ) : mix v (E 0 j) = mix v (E (-j) 0) := by
    have e : (shift (-j)) ⁻¹' E 0 j = E (-j) 0 := by
      ext x
      simp only [mem_preimage,cov,zero_add,add_neg_cancel]
    rw [← e,(shift_mp v _).measure_preimage (meas _ _).nullMeasurableSet]
  rw [measure_iUnion dis (fun i => meas i 0)]
  refine (measure_iUnion_le (E 0)).trans ?_
  simp only [tr]
  exact ((Equiv.neg ℤ).tsum_eq (fun i => mix v (E i 0))).le

theorem saturation {v : Word} {A B : Set Tiles} (h : B ⊆ A) (m : MeasurableSet B)
    (le : mix v A ≤ mix v B) : ∀ᵐ x ∂mix v, x ∈ A → x ∈ B := by
  apply ae_le_set.mpr
  rw [measure_sdiff h m.nullMeasurableSet (measure_ne_top _ _)]
  exact tsub_eq_zero_of_le le

/-- Count arrivals at one fixed port, then sum over arrival times. -/
theorem few (v : Word) :
    ∀ᵐ x ∂mix v, ∀ᶠ n in atTop, ¬∃ j, hit x 0 n j := by
  let E := fun n i j => {x | hit x i n j}
  let A := fun n => ⋃ j, E n 0 j
  let B := fun n => ⋃ i, E n i 0
  have b (n : ℕ) : mix v (A n) ≤ mix v (B n) :=
    flow v (E n) (fun i j => path_meas _ _ _)
      (fun x i j k => hit_move x i n j k) (fun _ _ _ h g => (hit_unique h g).2)
  have m (n : ℕ) : MeasurableSet (B n) := MeasurableSet.iUnion fun i => path_meas _ _ _
  have d : Pairwise (Function.onFun Disjoint B) := by
    intro n t ne
    apply Set.disjoint_left.mpr
    intro x a e
    obtain ⟨i,h⟩ := mem_iUnion.mp a
    obtain ⟨j,g⟩ := mem_iUnion.mp e
    exact ne (hit_unique h g).1
  have fin : ∑' n, mix v (A n) ≠ ∞ := by
    have s := ENNReal.tsum_le_tsum b
    rw [← measure_iUnion d m] at s
    exact (s.trans_lt (measure_lt_top _ _)).ne
  filter_upwards [ae_eventually_notMem fin] with x hx
  filter_upwards [hx] with n hn
  rintro ⟨j,a⟩
  exact hn (mem_iUnion.mpr ⟨j,a⟩)

/-- Every level-one escape at column zero is reached from below. -/
theorem onto_zero (v : Word) :
    ∀ᵐ x ∂mix v, Esc (liftRow x) 0 → ∃ i, feeds x i 0 := by
  let E := fun i j => {x | feeds x i j ∧ Esc (liftRow x) j}
  have m (i j : ℤ) : MeasurableSet (E i j) :=
    (feeds_meas i j).inter ((up_mp v).measurable (esc_meas j))
  have cov (x : Tiles) (i j k : ℤ) : shift k x ∈ E i j ↔ x ∈ E (i+k) (j+k) := by
    change (feeds (shift k x) i j ∧ Esc (shift k (liftRow x)) j) ↔ _
    simp only [E,mem_ofPred_eq,feeds,hit_move,esc_move]
  have inj (x : Tiles) (i t : ℤ) (h : x ∈ E i 0) (g : x ∈ E t 0) : i = t := by
    obtain ⟨n,a⟩ := h.1
    obtain ⟨l,b⟩ := g.1
    exact (hit_unique a b).2
  let A := {x | Esc (liftRow x) 0}
  let B := ⋃ i, E i 0
  have sub : B ⊆ A := by
    intro x h
    obtain ⟨i,b⟩ := mem_iUnion.mp h
    exact b.2
  have same : mix v A = mix v {x | Esc x 0} :=
    (up_mp v).measure_preimage (esc_meas 0).nullMeasurableSet
  have le : mix v A ≤ mix v B := by
    rw [same]
    refine le_trans (measure_mono_ae ?_) (flow v E m cov inj)
    filter_upwards [few v] with x hx e
    exact mem_iUnion.mpr (last_cross e hx)
  filter_upwards [saturation sub (MeasurableSet.iUnion fun i => m i 0) le] with x hx e
  obtain ⟨i,b⟩ := mem_iUnion.mp (hx e)
  exact ⟨i,b.1⟩

theorem onto (v : Word) :
    ∀ᵐ x ∂mix v, ∀ j, Esc (liftRow x) j → ∃ i, feeds x i j := by
  apply ae_all_iff.mpr
  intro j
  filter_upwards [(shift_mp v j).quasiMeasurePreserving.ae (onto_zero v)] with x hx e
  have s : Esc (shift j (liftRow x)) 0 := (esc_move _ _ _).mpr (by simpa using e)
  obtain ⟨i,n,a⟩ := hx s
  exact ⟨i+j,n,by simpa using (hit_move x i n 0 j).mp a⟩

end Strip

end
end TurmiteLean.Redraw.Probability.Ports
