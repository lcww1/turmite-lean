import Paired.Returns

/-! A uniformly locked start. Each individual lap has bounded support.
The bound may grow with the index. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Paired
open TurmiteLean.EvenDilation TurmiteLean.Highways Ports
noncomputable section
open Classical

variable {v : Word} (V : Both v) {a t n : ℕ}

theorem reach (ha : a < size v) (y : Fields) (t : ℕ) :
    (state V a y t).pos.1.1.natAbs + (state V a y t).pos.1.2.natAbs ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [(stable V a ha y t).1]
    simp only [next]
    generalize Parity.turn _ _ = d
    cases d <;> simp only [neighbour] <;> omega

/-- No step can have changed a cell outside this deterministic box,
even allowing for the stamping of its reflection. -/
theorem outside_box (ha : a < size v) (y : Fields) (t : ℕ) (c : Cell)
    (far : t < c.1.natAbs ∨ t < c.2.natAbs) :
    (state V a y t).opening c = a ∧ (state V a y t).hits c = 0 := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    let s := state V a y t
    let x := (scan V a).read y
    let d := byTurn V (x (count V a x t))
    have dist : s.pos.1.1.natAbs + s.pos.1.2.natAbs ≤ t := reach V ha y t
    have neq : c ≠ s.pos.1 := by intro h; rw [h] at far; omega
    have no : ¬pairAt s.pos.1 c := by
      rintro (h|h)
      · exact neq h
      · rw [h] at far; simp only [mirror] at far; omega
    have old : s.opening c = a ∧ s.hits c = 0 := ih (by omega)
    have same : (prepare d s).opening c = a ∧ (prepare d s).hits c = 0 ∧
        (prepare d s).pos = s.pos := by
      unfold prepare
      split <;> simp only [patch,ite_eq_right no,old.1,old.2,and_self]
    have e : (moved v (prepare d s)).opening c = a ∧ (moved v (prepare d s)).hits c = 0 := by
      simp only [moved,same.1,same.2.1,same.2.2,ite_eq_right neq,Nat.add_zero,and_self]
    change (finish v (moved v (prepare d s))).opening c = a ∧
      (finish v (moved v (prepare d s))).hits c = 0
    unfold finish
    split
    · simp only [beginLap,visible,e.1,e.2,Nat.add_zero,Nat.mod_eq_of_lt ha,and_self]
    · exact e

theorem frozen (ha : a < size v) (y : Fields)
    (A : Lap (poses V a ((scan V a).read y)) t n) : Closed (view V a y t) n := by
  have track (k : ℕ) (le : k ≤ n) :
      (state V a y (t+k)).pos = follow (view V a y t) home k ∧
      (k < n → view V a y (t+k) = view V a y t) := by
    induction k with
    | zero => exact ⟨A.start,fun _ => rfl⟩
    | succ k ih =>
      have h := ih (by omega)
      have st := stable V a ha y (t+k)
      exact ⟨by rw [Nat.add_succ,st.1,h.1,h.2 (by omega),follow],
        fun lt => (st.2 (A.first (k+1) (by omega) lt)).trans (h.2 (by omega))⟩
  exact ⟨A.pos,(track n le_rfl).1.symm.trans A.back,
    fun i hi lt e => A.first i hi lt ((track i lt.le).1.trans e)⟩

def cap (B : ℕ) := 4 + (box (B+1)).length

/-- A point farther out would be on a four-cycle. Otherwise count the
different proper poses of the closed orbit in a finite box. -/
theorem box_bound {r : Cell → Rotor} {B : ℕ} {z : Rotor} (C : Closed r n)
    (outside : ∀ c : Cell, B < c.1.natAbs ∨ B < c.2.natAbs → r c = z) :
    n ≤ cap B := by
  unfold cap
  by_cases short : n ≤ 4
  · omega
  have inside (i : ℕ) : follow r home i ∈ box (B+1) := by
    by_contra no
    have far : B+1 < (follow r home i).1.1.natAbs ∨ B+1 < (follow r home i).1.2.natAbs := by
      by_contra h
      exact no (mem_box (by omega) (by omega))
    have loop := small_loop r z (follow r home i) (fun c h k => outside c (by omega))
    rw [← follow_add] at loop
    exact C.least 4 (by decide) (by omega) (follow_cancel r home i 4 loop.symm)
  have nd : ((List.range n).map (follow r home)).Nodup := List.Nodup.map_on
    (fun i hi j hj => C.distinct (List.mem_range.mp hi) (List.mem_range.mp hj)) List.nodup_range
  have bound := nd.length_le_of_subset (l₂ := box (B+1)) (by
    intro q h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact inside i)
  simp only [List.length_range,List.length_map] at bound
  omega

theorem locked_step (ha : a < size v) (locked : tag v a ≠ none) (y : Fields)
    {B : ℕ} (le : t ≤ B) (A : Lap (poses V a ((scan V a).read y)) t n) :
    n ≤ cap B := by
  obtain ⟨z,hz⟩ : ∃ z, tag v a = some z := by
    cases e : tag v a with
    | none => exact (locked e).elim
    | some z => exact ⟨z,rfl⟩
  apply box_bound (z := z) (frozen V ha y A)
  have G : Good v (state V a y t) := walk_good _ ha _
  have zero := home_reset G A.start
  intro c far
  have virgin' : virgin (state V a y t) c := by simp [virgin,zero]
  have e := (outside_box V ha y t c (by omega)).1
  rw [view,plan,ite_eq_left virgin',e,hz]
  rfl

/-- Bound k laps ahead from any home time at most B. -/
def horizon (B : ℕ) : ℕ → ℕ
  | 0 => cap B
  | k+1 => horizon (B+cap B) k

theorem locked_exact (ha : a < size v) (locked : tag v a ≠ none) (y : Fields)
    {B : ℕ} (le : t ≤ B) (h : poses V a ((scan V a).read y) t = home) (k : ℕ) :
    ∃ n, n ≤ horizon B k ∧ Exact (drop t (poses V a ((scan V a).read y))) k n := by
  have R := recurrent_fields V a ha y (fun e => (locked e).elim)
  induction k generalizing B t with
  | zero =>
    obtain ⟨n,A⟩ := next_lap R h
    exact ⟨n,locked_step V ha locked y le A,A.exact⟩
  | succ k ih =>
    obtain ⟨n,A⟩ := next_lap R h
    obtain ⟨m,l,E⟩ := ih (Nat.add_le_add le (locked_step V ha locked y le A)) A.back
    exact ⟨m,l,fun b => (A.skip k b).trans (E b)⟩

theorem locked_tail (ha : a < size v) (locked : tag v a ≠ none) (k b : ℕ)
    (le : horizon 0 k ≤ b) : physicalLaw V a (Gap k b) = 0 := by
  rw [physical_eq V ha,law,← (scan V a).deferred v,
    Measure.map_map (poses_measurable V a) (scan V a).read_meas,
    Measure.map_apply ((poses_measurable V a).comp (scan V a).read_meas) (gap_meas k b)]
  refine measure_mono_null (t := ∅) ?_ (measure_empty)
  intro y h
  obtain ⟨n,l,E⟩ := locked_exact V ha locked y (le_refl 0) rfl k
  rw [drop_zero] at E
  exact ((not_lt_of_ge (l.trans le)) ((E b).mp h)).elim

/-- At a locked start each individual duration has bounded support
and finite mean, including for a balanced word. -/
theorem locked_finite (ha : a < size v) (locked : tag v a ≠ none) (k : ℕ) :
    (∀ᵐ p ∂physicalLaw V a, duration k p ≤ (horizon 0 k : ℝ≥0∞)) ∧
      (∫⁻ p, duration k p ∂physicalLaw V a) < ∞ := by
  constructor
  · have no := measure_eq_zero_iff_ae_notMem.mp (locked_tail V ha locked k _ le_rfl)
    filter_upwards [start_ae V ha,recurrence V a ha,no] with p h R q
    obtain ⟨n,_,E⟩ := exact_of_return R h k
    rw [drop_zero] at E
    have le : n ≤ horizon 0 k := le_of_not_gt fun lt => q ((E _).mpr lt)
    rw [E.value]
    exact_mod_cast le
  · rw [expectation,tsum_eq_sum (s := Finset.range (horizon 0 k))
      (fun b hb => locked_tail V ha locked k b (le_of_not_gt (mt Finset.mem_range.mpr hb)))]
    rw [physical_eq V ha]
    exact ENNReal.sum_lt_top.mpr fun _ _ => (measure_ne_top _ _).lt_top

end
end TurmiteLean.Redraw.Probability.Paired
