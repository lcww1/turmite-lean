import Exposure
/-! A dynamical consequence which is independent of the budget theorem.
At any one fixed cut, even cofinally many successes force arbitrarily many
home departures and previous home trips attaining that cut. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset Filter Asymptotics
open scoped Classical
variable {d i t : ℕ}

/-- Every previously reached face height entails a distinct representative
on each intervening shell. -/
theorem occupied (far : d+1 < R t) : ∃ i < t, d ≤ row i := by
  have a := reach d t
  have e : 0 < H d t := by omega
  unfold H Window.windowTime at e
  obtain ⟨i,m⟩ := card_pos.mp e
  exact ⟨i,mem_range.mp (mem_filter.mp m).1,(mem_filter.mp m).2⟩

theorem used_ring (v : d < row i) : ∃ j < i, ringAt j = d+1 ∧ switch j := by
  have h := cut_high v
  have n : 0 < crossesRing d i := by omega
  rw [← totalSlots] at n
  obtain ⟨j,m⟩ := card_pos.mp n
  exact ⟨j,mem_range.mp (mem_filter.mp m).1,(mem_filter.mp m).2⟩

theorem owner_on (far : d+3 < R t) : 0 < (activations 1 d t).card := by
  obtain ⟨i,l,v⟩ := occupied (d:=d+2) (t:=t) (by omega)
  obtain ⟨j,b,r,g⟩ := used_ring (d:=d+1) (i:=i) (by omega)
  have turned := (phase_at (z:=point j) rfl).mp g
  have a : 3 < pixel t (point j) := by
    have e := tick (point j) j
    rw [ite_eq_left rfl] at e
    have := mono (point j) (show j+1 ≤ t by omega)
    omega
  have k : point j ∈ thirds 0 t := by
    change shell (point j) = d+1+1 at r
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩,by omega⟩,a⟩
  have u : owner (point j) ∈ (leaders 0 t).image owner := by
    rw [cover_leaders];exact mem_image_of_mem owner k
  obtain ⟨z,m,o⟩ := mem_image.mp u
  have c : shell z = d+1+1 := by rw [← owner_eq z,o,owner_eq];exact r
  exact card_pos.mpr ⟨z,in_band.mpr ⟨m,by omega,by omega⟩⟩

theorem radial_lower (d t : ℕ) : R t ≤ d+3+(leaders d t).card := by
  suffices ∀ n d, R t ≤ d+3+n → R t ≤ d+3+(leaders d t).card from
    this (R t) d (by omega)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro d a
    by_cases k : d+3 < R t
    · have := owner_on k
      have := split_faces 1 d t
      have := ih (d+1) (by omega)
      omega
    · omega

theorem previous (d t : ℕ) : (reached d t).card ≤ entries 0 t := by
  have v : reached d t ⊆ range (entries 0 t) := by
    intro h a
    obtain ⟨i,m,rfl⟩ := mem_image.mp a
    exact mem_range.mpr (mem_filter.mp m).2.2
  simpa using card_le_card v

theorem radius_cost (h : Allow 2 d t ∨ Enough d t) :
    R t ≤ d+5+(reached d t).card := by
  have := radial_lower d t
  have := radial_lower (d+1) t
  unfold Allow Enough at h
  omega

theorem unbounded_R : Tendsto R atTop atTop := by
  have l : 0 < Real.log (28/3) := Real.log_pos (by norm_num)
  let c := 1 / Real.log (28/3) / 2
  have pos : 0 < c := by unfold c; positivity
  have h := lower c (by unfold c; exact half_lt_self (by positivity))
  have b := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop pos
  apply tendsto_atTop.2
  intro k
  filter_upwards [h,b.eventually (eventually_ge_atTop (k:ℝ))] with t g v
  exact_mod_cast (le_trans v g)

theorem nonreturn {s : ℕ} (last : ∀ i ≥ s, row i ≠ 0) (d : ℕ) :
    ∀ᶠ t in atTop, ¬ Allow 2 d t ∧ ¬ Enough d t := by
  filter_upwards [unbounded_R.eventually (eventually_gt_atTop (d+5+entries 0 s))]
    with t r
  have bounded : entries 0 t ≤ entries 0 s := by
    by_contra! a
    obtain ⟨i,b,_,e⟩ := separator a
    exact last i b e
  have := previous d t
  have fail : ¬ (Allow 2 d t ∨ Enough d t) := fun h => by
    have := radius_cost h
    omega
  exact not_or.mp fail

theorem returns {d : ℕ} (h : ∃ᶠ t in atTop, Allow 2 d t ∨ Enough d t) :
    ∀ s, ∃ i ≥ s, row i = 0 := by
  intro s
  by_contra! m
  obtain ⟨_,a,k⟩ := (h.and_eventually (nonreturn m d)).exists
  exact not_or.mpr k a

end TurmiteLean.Highways.PhaseOne.Returns.Home
