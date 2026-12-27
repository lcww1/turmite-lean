import TurmiteLean.Highways.PlateauRowZero.GeneralSeparation
import TurmiteLean.Highways.PlateauRowZero.FiveTimetables

/-!
# Separation of the base curve at gap eight

For odd returns `u < v` of the blank LLRR start with equal return data (`BlankReturnDataEq u v`) and first single-pass
offset `ρ`, assume `v = u + ρ + 8` and put `r = u + ρ` and `s = r + 1`. Let `X = (i, 0)` be a return-mask cell, `p` its
horizontal side of label difference one, `q = ⟨X, p⟩`, and `K` the set of half-edges connected to `q` in the tiling at
`u`. We keep `K` fixed as a set of half-edges without assuming it remains a component past `r`.

* `beta_no_H_gap_eight`, `delta_no_H_gap_eight`: under either schedule of `X`, no half-edge of `K` is on `Γ_s`.
* `five_visit_no_H_gap_eight`: the same for every five-visit cell, which follows one of the two schedules.

For the final two conclusions, assume also that `X` is visited five times in `[u, v)`.

* `base_curve_five_timetables_gap_eight`: every half-edge of `K` on `Γ` at `v − 1` has one of the five timetables.
* `first_base_curve_use_gap_eight`: the first lap of `[u, v)` whose origin curve meets `K` is `v − 5` or `v − 3`.

**Route.** Every half-edge of `K` has label difference one, so `K` misses `Γ` on `[u, r]`, no cell of `K` is visited
on `[u, r)`, and `K` is still the component of `q` in the tiling at `r`. The cells exchanged at `r` have a side on `Γ_r`,
and `X` is not visited at `r`. On lap `s` south of `X` is on `Γ_s` and `q` is not, so `general_separation` applies to the
tilings at `r` and `s`. For the first use, all counters of `K` are even at `u`, so `K` can first be met on an even lap
only; the north side of `X` is in `K` and is used at `v − 3` in both schedules.

**Not claimed**: that `v − 5` or `v − 3` is attained, that either schedule is excluded, or that a half-edge of `K` off
`Γ` at `v − 1` has one of the five timetables.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap

/-! ## Definition -/

/-- `t` is the least lap of `[u, v)` whose origin curve meets the component of `q` in the tiling at `u`. -/
def FirstBaseCurveUse (u v : Nat) (q : LatticeHalfEdge) (t : Nat) : Prop :=
  u ≤ t ∧ t < v ∧
  (∃ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z ∧
    OnGamma (lapIter t Parity.blank) z) ∧
  ∀ m : Nat, u ≤ m → m < t → ¬ (∃ z : LatticeHalfEdge,
    (tiling (lapIter u Parity.blank)).CurveConnected q z ∧
    OnGamma (lapIter m Parity.blank) z)

/-! ## The base curve up to the first single pass -/

/-- Every half-edge of the base curve has label difference one. -/
private theorem base_label (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (q : LatticeHalfEdge) (hd : labelDifference u v q = 1) (z : LatticeHalfEdge)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q z) : labelDifference u v z = 1 :=
  ((labelDifference_admissible u v hu hv h).constant_on_connected hz).symm.trans hd

/-- The base curve misses Γ on the laps `u, …, u + ρ`. -/
private theorem base_off (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge) (hd : labelDifference u v q = 1) (z : LatticeHalfEdge)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q z) (k : Nat) (hk : k ≤ ρ) :
    ¬ OnGamma (lapIter (u + k) Parity.blank) z := by
  intro hg
  have e := labelDifference_zero_on_gamma u v ρ hu hv h hρ k hk z hg
  rw [base_label u v hu hv h q hd z hz] at e
  exact parity_one_ne_zero e

/-- No cell of the base curve is visited on `[u, u + ρ)`. -/
private theorem base_quiet (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge) (hd : labelDifference u v q = 1) (z : LatticeHalfEdge)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q z) (k : Nat) (hk : k < ρ) :
    visitCount (lapIter (u + k) Parity.blank) z.cell = 0 := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨s, hs⟩ := (gammaCell_iff (lapIter (u + k) Parity.blank) z.cell).mpr (Nat.pos_of_ne_zero hne)
  have h₀ := labelDifference_zero_on_gamma u v ρ hu hv h hρ k (Nat.le_of_lt hk) ⟨z.cell, s⟩ hs
  have h₁ : labelDifference u v ⟨z.cell, z.side⟩ = 1 := base_label u v hu hv h q hd z hz
  have hm : returnMask u v z.cell := betaExchange_changeMask_of_sides_ne (labelDifference_admissible u v hu hv h)
    z.cell z.side s (by rw [h₁, h₀]; exact parity_one_ne_zero)
  exact hne (zero_below u v ρ hu hv h hρ k hk z.cell hm)

/-- The component of `q` is the same in the tilings at `u` and at `u + ρ`. -/
private theorem base_transfer (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge) (hd : labelDifference u v q = 1) (z : LatticeHalfEdge) :
    (tiling (lapIter (u + ρ) Parity.blank)).CurveConnected q z ↔
      (tiling (lapIter u Parity.blank)).CurveConnected q z := by
  refine connected_iff_of_agree _ _ q (fun w hw => ?_) z
  rw [tiling_apply, tiling_apply,
    symbol_const u w.cell ρ (fun k hk => base_quiet u v ρ hu hv h hρ q hd w hw k hk)]

/-! ## The tile of the mask cell at `u` -/

/-- At `u` the side opposite to `p` is paired with south, and it has label difference zero. -/
private theorem opposite_data (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hX : returnMask u v (i,0)) (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    labelDifference u v ⟨(i,0),p.opposite⟩ = 0 ∧
      (tiling (lapIter u Parity.blank) (i,0)).mate p.opposite = Side.south := by
  have hpe : p.opposite = Side.east ∨ p.opposite = Side.west := by
    rcases hp with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hde : labelDifference u v ⟨(i,0),p.opposite⟩ = 0 := by
    rcases hp with rfl | rfl <;> rcases delta_split u v hu hv h i hX with ⟨a, b⟩ | ⟨a, b⟩
    · exact b
    · exact absurd (a.symm.trans hd) (by decide)
    · exact absurd (b.symm.trans hd) (by decide)
    · exact a
  exact ⟨hde, nonsupport_mate_south u v hu hv h i hX p.opposite hpe hde⟩

/-- The south side of the mask cell has label difference zero. -/
private theorem south_label (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hX : returnMask u v (i,0)) (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) : labelDifference u v ⟨(i,0),Side.south⟩ = 0 := by
  obtain ⟨hde, hm⟩ := opposite_data u v hu hv h i hX p hp hd
  have e : labelDifference u v ⟨(i,0),(tiling (lapIter u Parity.blank) (i,0)).mate p.opposite⟩ =
      labelDifference u v ⟨(i,0),p.opposite⟩ :=
    (labelDifference_admissible u v hu hv h).arc_constant ⟨(i,0),p.opposite⟩
  rw [hm] at e
  exact e.trans hde

/-- The north side of the mask cell is on the base curve of `p`. -/
private theorem north_on_base (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hX : returnMask u v (i,0)) (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ ⟨(i,0),Side.north⟩ := by
  have hm := (opposite_data u v hu hv h i hX p hp hd).2
  rw [tiling_apply] at hm
  have hn : (tiling (lapIter u Parity.blank) (i,0)).mate Side.north = p :=
    ((tile_table (oddColour (i,0)) _ (rotorOf (lapIter u Parity.blank (i,0))) p hp hm).1 rfl).2
  have c₀ : (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),Side.north⟩ ⟨(i,0),Side.north⟩ := .refl _
  have c : (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),Side.north⟩
      ⟨(i,0),(tiling (lapIter u Parity.blank) (i,0)).mate Side.north⟩ := c₀.repairing
  rw [hn] at c
  exact (tiling (lapIter u Parity.blank)).curve_equivalence.symm c

/-! ## Separation on the lap after the first single pass -/

/-- **The separation step**: if the mask cell is not visited at `u + ρ`, and at `u + ρ + 1` its south side is on Γ and its
side `p` is not, then the base curve of `p` misses Γ at `u + ρ + 1`. -/
private theorem base_misses_next (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v ρ) (i : Int) (hX : returnMask u v (i,0))
    (p : Side) (hp : p = Side.east ∨ p = Side.west) (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hr : ∀ s : Side, ¬ OnGamma (lapIter (u + ρ) Parity.blank) ⟨(i,0),s⟩)
    (hS : OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨(i,0),Side.south⟩)
    (hP : ¬ OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨(i,0),p⟩) :
    ¬ (∃ z : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧
      OnGamma (lapIter (u + ρ + 1) Parity.blank) z) := by
  rintro ⟨z, hz, hzs⟩
  have tr := base_transfer u v ρ hu hv h hρ ⟨(i,0),p⟩ hd
  have same : ∀ c : Cell, visitCount (lapIter (u + ρ) Parity.blank) c = 0 →
      tiling (lapIter (u + ρ + 1) Parity.blank) c = tiling (lapIter (u + ρ) Parity.blank) c := by
    intro c hc
    rw [lapIter_succ', tiling_lap_of_not _ _ (not_exchanged_of_zero _ _ hc)]
  refine general_separation (tiling (lapIter (u + ρ) Parity.blank)) (tiling (lapIter (u + ρ + 1) Parity.blank))
    axisEdge (i,0) Side.south p ?_ (same _ ((visitCount_zero_iff _ _).mpr hr)) (hr p) ?_ ?_ z ((tr z).mpr hz) ?_
  · intro c hc
    exact (gammaCell_iff (lapIter (u + ρ) Parity.blank) c).mpr (Nat.pos_of_ne_zero fun e => hc (same c e))
  · intro hc
    have hc' := (tr _).mp ((tiling (lapIter (u + ρ) Parity.blank)).curve_equivalence.symm hc)
    have e := base_label u v hu hv h _ hd _ hc'
    rw [south_label u v hu hv h i hX p hp hd] at e
    exact parity_one_ne_zero e.symm
  · intro hc
    exact hP ((tiling (lapIter (u + ρ + 1) Parity.blank)).curve_equivalence.trans hS hc)
  · exact (tiling (lapIter (u + ρ + 1) Parity.blank)).curve_equivalence.trans
      ((tiling (lapIter (u + ρ + 1) Parity.blank)).curve_equivalence.symm hS) hzs

/-! ## Targets 1 to 3 -/

/-- **β schedule**: the base curve of `p` misses Γ at `u + ρ + 1`. -/
theorem beta_no_H_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0))
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p) :
    ¬ (∃ z : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧
      OnGamma (lapIter (u + ρ + 1) Parity.blank) z) := by
  have hs : u + ρ + 1 < v := gap_bound u v ρ hu hv huv h hρ
  obtain ⟨r1, r2, r3, r4, -⟩ := hβ (u + ρ) (by omega) (by omega)
  obtain ⟨s1, -, s3, -, -⟩ := hβ (u + ρ + 1) (by omega) hs
  refine base_misses_next u v ρ hu hv h hρ i hX p hp hd ?_ (s3.mpr (by omega)) (fun hc => by have := s1.mp hc; omega)
  have n1 := mt r1.mp (by omega)
  have n2 := mt r2.mp (by omega)
  have n3 := mt r3.mp (by omega)
  have n4 := mt r4.mp (by omega)
  rcases hp with rfl | rfl <;> intro s <;> cases s <;> assumption

/-- **δ schedule**: the base curve of `p` misses Γ at `u + ρ + 1`. -/
theorem delta_no_H_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0))
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hδ : DeltaSchedule u v i p) :
    ¬ (∃ z : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧
      OnGamma (lapIter (u + ρ + 1) Parity.blank) z) := by
  have hs : u + ρ + 1 < v := gap_bound u v ρ hu hv huv h hρ
  obtain ⟨r1, r2, r3, r4, -⟩ := hδ (u + ρ) (by omega) (by omega)
  obtain ⟨s1, -, s3, -, -⟩ := hδ (u + ρ + 1) (by omega) hs
  refine base_misses_next u v ρ hu hv h hρ i hX p hp hd ?_ (s3.mpr (by omega)) (fun hc => by have := s1.mp hc; omega)
  have n1 := mt r1.mp (by omega)
  have n2 := mt r2.mp (by omega)
  have n3 := mt r3.mp (by omega)
  have n4 := mt r4.mp (by omega)
  rcases hp with rfl | rfl <;> intro s <;> cases s <;> assumption

/-- **Five-visit cells**: the base curve of the supporting side misses Γ at `u + ρ + 1`. -/
theorem five_visit_no_H_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    ¬ (∃ z : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧
      OnGamma (lapIter (u + ρ + 1) Parity.blank) z) := by
  rcases (five_visit_beta_delta u v hu hv huv h ρ hρ (by omega) i hX p hp hd).1 with hβ | hδ
  · exact beta_no_H_gap_eight u v hu hv huv h ρ hρ hg i hX.1 p hp hd hβ
  · exact delta_no_H_gap_eight u v hu hv huv h ρ hρ hg i hX.1 p hp hd hδ

/-! ## Target 4 -/

/-- **Timetables on the base curve**: a half-edge of the base curve used on lap `v − 1` has one of the five
timetables. -/
theorem base_curve_five_timetables_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z →
      OnGamma (lapIter (v - 1) Parity.blank) z → FiveTimetables u v z := by
  intro z hz hL
  refine (five_timetables_gap_eight_iff u v hu hv huv h ρ hρ hg z (base_label u v hu hv h _ hd z hz) hL).mpr ?_
  intro h7
  rw [show v - 7 = u + ρ + 1 by omega] at h7
  exact five_visit_no_H_gap_eight u v hu hv huv h ρ hρ hg i hX p hp hd ⟨z, hz, h7⟩

/-! ## Target 5 -/

/-- A half-edge with an even counter at `u` that is not used on `[u, t)` can be used at `t` only if `t` is even. -/
private theorem first_use_even (u : Nat) (z : LatticeHalfEdge) (hc : countAt u z % 2 = 0) (t : Nat) (hut : u ≤ t)
    (hn : ∀ m, u ≤ m → m < t → ¬ OnGamma (lapIter m Parity.blank) z) (ht : OnGamma (lapIter t Parity.blank) z) :
    t % 2 = 0 := by
  have const : ∀ n, u + n ≤ t → countAt (u + n) z = countAt u z := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hle
      have s := countAt_step (u + n) z
      have e : ind (u + n) 0 z = 0 := (ind_zero_iff (u + n) 0 z).mpr (hn (u + n) (by omega) (by omega))
      have := ih (by omega)
      show countAt (u + n + 1) z = _
      omega
  have c := const (t - u) (by omega)
  rw [show u + (t - u) = t by omega] at c
  have := countAt_mod_two_on_gamma t z ht
  omega

/-- **The first use of the base curve** in `[u, v)` exists and is at `v − 5` or at `v − 3`. Neither alternative is claimed
to occur. -/
theorem first_base_curve_use_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    FirstBaseCurveUse u v ⟨(i,0),p⟩ (v - 5) ∨
    FirstBaseCurveUse u v ⟨(i,0),p⟩ (v - 3) := by
  have noH := five_visit_no_H_gap_eight u v hu hv huv h ρ hρ hg i hX p hp hd
  have hq := five_visit_support_even u v hu hv huv h ρ hρ (by omega) i hX p hp hd
  have heven : ∀ z, (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z → countAt u z % 2 = 0 := by
    intro z hz
    have c : countAt u ⟨(i,0),p⟩ % 2 = countAt u z % 2 := history_constant_on_curve Parity.blank blank_blockAligned u hz
    omega
  -- an odd lap is never the first use
  have hodd : ∀ t, u ≤ t → t % 2 = 1 →
      (∀ m, u ≤ m → m < t → ¬ (∃ z : LatticeHalfEdge,
        (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧ OnGamma (lapIter m Parity.blank) z)) →
      ¬ (∃ z : LatticeHalfEdge,
        (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧ OnGamma (lapIter t Parity.blank) z) := by
    rintro t hut ht hn ⟨z, hz, hzt⟩
    have := first_use_even u z (heven z hz) t hut (fun m h1 h2 hm => hn m h1 h2 ⟨z, hz, hm⟩) hzt
    omega
  have low : ∀ m, u ≤ m → m < v - 6 → ¬ (∃ z : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧ OnGamma (lapIter m Parity.blank) z) := by
    intro m h1 h2
    rcases (show m ≤ u + ρ ∨ m = u + ρ + 1 by omega) with e | rfl
    · rintro ⟨z, hz, hm⟩
      refine base_off u v ρ hu hv h hρ _ hd z hz (m - u) (by omega) ?_
      rw [show u + (m - u) = m by omega]
      exact hm
    · exact noH
  have low5 : ∀ m, u ≤ m → m < v - 5 → ¬ (∃ z : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧ OnGamma (lapIter m Parity.blank) z) := by
    intro m h1 h2
    rcases (show m < v - 6 ∨ m = v - 6 by omega) with e | rfl
    · exact low m h1 e
    · exact hodd (v - 6) h1 (by omega) low
  rcases Classical.em (∃ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧
      OnGamma (lapIter (v - 5) Parity.blank) z) with h5 | h5
  · exact Or.inl ⟨by omega, by omega, h5, low5⟩
  · have low4 : ∀ m, u ≤ m → m < v - 4 → ¬ (∃ z : LatticeHalfEdge,
        (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧ OnGamma (lapIter m Parity.blank) z) := by
      intro m h1 h2
      rcases (show m < v - 5 ∨ m = v - 5 by omega) with e | rfl
      · exact low5 m h1 e
      · exact h5
    have hN : OnGamma (lapIter (v - 3) Parity.blank) ⟨(i,0),Side.north⟩ := by
      rcases (five_visit_beta_delta u v hu hv huv h ρ hρ (by omega) i hX p hp hd).1 with hβ | hδ
      · exact (hβ (v - 3) (by omega) (by omega)).2.2.2.1.mpr (by omega)
      · exact (hδ (v - 3) (by omega) (by omega)).2.2.2.1.mpr (by omega)
    refine Or.inr ⟨by omega, by omega, ⟨_, north_on_base u v hu hv h i hX.1 p hp hd, hN⟩, ?_⟩
    intro m h1 h2
    rcases (show m < v - 4 ∨ m = v - 4 by omega) with e | rfl
    · exact low4 m h1 e
    · exact hodd (v - 4) h1 (by omega) low4

end TurmiteLean.Highways.PlateauRowZero
