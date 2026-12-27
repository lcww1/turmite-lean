import TurmiteLean.Highways.PlateauRowZero.GapEightSeparation
import TurmiteLean.Highways.PlateauRowZero.SharedCornerSeparation

/-!
# First use of the base curve at gap eight

Assume the hypotheses of `first_base_curve_use_gap_eight`. The odd blank returns `u < v` have equal return data,
`FirstSinglePass u v ρ` holds and `v = u + ρ + 8`. The return-mask cell `X = (i, 0)` has five visits in `[u, v)`
and its horizontal side `p` has label difference one. Let `K` be the set of half-edges connected to `⟨X, p⟩` in
the tiling at `u`. We keep this set fixed even if later tilings split it.

* `base_curve_misses_v_sub_five_gap_eight`: no half-edge of `K` is on `Γ` at `v − 5`.
* `not_first_base_curve_use_v_sub_five_gap_eight`: so the first use of `K` is not at `v − 5`.
* `first_base_curve_use_v_sub_three_gap_eight`: the first use of `K` in `[u, v)` is at `v − 3`.

**Route.** Let `o = p.opposite`, let `b` be the north side of `X` and `y` the north side of the neighbour of `X` across
`o`. The sides of `b`, `y` and `⟨X, o⟩` have a common corner. `b` is in `K` and is not used at `v − 5`. The counter of
`⟨X, o⟩` rises by four on the six laps from `v − 7`, which forces the counter of `y` to rise on each of them
(`phi_six`), so `y` is on `Γ` at `v − 5`. By `first_base_curve_use_gap_eight`, `K` misses `Γ` on `[u, v − 5)`. Hence a
corner potential of `K` has one value γ at both ends of every side of `Γ` on these laps. Every cell whose tile differs
between `u` and `v − 5` is visited on one of them, and `⟨X, o⟩` is on `Γ` at `v − 7`, so the common corner has the
value γ. `shared_corner_separation` for the tilings at `u` and `v − 5` separates `K` from `Γ` at `v − 5`.

**Not claimed**: that a cell `X` as above exists, that either schedule of `X` occurs or is excluded, or that `K` remains
a component of a later tiling.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap PlateauFourArcReduction

/-! ## The sides of the mask cell -/

/-- The side opposite to `p` has label difference zero. -/
private theorem opposite_label (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hX : returnMask u v (i,0)) (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) : labelDifference u v ⟨(i,0),p.opposite⟩ = 0 := by
  rcases hp with rfl | rfl <;> rcases delta_split u v hu hv h i hX with ⟨a, b⟩ | ⟨a, b⟩
  · exact b
  · exact absurd (a.symm.trans hd) (by decide)
  · exact absurd (b.symm.trans hd) (by decide)
  · exact a

/-- The north side of the mask cell is on the base curve of `p`. -/
private theorem base_north (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hX : returnMask u v (i,0)) (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ ⟨(i,0),Side.north⟩ := by
  have hpo : p.opposite = Side.east ∨ p.opposite = Side.west := by
    rcases hp with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hm := nonsupport_mate_south u v hu hv h i hX p.opposite hpo (opposite_label u v hu hv h i hX p hp hd)
  rw [tiling_apply] at hm
  have hn : (tiling (lapIter u Parity.blank) (i,0)).mate Side.north = p :=
    ((tile_table (oddColour (i,0)) _ (rotorOf (lapIter u Parity.blank (i,0))) p hp hm).1 rfl).2
  have c₀ : (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),Side.north⟩ ⟨(i,0),Side.north⟩ := .refl _
  have c : (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),Side.north⟩
      ⟨(i,0),(tiling (lapIter u Parity.blank) (i,0)).mate Side.north⟩ := c₀.repairing
  rw [hn] at c
  exact (tiling (lapIter u Parity.blank)).curve_equivalence.symm c

/-! ## The north side of the neighbour -/

/-- If `φ ∘ n`, `φ(m) = 2 * (m / 4) + m % 4 / 3`, rises by four over the six laps from `a` and `n` is monotone with steps
at most one, then `n` rises on the lap at `a + 2`. -/
private theorem middle_rise (n : Nat → Nat) (a : Nat)
    (hmono : ∀ t₁ t₂, t₁ ≤ t₂ → n t₁ ≤ n t₂)
    (hgrow : ∀ t₁ t₂, t₁ ≤ t₂ → n t₂ ≤ n t₁ + (t₂ - t₁))
    (h4 : 2 * (n (a + 6) / 4) + n (a + 6) % 4 / 3 = 2 * (n a / 4) + n a % 4 / 3 + 4) :
    n (a + 2 + 1) = n (a + 2) + 1 := by
  have g := hgrow a (a + 6) (by omega)
  have e := (phi_six (n a) (n (a + 6)) (hmono a (a + 6) (by omega)) (by omega) h4).1
  have g₁ := hgrow a (a + 2) (by omega)
  have g₂ := hgrow (a + 2) (a + 6) (by omega)
  have g₃ := hgrow a (a + 2 + 1) (by omega)
  have g₄ := hgrow (a + 2 + 1) (a + 6) (by omega)
  omega

/-- At a five-visit row-zero mask cell, a horizontal side of label difference zero is used four times on `[v − 7, v − 1)`. -/
private theorem six_lap_rise (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (s : Side) (hs : s = Side.east ∨ s = Side.west) (hd : labelDifference u v ⟨(i,0),s⟩ = 0) :
    countAt (v - 7 + 6) ⟨(i,0),s⟩ = countAt (v - 7) ⟨(i,0),s⟩ + 4 := by
  obtain ⟨-, core⟩ := five_visit_core u v hu hv huv h ρ hρ hg i hX s hs hd
  have step : ∀ k, countAt (v - 7 + k + 1) ⟨(i,0),s⟩ = countAt (v - 7 + k) ⟨(i,0),s⟩ ∨
      countAt (v - 7 + k + 1) ⟨(i,0),s⟩ = countAt (v - 7 + k) ⟨(i,0),s⟩ + 1 := by
    intro k
    have a := countAt_step (v - 7 + k) ⟨(i,0),s⟩
    have b := ind_le_one (v - 7 + k) 0 ⟨(i,0),s⟩
    omega
  have c0 : countAt (v - 7 + 1) ⟨(i,0),s⟩ = countAt (v - 7) ⟨(i,0),s⟩ + 1 := (core 0 (by omega)).mpr (by omega)
  have c1 : countAt (v - 7 + 2) ⟨(i,0),s⟩ = countAt (v - 7 + 1) ⟨(i,0),s⟩ + 1 := (core 1 (by omega)).mpr (by omega)
  have c2 : countAt (v - 7 + 3) ⟨(i,0),s⟩ = countAt (v - 7 + 2) ⟨(i,0),s⟩ :=
    (step 2).resolve_right fun e => by have := (core 2 (by omega)).mp e; omega
  have c3 : countAt (v - 7 + 4) ⟨(i,0),s⟩ = countAt (v - 7 + 3) ⟨(i,0),s⟩ :=
    (step 3).resolve_right fun e => by have := (core 3 (by omega)).mp e; omega
  have c4 : countAt (v - 7 + 5) ⟨(i,0),s⟩ = countAt (v - 7 + 4) ⟨(i,0),s⟩ + 1 := (core 4 (by omega)).mpr (by omega)
  have c5 : countAt (v - 7 + 6) ⟨(i,0),s⟩ = countAt (v - 7 + 5) ⟨(i,0),s⟩ + 1 := (core 5 (by omega)).mpr (by omega)
  omega

/-- At a five-visit row-zero mask cell, the neighbour across a horizontal side of label difference zero has its
north side on Γ at `v − 5`. -/
private theorem neighbour_north_used (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (s : Side) (hs : s = Side.east ∨ s = Side.west) (hd : labelDifference u v ⟨(i,0),s⟩ = 0) :
    OnGamma (lapIter (v - 5) Parity.blank) ⟨neighbour (i,0) s,Side.north⟩ := by
  have g7 := five_visit_gap_ge_seven u v hu hv huv h ρ hρ hg i hX
  have h4 := six_lap_rise u v hu hv huv h ρ hρ hg i hX s hs hd
  obtain ⟨-, nb⟩ := five_visit_neighbour u v hu hv huv h ρ hρ hg i hX
  obtain ⟨-, hev, hne, -⟩ := nb s hs hd
  rw [gamma_iff_step, show v - 5 = v - 7 + 2 by omega]
  rcases hs with rfl | rfl
  · have hev' : (i + 1) % 2 = 0 := hev
    have hne' : i + 1 ≠ 0 := hne
    have hC : ∀ t, countAt t ⟨(i,0),Side.east⟩ =
        2 * (countAt t ⟨(i + 1,0),Side.north⟩ / 4) + countAt t ⟨(i + 1,0),Side.north⟩ % 4 / 3 := fun t =>
      (countAt_east_eq_west t i).trans (even_col_data t (i + 1) hev' hne').2
    rw [hC, hC] at h4
    exact middle_rise (fun t => countAt t ⟨(i + 1,0),Side.north⟩) (v - 7)
      (fun _ _ h12 => countAt_mono h12 _) (fun _ _ h12 => countAt_growth _ h12) h4
  · have hev' : (i - 1) % 2 = 0 := hev
    have hne' : i - 1 ≠ 0 := hne
    have hC : ∀ t, countAt t ⟨(i,0),Side.west⟩ =
        2 * ((countAt t ⟨(i - 1,0),Side.north⟩ + 2) / 4) + (countAt t ⟨(i - 1,0),Side.north⟩ + 2) % 4 / 3 := by
      intro t
      have e := countAt_east_eq_west t (i - 1)
      rw [show i - 1 + 1 = i by omega] at e
      obtain ⟨d₁, d₂⟩ := even_col_data t (i - 1) hev' hne'
      exact e.symm.trans (phi_shift _ _ _ d₁ d₂)
    rw [hC, hC] at h4
    have r := middle_rise (fun t => countAt t ⟨(i - 1,0),Side.north⟩ + 2) (v - 7)
      (fun _ _ h12 => Nat.add_le_add_right (countAt_mono h12 _) 2)
      (fun t₁ t₂ h12 => by have := countAt_growth ⟨(i - 1,0),Side.north⟩ h12; omega) h4
    have r' : countAt (v - 7 + 2 + 1) ⟨(i - 1,0),Side.north⟩ + 2 =
        countAt (v - 7 + 2) ⟨(i - 1,0),Side.north⟩ + 2 + 1 := r
    show countAt (v - 7 + 2 + 1) ⟨(i - 1,0),Side.north⟩ = countAt (v - 7 + 2) ⟨(i - 1,0),Side.north⟩ + 1
    omega

/-! ## The potential of a curve that Γ misses -/

/-- If Γ misses the T-curve of `b` on a lap, then a potential k of that curve has the value of the low end of the axis
edge at both ends of every side of Γ on that lap. The tiling T need not be the tiling of the lap. -/
private theorem potential_on_gamma (T : Configuration) (b : LatticeHalfEdge) (k : Cell → Fin 2)
    (hk : ∀ z : LatticeHalfEdge, k (cornerLow z) ≠ k (cornerHigh z) ↔ T.CurveConnected b z)
    (σ : SymbolField) (hmiss : ∀ z : LatticeHalfEdge, T.CurveConnected b z → ¬ OnGamma σ z)
    (z : LatticeHalfEdge) (hz : OnGamma σ z) :
    k (cornerLow z) = k (cornerLow axisEdge) ∧ k (cornerHigh z) = k (cornerLow axisEdge) := by
  have hdouble : ∀ a c : Fin 2, a = c → a + c = 0 := by decide
  refine potential_constant_on_unmarked_component (fun z => k (cornerLow z) + k (cornerHigh z)) k (fun _ => rfl)
    (tiling σ) axisEdge (fun w hw => hdouble _ _ (Classical.byContradiction fun hne => ?_)) z hz
  exact hmiss w ((hk w).mp hne) hw

/-- A cell whose tile differs between the laps `u` and `w` has a side on Γ on some lap of `[u, w)`. -/
private theorem changed_cell_used (u w : Nat) (huw : u ≤ w) (c : Cell)
    (hc : tiling (lapIter w Parity.blank) c ≠ tiling (lapIter u Parity.blank) c) :
    ∃ j, u ≤ j ∧ j < w ∧ ∃ s : Side, OnGamma (lapIter j Parity.blank) ⟨c,s⟩ := by
  refine Classical.byContradiction fun hn => hc ?_
  have quiet : ∀ m, m < w - u → vis u m c = 0 := by
    intro m hm
    refine Classical.byContradiction fun hne => hn ⟨u + m, by omega, by omega, ?_⟩
    exact (gammaCell_iff (lapIter (u + m) Parity.blank) c).mpr (Nat.pos_of_ne_zero hne)
  have e := symbol_const u c (w - u) quiet
  rw [show u + (w - u) = w by omega] at e
  rw [tiling_apply, tiling_apply, e]

/-! ## The common corner -/

/-- The north side of `(i, 0)`, the north side of its neighbour across a horizontal side `s` and the side `s` itself have
a common end. -/
private theorem common_corner (i : Int) (s : Side) (hs : s = Side.east ∨ s = Side.west) :
    ∃ B : Cell, (B = cornerLow ⟨(i,0),Side.north⟩ ∨ B = cornerHigh ⟨(i,0),Side.north⟩) ∧
      (B = cornerLow ⟨neighbour (i,0) s,Side.north⟩ ∨ B = cornerHigh ⟨neighbour (i,0) s,Side.north⟩) ∧
      B = cornerHigh ⟨(i,0),s⟩ := by
  rcases hs with rfl | rfl
  · refine ⟨(i,0), Or.inr rfl, Or.inl ?_, rfl⟩
    show ((i,0) : Cell) = (i + 1 - 1,0)
    rw [Int.add_sub_cancel]
  · exact ⟨(i - 1,0), Or.inl rfl, Or.inr rfl, rfl⟩

/-! ## The three targets -/

/-- **The base curve misses Γ at `v − 5`**: no half-edge connected to `⟨(i, 0), p⟩` in the tiling at `u` is on the origin
curve of the lap at `v − 5`. -/
theorem base_curve_misses_v_sub_five_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    ¬ (∃ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z ∧
      OnGamma (lapIter (v - 5) Parity.blank) z) := by
  rintro ⟨z, hz, hzw⟩
  have hg' : v ≤ u + ρ + 8 := by omega
  have hpo : p.opposite = Side.east ∨ p.opposite = Side.west := by
    rcases hp with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hdo := opposite_label u v hu hv h i hX.1 p hp hd
  have hqb := base_north u v hu hv h i hX.1 p hp hd
  -- The base curve misses Γ on every lap of [u, v − 5).
  have early : ∀ j, u ≤ j → j < v - 5 → ∀ w : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),Side.north⟩ w →
        ¬ OnGamma (lapIter j Parity.blank) w := by
    intro j h₁ h₂ w hw hj
    have hqw := (tiling (lapIter u Parity.blank)).curve_equivalence.trans hqb hw
    rcases first_base_curve_use_gap_eight u v hu hv huv h ρ hρ hg i hX p hp hd with f | f
    · exact f.2.2.2 j h₁ h₂ ⟨w, hqw, hj⟩
    · exact f.2.2.2 j h₁ (by omega) ⟨w, hqw, hj⟩
  -- At v − 5 the north side of the mask cell is off Γ and that of the neighbour is on Γ.
  have hbw : ¬ OnGamma (lapIter (v - 5) Parity.blank) ⟨(i,0),Side.north⟩ := by
    intro hb
    rcases (five_visit_beta_delta u v hu hv huv h ρ hρ hg' i hX p hp hd).1 with hβ | hδ
    · have := (hβ (v - 5) (by omega) (by omega)).2.2.2.1.mp hb
      omega
    · have := (hδ (v - 5) (by omega) (by omega)).2.2.2.1.mp hb
      omega
  have hyw := neighbour_north_used u v hu hv huv h ρ hρ hg' i hX p.opposite hpo hdo
  have hos := five_visit_first_use u v hu hv huv h ρ hρ hg' i hX p.opposite hpo hdo
  obtain ⟨k, hk⟩ := exists_component_corner_potential (tiling (lapIter u Parity.blank)) ⟨(i,0),Side.north⟩
  obtain ⟨B, hBb, hBy, hBo⟩ := common_corner i p.opposite hpo
  refine shared_corner_separation (tiling (lapIter u Parity.blank)) (tiling (lapIter (v - 5) Parity.blank))
    ⟨(i,0),Side.north⟩ ⟨neighbour (i,0) p.opposite,Side.north⟩ k (k (cornerLow axisEdge)) hk ?_ ⟨B, hBb, hBy, ?_⟩ ?_
    z ?_ ?_
  · intro c hc
    obtain ⟨j, h₁, h₂, s, hs⟩ := changed_cell_used u (v - 5) (by omega) c hc
    exact ⟨s, potential_on_gamma _ _ k hk _ (early j h₁ h₂) _ hs⟩
  · rw [hBo]
    exact (potential_on_gamma _ _ k hk _ (early (v - 7) (by omega) (by omega)) _ hos).2
  · intro hc
    exact hbw ((tiling (lapIter (v - 5) Parity.blank)).curve_equivalence.trans hyw
      ((tiling (lapIter (v - 5) Parity.blank)).curve_equivalence.symm hc))
  · exact (tiling (lapIter u Parity.blank)).curve_equivalence.trans
      ((tiling (lapIter u Parity.blank)).curve_equivalence.symm hqb) hz
  · exact (tiling (lapIter (v - 5) Parity.blank)).curve_equivalence.trans
      ((tiling (lapIter (v - 5) Parity.blank)).curve_equivalence.symm hyw) hzw

/-- **The first use of the base curve is not at `v − 5`.** -/
theorem not_first_base_curve_use_v_sub_five_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    ¬ FirstBaseCurveUse u v ⟨(i,0),p⟩ (v - 5) :=
  fun f => base_curve_misses_v_sub_five_gap_eight u v hu hv huv h ρ hρ hg i hX p hp hd f.2.2.1

/-- **The first use of the base curve is at `v − 3`**: the origin curve at `v − 3` meets the component of `⟨(i, 0), p⟩` in
the tiling at `u`, and no earlier origin curve of `[u, v)` does. -/
theorem first_base_curve_use_v_sub_three_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    FirstBaseCurveUse u v ⟨(i,0),p⟩ (v - 3) :=
  (first_base_curve_use_gap_eight u v hu hv huv h ρ hρ hg i hX p hp hd).resolve_left
    (not_first_base_curve_use_v_sub_five_gap_eight u v hu hv huv h ρ hρ hg i hX p hp hd)

end TurmiteLean.Highways.PlateauRowZero
