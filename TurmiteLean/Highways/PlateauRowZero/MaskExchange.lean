import TurmiteLean.Highways.PlateauRowZero.BetaExchange

/-!
# A positive-row mask cell exchanged on the final lap

For odd returns `u < v` of the blank LLRR start with equal return data (`BlankReturnDataEq u v`), the final lap is
`v − 1`, and `visitTotal u v z` counts the visits to `z`, with multiplicity, over `[u, v)`.

* `final_exchange_history_even`: a cell exchanged at `v − 1` has history bit one on every side at `v`, and an even
  symbol at `v`. Only `v` odd is used.
* `positive_mask_exchange_of_onGamma`: a half-edge in a row `≥ 0` with label difference one and on Γ at `v − 1` gives
  a return-mask cell in a strictly positive row that is exchanged at `v − 1`.
* `beta_positive_mask_exchange`: the same conclusion under the binders of `beta_exchange_exists`.
* `final_exchange_parity`, `final_exchange_mod_four`, `final_exchange_min_visits`: for every cell exchanged at `v − 1`,
  in any row, the mask is read from the parity of the symbol at `u`, and it determines the visit total mod 4.

**Route of the witness.** Follow the `T_{v−1}`-path from the half-edge to the axis edge, keeping "label difference one
and row `≥ 0`". The axis edge has label difference zero, so the invariant fails at some step. A segment step cannot
break it: the label difference agrees across an edge and vanishes on the mirror line. At a repairing step where it
breaks, the two sides of the `T_{v−1}`-arc have different label differences, so the cell is in the mask; were the cell
not exchanged, `T_{v−1}` would agree there with `T_v = T_u`, along whose arcs the label difference is constant. No mask
cell of row zero is exchanged at `v − 1`: its south history bit would be zero at `u` and one at `v`.

**Not claimed**: that the witness is incident to the `T_u`-component of the starting half-edge, or that it is a
`BetaExchangeWitness`; that the lower bounds on the visit total are attained.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## Target 1 -/

/-- **A cell exchanged at `v − 1` has history bit one on every side at `v`, and an even symbol at `v`.** -/
theorem final_exchange_history_even (v : Nat) (hv : v % 2 = 1)
    (z : Cell) (hE : Exchanged (lapIter (v - 1) Parity.blank) z) :
    (∀ s : Side, historyParity Parity.blank blank_blockAligned v ⟨z,s⟩ = 1) ∧
    (lapIter v Parity.blank z).val % 2 = 0 := by
  have hvis : 0 < visitCount (lapIter (v - 1) Parity.blank) z := by
    rcases Nat.eq_zero_or_pos (visitCount (lapIter (v - 1) Parity.blank) z) with e | e
    · exact absurd hE (not_exchanged_of_zero _ _ e)
    · exact e
  have hgc : GammaCells Parity.blank (v - 1) z := (gammaCell_iff _ _).mpr hvis
  have hH : ∀ s : Side, historyParity Parity.blank blank_blockAligned v ⟨z, s⟩ = 1 := by
    intro s
    have e := historyParity_succ_gammaCell Parity.blank blank_blockAligned (v - 1) z hgc s
    rw [show v - 1 + 1 = v by omega] at e
    rw [e, ite_eq_left (Or.inl hE)]
    exact Fin.ext (show v % 2 = 1 by omega)
  refine ⟨hH, ?_⟩
  have hodd : ∀ s : Side, countAt v ⟨z, s⟩ % 2 = 1 := by
    intro s
    have e := congrArg Fin.val (hH s)
    rw [history_val] at e
    exact e
  have he := hodd Side.east
  have hw := hodd Side.west
  rw [blank_symbol_val_eq_visitTotal_mod_four v z, blankVisitTotal_eq_count]
  omega

/-! ## Target 2 -/

/-- No return-mask cell of row zero is exchanged at `v − 1`. -/
theorem maskExchange_row_zero_not_exchanged (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (i : Int) (hm : returnMask u v (i, 0)) :
    ¬ Exchanged (lapIter (v - 1) Parity.blank) (i, 0) := by
  intro hE
  have h1 := congrArg Fin.val ((final_exchange_history_even v hv (i, 0) hE).1 Side.south)
  rw [history_val] at h1
  have h1' : countAt v ⟨(i, 0), Side.south⟩ % 2 = 1 := h1
  have h0 := history_south_zero_u u v hu hv h i hm
  have hd := delta_val u v ⟨(i, 0), Side.south⟩
  rw [delta_south u v hu hv h i] at hd
  have z0 : (0 : Parity).val = 0 := rfl
  omega

/-- The label difference vanishes on the mirror line. -/
theorem maskExchange_label_zero_of_onMirrorLine (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (a : LatticeHalfEdge) (ha : OnMirrorLine a) : labelDifference u v a = 0 := by
  obtain ⟨hV, hrot, hrec⟩ := (blankReturnDataEq_iff u v).mp h
  exact (blank_returns_classification u v hu hv hV hrot hrec).2.2.2.1 a (meetsLine_of_onLine _ _ ha)

/-- A `T_{v−1}`-arc whose two sides have different label differences lies in a return-mask cell exchanged at
`v − 1`. -/
theorem maskExchange_of_arc_ne (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (a : LatticeHalfEdge)
    (hne : labelDifference u v a ≠ labelDifference u v ((tiling (lapIter (v - 1) Parity.blank)).internal a)) :
    returnMask u v a.cell ∧ Exchanged (lapIter (v - 1) Parity.blank) a.cell := by
  have hδ := labelDifference_admissible u v hu hv h
  refine ⟨betaExchange_changeMask_of_sides_ne hδ a.cell a.side
    ((tiling (lapIter (v - 1) Parity.blank) a.cell).mate a.side) hne, ?_⟩
  apply Classical.byContradiction
  intro hnx
  have hvs : lapIter v Parity.blank = lapSymbols (lapIter (v - 1) Parity.blank) := by
    rw [← lapIter_succ']; congr 1; omega
  have hT : tiling (lapIter (v - 1) Parity.blank) a.cell = tiling (lapIter u Parity.blank) a.cell := by
    rw [← tiling_lap_of_not _ _ hnx, ← hvs, tiling_eq_of_rotor h.2.1]
  have hi : (tiling (lapIter (v - 1) Parity.blank)).internal a = (tiling (lapIter u Parity.blank)).internal a := by
    show (⟨a.cell, (tiling (lapIter (v - 1) Parity.blank) a.cell).mate a.side⟩ : LatticeHalfEdge) =
      ⟨a.cell, (tiling (lapIter u Parity.blank) a.cell).mate a.side⟩
    rw [hT]
  apply hne
  rw [hi]
  exact (hδ.arc_constant a).symm

/-- **The positive-row mask witness**: a half-edge in a row `≥ 0`, with label difference one and on Γ at `v − 1`, gives
a return-mask cell in a strictly positive row that is exchanged at `v − 1`. -/
theorem positive_mask_exchange_of_onGamma (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (q : LatticeHalfEdge) (ha : AboveLine q) (hd : labelDifference u v q = 1)
    (hq : OnGamma (lapIter (v - 1) Parity.blank) q) :
    ∃ z : Cell, 1 ≤ z.2 ∧ returnMask u v z ∧ Exchanged (lapIter (v - 1) Parity.blank) z := by
  have _ := huv
  have hδ := labelDifference_admissible u v hu hv h
  have hc : (tiling (lapIter (v - 1) Parity.blank)).curveGraph.Connected q axisEdge :=
    (tiling (lapIter (v - 1) Parity.blank)).curveGraph.connected_symm hq
  have key : ∀ r : LatticeHalfEdge, (tiling (lapIter (v - 1) Parity.blank)).curveGraph.Connected q r →
      (labelDifference u v r = 1 ∧ AboveLine r) ∨
        ∃ z : Cell, 1 ≤ z.2 ∧ returnMask u v z ∧ Exchanged (lapIter (v - 1) Parity.blank) z := by
    intro r hr
    induction hr with
    | refl => exact Or.inl ⟨hd, ha⟩
    | @segment a _ ih =>
      rcases ih with ⟨h1, hab⟩ | hex
      · have hnl : ¬ OnMirrorLine a := by
          intro hl
          rw [maskExchange_label_zero_of_onMirrorLine u v hu hv h a hl] at h1
          exact parity_one_ne_zero h1.symm
        exact Or.inl ⟨(hδ.cross_consistent a).trans h1, (aboveLine_cross_of_not_onMirrorLine a hnl).mpr hab⟩
      · exact Or.inr hex
    | @repairing a _ ih =>
      rcases ih with ⟨h1, hab⟩ | hex
      · by_cases hb : labelDifference u v ((tiling (lapIter (v - 1) Parity.blank)).internal a) = 1
        · exact Or.inl ⟨hb, hab⟩
        · obtain ⟨hm, hx⟩ := maskExchange_of_arc_ne u v hu hv h a (by rw [h1]; exact fun e => hb e.symm)
          refine Or.inr ⟨a.cell, ?_, hm, hx⟩
          obtain ⟨⟨j, w⟩, s⟩ := a
          have h0 : 0 ≤ w := hab
          show 1 ≤ w
          rcases (show w = 0 ∨ 1 ≤ w by omega) with e | e
          · subst e
            exact absurd hx (maskExchange_row_zero_not_exchanged u v hu hv h j hm)
          · exact e
      · exact Or.inr hex
  rcases key axisEdge hc with ⟨h1, _⟩ | hex
  · have h0 : labelDifference u v axisEdge = 0 := delta_south u v hu hv h 0
    rw [h0] at h1
    exact absurd h1.symm parity_one_ne_zero
  · exact hex

/-! ## Target 3 -/

set_option linter.unusedVariables false in
/-- **Target B**: under the β schedule some return-mask cell in a strictly positive row is exchanged at `v − 1`. Its
incidence with the `T_u`-component of `⟨(i, 0), p⟩` is not asserted. -/
theorem beta_positive_mask_exchange (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p) :
    ∃ z : Cell, 1 ≤ z.2 ∧ returnMask u v z ∧ Exchanged (lapIter (v - 1) Parity.blank) z := by
  have hq : OnGamma (lapIter (v - 1) Parity.blank) ⟨(i, 0), p⟩ :=
    ((hβ (v - 1) (by omega) (by omega)).1).mpr (by omega)
  exact positive_mask_exchange_of_onGamma u v hu hv huv h ⟨(i, 0), p⟩ (show (0 : Int) ≤ 0 from Int.le_refl 0) hd hq

/-! ## Targets 4–6 -/

/-- Toggling bit zero changes the parity of a symbol. -/
theorem maskExchange_flip0_parity (a : Symbol) : (flip0 a).val % 2 = (a.val + 1) % 2 := by
  revert a; decide

/-- Toggling bit zero of an odd symbol adds three modulo four. -/
theorem maskExchange_flip0_of_odd (a : Symbol) (ha : a.val % 2 = 1) : (flip0 a).val = (a.val + 3) % 4 := by
  revert a; decide

/-- **The symbol at `u` decides the mask** at every cell exchanged at `v − 1`: odd on the mask, even off it. -/
theorem final_exchange_parity (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (z : Cell) (hE : Exchanged (lapIter (v - 1) Parity.blank) z) :
    (returnMask u v z ↔ (lapIter u Parity.blank z).val % 2 = 1) ∧
    (¬ returnMask u v z ↔ (lapIter u Parity.blank z).val % 2 = 0) := by
  have _ := huv
  have hev := (final_exchange_history_even v hv z hE).2
  rw [field_eq_toggle u v hu hv h] at hev
  by_cases hm : returnMask u v z
  · rw [toggleOn_of _ hm, maskExchange_flip0_parity] at hev
    have ho : (lapIter u Parity.blank z).val % 2 = 1 := by omega
    exact ⟨⟨fun _ => ho, fun _ => hm⟩, ⟨fun hn => absurd hm hn, fun he => by omega⟩⟩
  · rw [toggleOn_of_not _ hm] at hev
    exact ⟨⟨fun hn => absurd hn hm, fun ho => by omega⟩, ⟨fun _ => hev, fun _ => hm⟩⟩

/-- **The visit total mod 4** at every cell exchanged at `v − 1`: three on the mask, zero off it. -/
theorem final_exchange_mod_four (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (z : Cell) (hE : Exchanged (lapIter (v - 1) Parity.blank) z) :
    (returnMask u v z → visitTotal u v z % 4 = 3) ∧
    (¬ returnMask u v z → visitTotal u v z % 4 = 0) := by
  have hsum := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) z
  have su := blank_symbol_val_eq_visitTotal_mod_four u z
  have sv := blank_symbol_val_eq_visitTotal_mod_four v z
  rw [field_eq_toggle u v hu hv h] at sv
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have ho := (final_exchange_parity u v hu hv huv h z hE).1.mp hm
    rw [toggleOn_of _ hm, maskExchange_flip0_of_odd _ ho] at sv
    omega
  · rw [toggleOn_of_not _ hm] at sv
    omega

/-- **Lower bounds on the visit total** at every cell exchanged at `v − 1`: three on the mask, four off it. The visit
on the final lap makes the total positive. No attainability is claimed. -/
theorem final_exchange_min_visits (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (z : Cell) (hE : Exchanged (lapIter (v - 1) Parity.blank) z) :
    (returnMask u v z → 3 ≤ visitTotal u v z) ∧
    (¬ returnMask u v z → 4 ≤ visitTotal u v z) := by
  have hvis : 0 < visitCount (lapIter (v - 1) Parity.blank) z := by
    rcases Nat.eq_zero_or_pos (visitCount (lapIter (v - 1) Parity.blank) z) with e | e
    · exact absurd hE (not_exchanged_of_zero _ _ e)
    · exact e
  have hs := Parity.blankVisitTotal_succ (v - 1) z
  rw [show v - 1 + 1 = v by omega] at hs
  have hmono : blankVisitTotal u z ≤ blankVisitTotal (v - 1) z := blankVisitTotal_mono (by omega) z
  have hsum := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) z
  have hpos : 0 < visitTotal u v z := by omega
  obtain ⟨h3, h0⟩ := final_exchange_mod_four u v hu hv huv h z hE
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have := h3 hm
    omega
  · have := h0 hm
    omega

end TurmiteLean.Highways.PlateauRowZero
