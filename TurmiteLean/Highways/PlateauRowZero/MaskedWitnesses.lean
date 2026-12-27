import TurmiteLean.Highways.PlateauRowZero.CyclicVariation
import TurmiteLean.Highways.PlateauRowZero.FirstDeparture

/-!
# Two masked witnesses at gap eight

For odd returns `u < v` of the blank LLRR start with equal return data (`BlankReturnDataEq u v`) and first single-pass
offset `ρ`, put `r = u + ρ`, `s = r + 1` and `L = v − 1`, and assume `v = r + 8`. The difference `v − u` is arbitrary.
Write `T_t` for the tiling at `t`, `Γ_t` for `OnGamma` at `t`, `V_t` for `visitCount` at `t` and `K` for the
`T_u`-component of `q`. A *change* (`NextLapChange`) is an entry of `K` across whose `T_u`-arc membership of `Γ_s`
changes.

* `masked_change_profile`: if `q` lies in a row `≥ 0` and has label difference one, the cell of every change lies in a
  strictly positive row and in the return mask, is passed once and exchanged at `r`, and is passed once at `s`.
* `two_masked_changes`: if moreover `q` is off `Γ_s` and some half-edge of `K` is on `Γ_s`, there are two changes in
  distinct cells.
* `masked_final_two_laps`: a mask cell passed once and exchanged at `r`, but not exchanged at `L`, has odd counters on
  all four sides at `v` and is unvisited at `v − 2` and `v − 1`. This is local: no `β`, component or `V_s` hypothesis.
* `masked_visit_total`: if such a cell is passed once at `s`, its visit total over `[u, v)`, counted with
  multiplicity, is three or seven.
* `beta_two_masked_witnesses`: under the β schedule, if no return-mask cell is a `BetaExchangeWitness` and some
  half-edge of `K` is on `Γ_s`, the same two distinct cells satisfy all of the above.

**Not claimed**: that a configuration satisfying the hypotheses exists, that either visit total is attained, that the
two cells have equal totals, or that the β schedule, or a masked `BetaExchangeWitness`, is possible or impossible. The
hypothesis on `Γ_s` is assumed, not derived; membership of `Γ_L` is not part of it. The absence of a masked
`BetaExchangeWitness` enters only the last theorem, to exclude an exchange at `L`; the two cells exist without it.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## Definitions -/

/-- `a` is an entry of the `T_u`-component of `q` across whose `T_u`-arc membership of `Γ` at `u + ρ + 1` changes. -/
def NextLapChange (u ρ : Nat) (q a : LatticeHalfEdge) : Prop :=
  ChangingEntry (tiling (lapIter u Parity.blank)) q
    (OnGamma (lapIter (u + ρ + 1) Parity.blank)) a

/-- `x` is a return-mask cell in a strictly positive row, passed once and exchanged at `u + ρ`, and passed once at
`u + ρ + 1`. -/
def MaskedContact (u v ρ : Nat) (x : Cell) : Prop :=
  1 ≤ x.2 ∧ SinglePass u v ρ x ∧
  Exchanged (lapIter (u + ρ) Parity.blank) x ∧
  visitCount (lapIter (u + ρ + 1) Parity.blank) x = 1

/-- All four counters of `x` are odd at `v`, and `x` is unvisited at `v − 2` and `v − 1`. -/
def MaskedTail (v : Nat) (x : Cell) : Prop :=
  (∀ d : Side, countAt v ⟨x,d⟩ % 2 = 1) ∧
  visitCount (lapIter (v - 2) Parity.blank) x = 0 ∧
  visitCount (lapIter (v - 1) Parity.blank) x = 0

/-- A change whose cell has the masked contact, the masked tail, and visit total three or seven over `[u, v)`. -/
def GapEightMaskedWitness (u v ρ : Nat) (q a : LatticeHalfEdge) : Prop :=
  NextLapChange u ρ q a ∧ MaskedContact u v ρ a.cell ∧
  MaskedTail v a.cell ∧
  (visitTotal u v a.cell = 3 ∨ visitTotal u v a.cell = 7)

/-! ## Changes on the lap after the first single pass -/

/-- The cell of a change has different tiles at `u + ρ + 1` and at `u`. -/
private theorem maskedWitnesses_tile_ne (u ρ : Nat) (q a : LatticeHalfEdge) (hc : NextLapChange u ρ q a) :
    tiling (lapIter (u + ρ + 1) Parity.blank) a.cell ≠ tiling (lapIter u Parity.blank) a.cell := by
  intro hT
  have hi : (tiling (lapIter u Parity.blank)).internal a =
      (tiling (lapIter (u + ρ + 1) Parity.blank)).internal a := by
    show (⟨a.cell, (tiling (lapIter u Parity.blank) a.cell).mate a.side⟩ : LatticeHalfEdge) =
      ⟨a.cell, (tiling (lapIter (u + ρ + 1) Parity.blank) a.cell).mate a.side⟩
    rw [hT]
  apply hc.2
  rw [hi]
  exact (onGamma_internal _ a).symm

/-- A mask cell keeps its symbol from `u` to `u + ρ`. -/
private theorem maskedWitnesses_symbol_quiet (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (ρ : Nat) (hρ : FirstSinglePass u v ρ) (x : Cell) (hm : returnMask u v x) :
    lapIter (u + ρ) Parity.blank x = lapIter u Parity.blank x :=
  symbol_const u x ρ (fun k hk => zero_below u v ρ hu hv h hρ k hk x hm)

/-- **The profile of a change**: its cell is a mask cell in a strictly positive row, passed once and exchanged at
`u + ρ`, and passed once at `u + ρ + 1`. -/
theorem masked_change_profile (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (q : LatticeHalfEdge) (ha : AboveLine q) (hd : labelDifference u v q = 1)
    (a : LatticeHalfEdge) (hc : NextLapChange u ρ q a) :
    MaskedContact u v ρ a.cell := by
  have hδ := labelDifference_admissible u v hu hv h
  have hqa : (tiling (lapIter u Parity.blank)).CurveConnected q a := hc.1.1
  have h1 : labelDifference u v ⟨a.cell, a.side⟩ = 1 := (hδ.constant_on_connected hqa).symm.trans hd
  have hT := maskedWitnesses_tile_ne u ρ q a hc
  -- the cell is in the mask
  have hm : returnMask u v a.cell := by
    apply Classical.byContradiction
    intro hm
    have hall : ∀ s : Side, labelDifference u v ⟨a.cell, s⟩ = 1 := by
      intro s
      apply Classical.byContradiction
      intro hs
      exact hm (betaExchange_changeMask_of_sides_ne hδ a.cell a.side s (by rw [h1]; exact fun e => hs e.symm))
    have hz : ∀ k, k < ρ + 1 → visitCount (lapIter (u + k) Parity.blank) a.cell = 0 := by
      intro k hk
      refine (visitCount_zero_iff _ _).mpr (fun s hs => ?_)
      have h0 := labelDifference_zero_on_gamma u v ρ hu hv h hρ k (by omega) ⟨a.cell, s⟩ hs
      rw [hall s] at h0
      exact parity_one_ne_zero h0
    have hsym : lapIter (u + ρ + 1) Parity.blank a.cell = lapIter u Parity.blank a.cell :=
      symbol_const u a.cell (ρ + 1) hz
    apply hT
    rw [tiling_apply, tiling_apply, hsym]
  -- hence exchanged, and passed once, at `u + ρ`
  have hquiet := maskedWitnesses_symbol_quiet u v hu hv h ρ hρ a.cell hm
  have hE : Exchanged (lapIter (u + ρ) Parity.blank) a.cell := by
    apply Classical.byContradiction
    intro hn
    apply hT
    rw [lapIter_succ', tiling_lap_of_not _ _ hn, tiling_apply, tiling_apply, hquiet]
  have hV : visitCount (lapIter (u + ρ) Parity.blank) a.cell = 1 := by
    rcases (exchanged_iff _ _).mp hE with ⟨e, _⟩ | e
    · exact e
    · exact absurd e (mask_not_double_at u v ρ hu hv h hρ a.cell hm)
  have hS : SinglePass u v ρ a.cell := ⟨hm, hV⟩
  -- passed once at `u + ρ + 1`
  have hVs : visitCount (lapIter (u + ρ + 1) Parity.blank) a.cell = 1 := by
    rcases visitCount_cases (lapIter (u + ρ + 1) Parity.blank) a.cell with e | e | e
    · have z := (visitCount_zero_iff _ _).mp e
      exact absurd ⟨fun g => absurd g (z a.side),
        fun g => absurd g (z ((tiling (lapIter u Parity.blank) a.cell).mate a.side))⟩ hc.2
    · exact e
    · have z := (visitCount_two_iff _ _).mp e
      exact absurd ⟨fun _ => z ((tiling (lapIter u Parity.blank) a.cell).mate a.side), fun _ => z a.side⟩ hc.2
  -- the row
  have hnm : ¬ MeetsLine (tiling (lapIter u Parity.blank)) q := by
    intro hl
    obtain ⟨hvis, hrot, hrec⟩ := (blankReturnDataEq_iff u v).mp h
    have z0 : labelDifference u v q = 0 :=
      (blank_returns_classification u v hu hv hvis hrot hrec).2.2.2.1 _ hl
    rw [hd] at z0
    exact parity_one_ne_zero z0
  have h0 : 0 ≤ a.cell.2 := (aboveLine_iff_of_connected_not_meetsLine _ hqa hnm).mpr ha
  refine ⟨?_, hS, hE, hVs⟩
  rcases (show a.cell.2 = 0 ∨ 1 ≤ a.cell.2 by omega) with e | e
  · have hcell : a.cell = (a.cell.1, 0) := Prod.ext rfl e
    exact absurd (hcell ▸ hS) (no_first_contact_gap_eight u v hu hv huv h ρ hρ hg a.cell.1)
  · exact e

/-- **Two changes in distinct cells**: if `q` is off `Γ` at `u + ρ + 1` while its `T_u`-component meets it, then
membership changes across arcs of that component in two distinct cells, each with the masked contact. -/
theorem two_masked_changes (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (q : LatticeHalfEdge) (ha : AboveLine q) (hd : labelDifference u v q = 1)
    (hoff : ¬ OnGamma (lapIter (u + ρ + 1) Parity.blank) q)
    (hH : ∃ b : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q b ∧
      OnGamma (lapIter (u + ρ + 1) Parity.blank) b) :
    ∃ a b : LatticeHalfEdge, a.cell ≠ b.cell ∧
      NextLapChange u ρ q a ∧ MaskedContact u v ρ a.cell ∧
      NextLapChange u ρ q b ∧ MaskedContact u v ρ b.cell := by
  have hδ := labelDifference_admissible u v hu hv h
  obtain ⟨g, hqg, hgΓ⟩ := hH
  obtain ⟨a, b, hca, hcb, hab⟩ := two_changing_arcs (tiling (lapIter u Parity.blank)) q
    (component_finite_at_return Parity.blank blank_blockAligned u q)
    (OnGamma (lapIter (u + ρ + 1) Parity.blank)) (fun c _ => onGamma_cross _ c)
    ⟨g, hqg, fun hi => hoff (hi.mp hgΓ)⟩
  have hma := masked_change_profile u v hu hv huv h ρ hρ hg q ha hd a hca
  have hmb := masked_change_profile u v hu hv huv h ρ hρ hg q ha hd b hcb
  refine ⟨a, b, fun hcell => ?_, hca, hma, hcb, hmb⟩
  have hm : labelDifference u v ⟨a.cell, (entryPair (oddColour a.cell)).1⟩ ≠
      labelDifference u v ⟨a.cell, (entryPair (oddColour a.cell)).2⟩ := hma.2.1.1
  -- one entry side of a mask cell lies outside the component
  have hout : ∃ s : Side, ¬ (tiling (lapIter u Parity.blank)).CurveConnected q ⟨a.cell, s⟩ := by
    apply Classical.byContradiction
    intro hno
    have hin : ∀ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected q ⟨a.cell, s⟩ := fun s =>
      Classical.byContradiction (fun hs => hno ⟨s, hs⟩)
    exact hm ((hδ.constant_on_connected (hin _)).symm.trans (hδ.constant_on_connected (hin _)))
  exact hab (at_most_one_component_arc_of_missing_side _ q a.cell hout a b hca.1 hcb.1 rfl hcell.symm)

/-! ## The final two laps and the visit total -/

/-- The symbol at `u` of a mask cell passed once and exchanged at `u + ρ` is odd. -/
private theorem maskedWitnesses_symbol_odd (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (ρ : Nat) (hρ : FirstSinglePass u v ρ) (x : Cell) (hx : SinglePass u v ρ x)
    (he : Exchanged (lapIter (u + ρ) Parity.blank) x) : (lapIter u Parity.blank x).val % 2 = 1 := by
  have pe := (exchanged_single_iff _ x hx.2).mp he
  rw [maskedWitnesses_symbol_quiet u v hu hv h ρ hρ x hx.1] at pe
  exact congrArg Fin.val pe

/-- The counter rises by one on a lap through the half-edge. -/
private theorem maskedWitnesses_countAt_on (t : Nat) (p : LatticeHalfEdge)
    (hp : OnGamma (lapIter t Parity.blank) p) : countAt (t + 1) p = countAt t p + 1 := by
  rw [countAt_step t p, (ind_one_iff t 0 p).mpr hp]

/-- The counter is unchanged on a lap avoiding the half-edge. -/
private theorem maskedWitnesses_countAt_off (t : Nat) (p : LatticeHalfEdge)
    (hp : ¬ OnGamma (lapIter t Parity.blank) p) : countAt (t + 1) p = countAt t p := by
  have st := countAt_step t p
  have l := ind_le_one t 0 p
  have n : ind t 0 p ≠ 1 := fun e => hp ((ind_one_iff t 0 p).mp e)
  omega

set_option linter.unusedVariables false in
/-- **The final two laps**: a mask cell passed once and exchanged at `u + ρ`, but not exchanged at `v − 1`, has odd
counters on all four sides at `v` and is unvisited at `v − 2` and `v − 1`. -/
theorem masked_final_two_laps (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (x : Cell) (hx : SinglePass u v ρ x)
    (he : Exchanged (lapIter (u + ρ) Parity.blank) x)
    (hn : ¬ Exchanged (lapIter (v - 1) Parity.blank) x) :
    MaskedTail v x := by
  have hodd := maskedWitnesses_symbol_odd u v hu hv h ρ hρ x hx he
  -- the symbol at `v` is even
  have hev : (lapIter v Parity.blank x).val % 2 = 0 := by
    rw [field_eq_toggle u v hu hv h, toggleOn_of _ hx.1, maskExchange_flip0_parity]
    omega
  have hpv : parity (lapIter v Parity.blank x) = 0 := Fin.ext hev
  -- no visit at `v − 1`
  have hL : visitCount (lapIter (v - 1) Parity.blank) x = 0 := by
    rcases visitCount_cases (lapIter (v - 1) Parity.blank) x with e | e | e
    · exact e
    · exfalso
      have hp0 : parity (lapIter (v - 1) Parity.blank x) = 0 :=
        (parity_cases _).resolve_right (fun e1 => hn ((exchanged_single_iff _ x e).mpr e1))
      have hvs : lapIter v Parity.blank = lapSymbols (lapIter (v - 1) Parity.blank) := by
        rw [← lapIter_succ']; congr 1; omega
      rw [hvs] at hpv
      change parity (lapIter (v - 1) Parity.blank x + increment (visitCount (lapIter (v - 1) Parity.blank) x)) = 0
        at hpv
      rw [e, parity_add, hp0, parity_increment_one] at hpv
      exact absurd hpv (by decide)
    · exact absurd (exchanged_of_double _ x e) hn
  -- a side used at `u + ρ` has an odd counter at `v`
  obtain ⟨d, hdΓ⟩ := (gammaCell_iff (lapIter (u + ρ) Parity.blank) x).mpr (by rw [hx.2]; decide)
  have hdv : countAt v ⟨x, d⟩ % 2 = 1 := by
    have hr := countAt_mod_two_on_gamma (u + ρ) ⟨x, d⟩ hdΓ
    have hc := congrArg Fin.val (historyParity_blank_const_off_gamma u ρ ⟨x, d⟩
      (fun m hm => (visitCount_zero_iff _ _).mp (zero_below u v ρ hu hv h hρ m hm x hx.1) d))
    rw [history_val, history_val] at hc
    have h0 := delta_val u v ⟨x, d⟩
    rw [labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ) ⟨x, d⟩ hdΓ] at h0
    have h0' : 0 = (countAt u ⟨x, d⟩ % 2 + countAt v ⟨x, d⟩ % 2) % 2 := h0
    omega
  -- hence so has every side, because the symbol at `v` is even
  have hτ : ∀ e : Side, ((stageCertificate Parity.blank blank_blockAligned v).τ ⟨x, e⟩).val =
      countAt v ⟨x, e⟩ % 2 := fun e =>
    (congrArg Fin.val (stageCertificate_eq_history Parity.blank blank_blockAligned v ⟨x, e⟩)).trans rfl
  have hall : ∀ e : Side, countAt v ⟨x, e⟩ % 2 = 1 := by
    intro e
    by_cases h1 : e = d
    · rw [h1]; exact hdv
    · by_cases h2 : e = (tiling (lapIter v Parity.blank) x).mate d
      · rw [← hτ e, h2, (stageCertificate Parity.blank blank_blockAligned v).mate_label x d, hτ d]
        exact hdv
      · have hce := (stageCertificate Parity.blank blank_blockAligned v).cell_equation_arcs x d e h1 h2
        rw [hpv] at hce
        have hce' := congrArg Fin.val hce
        rw [Fin.val_add, hτ d, hτ e] at hce'
        have hce'' : 0 = (countAt v ⟨x, d⟩ % 2 + countAt v ⟨x, e⟩ % 2) % 2 := hce'
        omega
  refine ⟨hall, (visitCount_zero_iff _ _).mpr (fun e hs => ?_), hL⟩
  have g := countAt_mod_two_on_gamma (v - 2) ⟨x, e⟩ hs
  have s1 := maskedWitnesses_countAt_on (v - 2) ⟨x, e⟩ hs
  rw [show v - 2 + 1 = v - 1 by omega] at s1
  have s2 := maskedWitnesses_countAt_off (v - 1) ⟨x, e⟩ ((visitCount_zero_iff _ _).mp hL e)
  rw [show v - 1 + 1 = v by omega] at s2
  have := hall e
  omega

/-- **The visit total**: if such a cell is passed once at `u + ρ + 1`, its visit total over `[u, v)` is three or
seven. Neither value is claimed to be attained. -/
theorem masked_visit_total (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (x : Cell) (hx : SinglePass u v ρ x)
    (he : Exchanged (lapIter (u + ρ) Parity.blank) x)
    (hn : ¬ Exchanged (lapIter (v - 1) Parity.blank) x)
    (hs : visitCount (lapIter (u + ρ + 1) Parity.blank) x = 1) :
    visitTotal u v x = 3 ∨ visitTotal u v x = 7 := by
  obtain ⟨_, h6, h7⟩ := masked_final_two_laps u v hu hv huv h ρ hρ hg x hx he hn
  have hodd := maskedWitnesses_symbol_odd u v hu hv h ρ hρ x hx he
  have hsum := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) x
  -- the total modulo four
  have su := blank_symbol_val_eq_visitTotal_mod_four u x
  have sv := blank_symbol_val_eq_visitTotal_mod_four v x
  rw [field_eq_toggle u v hu hv h, toggleOn_of _ hx.1, maskExchange_flip0_of_odd _ hodd] at sv
  -- the laps from `u + ρ` on
  have c := firstDeparture_visitTotal_const u x ρ (fun m hm => zero_below u v ρ hu hv h hρ m hm x hx.1)
  have hr := hx.2
  rw [show v - 2 = u + ρ + 6 by omega] at h6
  rw [show v - 1 = u + ρ + 7 by omega] at h7
  have step : ∀ k : Nat, blankVisitTotal (u + ρ + (k + 1)) x =
      blankVisitTotal (u + ρ + k) x + visitCount (lapIter (u + ρ + k) Parity.blank) x := fun k =>
    Parity.blankVisitTotal_succ (u + ρ + k) x
  have e0 : blankVisitTotal (u + ρ + 1) x =
      blankVisitTotal (u + ρ) x + visitCount (lapIter (u + ρ) Parity.blank) x := step 0
  have e1 : blankVisitTotal (u + ρ + 2) x =
      blankVisitTotal (u + ρ + 1) x + visitCount (lapIter (u + ρ + 1) Parity.blank) x := step 1
  have e2 : blankVisitTotal (u + ρ + 3) x =
      blankVisitTotal (u + ρ + 2) x + visitCount (lapIter (u + ρ + 2) Parity.blank) x := step 2
  have e3 : blankVisitTotal (u + ρ + 4) x =
      blankVisitTotal (u + ρ + 3) x + visitCount (lapIter (u + ρ + 3) Parity.blank) x := step 3
  have e4 : blankVisitTotal (u + ρ + 5) x =
      blankVisitTotal (u + ρ + 4) x + visitCount (lapIter (u + ρ + 4) Parity.blank) x := step 4
  have e5 : blankVisitTotal (u + ρ + 6) x =
      blankVisitTotal (u + ρ + 5) x + visitCount (lapIter (u + ρ + 5) Parity.blank) x := step 5
  have e6 : blankVisitTotal (u + ρ + 7) x =
      blankVisitTotal (u + ρ + 6) x + visitCount (lapIter (u + ρ + 6) Parity.blank) x := step 6
  have e7 : blankVisitTotal (u + ρ + 8) x =
      blankVisitTotal (u + ρ + 7) x + visitCount (lapIter (u + ρ + 7) Parity.blank) x := step 7
  have l2 := visitCount_le_two (lapIter (u + ρ + 2) Parity.blank) x
  have l3 := visitCount_le_two (lapIter (u + ρ + 3) Parity.blank) x
  have l4 := visitCount_le_two (lapIter (u + ρ + 4) Parity.blank) x
  have l5 := visitCount_le_two (lapIter (u + ρ + 5) Parity.blank) x
  have hvT : blankVisitTotal v x = blankVisitTotal (u + ρ + 8) x := by rw [hg]
  omega

/-! ## The β schedule -/

set_option linter.unusedVariables false in
/-- **Two masked witnesses**: under the β schedule at gap eight, if no return-mask cell is a `BetaExchangeWitness` and
the `T_u`-component of `⟨(i, 0), p⟩` meets `Γ` at `u + ρ + 1`, two changes in distinct cells each have the masked
contact, the masked tail, and visit total three or seven. -/
theorem beta_two_masked_witnesses (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p)
    (hNA : ¬ (∃ x : Cell, BetaExchangeWitness u v i p x ∧ returnMask u v x))
    (hH : ∃ b : LatticeHalfEdge,
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ b ∧
      OnGamma (lapIter (u + ρ + 1) Parity.blank) b) :
    ∃ a b : LatticeHalfEdge, a.cell ≠ b.cell ∧
      GapEightMaskedWitness u v ρ ⟨(i,0),p⟩ a ∧
      GapEightMaskedWitness u v ρ ⟨(i,0),p⟩ b := by
  have hoff : ¬ OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨(i, 0), p⟩ := fun hq => by
    have := ((hβ (u + ρ + 1) (by omega) (by omega)).1).mp hq
    omega
  obtain ⟨a, b, hab, hca, hma, hcb, hmb⟩ := two_masked_changes u v hu hv huv h ρ hρ hg ⟨(i, 0), p⟩
    (show (0 : Int) ≤ 0 from Int.le_refl 0) hd hoff hH
  have fin : ∀ c : LatticeHalfEdge, NextLapChange u ρ ⟨(i, 0), p⟩ c → MaskedContact u v ρ c.cell →
      GapEightMaskedWitness u v ρ ⟨(i, 0), p⟩ c := by
    intro c hc hm
    have hn : ¬ Exchanged (lapIter (v - 1) Parity.blank) c.cell := fun hE =>
      hNA ⟨c.cell, ⟨⟨c.side, hc.1.1⟩, hE⟩, hm.2.1.1⟩
    exact ⟨hc, hm, masked_final_two_laps u v hu hv huv h ρ hρ hg c.cell hm.2.1 hm.2.2.1 hn,
      masked_visit_total u v hu hv huv h ρ hρ hg c.cell hm.2.1 hm.2.2.1 hn hm.2.2.2⟩
  exact ⟨a, b, hab, fin a hca hma, fin b hcb hmb⟩

end TurmiteLean.Highways.PlateauRowZero
