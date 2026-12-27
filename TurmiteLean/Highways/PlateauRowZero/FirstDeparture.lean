import TurmiteLean.Highways.PlateauRowZero.MaskExchange

/-!
# The first departure from the base component, and first-visit bounds

For odd returns `u < v` of the blank LLRR start with equal return data (`BlankReturnDataEq u v`), write `T_t` for the
tiling of the field at `t`, `q = ⟨(i, 0), p⟩`, and `C` for the `T_u`-component of `q`.

* `beta_first_departure`: under the β schedule, if no return-mask cell is a `BetaExchangeWitness`, then some
  `T_{v−1}`-path from `q` to the axis edge first leaves `C` at a repairing step across a cell that is off the mask,
  exchanged at `v − 1`, and has label difference one on all four sides (`BetaDeparture`).
* `intermediary_profile`: the counters of any off-mask cell exchanged at `v − 1` with label difference one on every side.
* `intermediary_first_visit`: the first visit to such a cell in `[u, v)` is at an even `t` with `u + ρ < t ≤ v − 3`.
* `beta_first_departure_window`: the three statements at one cell, with the offsets left by the gap cap.

**Route.** Induct along the `T_{v−1}`-path from `q` to the axis edge, keeping either a certified prefix inside `C`
(`DeparturePrefix`) or an exit with a `T_{v−1}`-connection from its far end to the current half-edge. Segment steps stay
in `C`. The label difference is one on `C` and zero at the axis edge, so the prefix alternative fails at the end.

The order of steps on this path (one lap, `v − 1`) is unrelated to the chronological first visit to the cell.

**Not claimed**: that the departure is unique, that any listed offset is attained, or that the β schedule, or the
absence of a masked witness, is possible or impossible.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## Definitions -/

/-- A finite `T_{v−1}`-path from `q` all of whose half-edges lie in the `T_u`-component of `q`. -/
inductive DeparturePrefix (u v : Nat) (q : LatticeHalfEdge) : LatticeHalfEdge → Prop where
  | refl : DeparturePrefix u v q q
  | segment {a : LatticeHalfEdge} : DeparturePrefix u v q a →
      (tiling (lapIter u Parity.blank)).CurveConnected q (cross a) →
      DeparturePrefix u v q (cross a)
  | repairing {a : LatticeHalfEdge} : DeparturePrefix u v q a →
      (tiling (lapIter u Parity.blank)).CurveConnected q
        ((tiling (lapIter (v - 1) Parity.blank)).internal a) →
      DeparturePrefix u v q ((tiling (lapIter (v - 1) Parity.blank)).internal a)

/-- The first step out of the `T_u`-component of `⟨(i, 0), p⟩` on a `T_{v−1}`-path to the axis edge: it runs from `a`
across the off-mask cell `a.cell`, exchanged at `v − 1`, with label difference one on every side. -/
def BetaDeparture (u v : Nat) (i : Int) (p : Side) (a : LatticeHalfEdge) : Prop :=
  let q : LatticeHalfEdge := ⟨(i,0),p⟩
  let T := tiling (lapIter u Parity.blank)
  let L := tiling (lapIter (v - 1) Parity.blank)
  let b := L.internal a
  DeparturePrefix u v q a ∧ T.CurveConnected q a ∧
  ¬ T.CurveConnected q b ∧ ¬ T.CurveConnected a b ∧
  L.CurveConnected b axisEdge ∧
  BetaExchangeWitness u v i p a.cell ∧ ¬ returnMask u v a.cell ∧
  (∀ s : Side, labelDifference u v ⟨a.cell,s⟩ = 1)

/-- The symbol, history, weight and visit-total data of an intermediary cell, unvisited on laps `[u, u + ρ]`. -/
def IntermediaryProfile (u v ρ : Nat) (x : Cell) : Prop :=
  (lapIter u Parity.blank x).val % 2 = 0 ∧
  (∀ s : Side, historyParity Parity.blank blank_blockAligned u ⟨x,s⟩ = 0 ∧
    historyParity Parity.blank blank_blockAligned v ⟨x,s⟩ = 1 ∧
    edgeWeight u v ⟨x,s⟩ % 2 = 1) ∧
  4 ≤ visitTotal u v x ∧ visitTotal u v x % 4 = 0 ∧
  (∀ k : Nat, k ≤ ρ → visitCount (lapIter (u + k) Parity.blank) x = 0)

/-- `t` is the first lap from `u` on that visits `x`; it is even and lies in `(u + ρ, v − 3]`. -/
def IntermediaryFirstVisit (u v ρ : Nat) (x : Cell) (t : Nat) : Prop :=
  u + ρ < t ∧ t + 3 ≤ v ∧ t % 2 = 0 ∧
  0 < visitCount (lapIter t Parity.blank) x ∧
  (∀ j : Nat, u ≤ j → j < t → visitCount (lapIter j Parity.blank) x = 0)

/-! ## Target 1 -/

/-- A `T_{v−1}`-arc whose two ends are not joined in `T_u` lies in a cell exchanged at `v − 1`. -/
theorem firstDeparture_exchanged_of_not_connected (u v : Nat) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (a : LatticeHalfEdge)
    (hn : ¬ (tiling (lapIter u Parity.blank)).CurveConnected a
      ((tiling (lapIter (v - 1) Parity.blank)).internal a)) :
    Exchanged (lapIter (v - 1) Parity.blank) a.cell := by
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
  apply hn
  rw [hi]
  exact .repairing (.refl a)

set_option linter.unusedVariables false in
/-- **The first departure**: under the β schedule, if no return-mask cell is a β exchange witness, some `T_{v−1}`-path
from `⟨(i, 0), p⟩` to the axis edge first leaves the `T_u`-component across an off-mask exchanged cell. -/
theorem beta_first_departure (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p)
    (hNA : ¬ (∃ x : Cell, BetaExchangeWitness u v i p x ∧ returnMask u v x)) :
    ∃ a : LatticeHalfEdge, BetaDeparture u v i p a := by
  have hδ := labelDifference_admissible u v hu hv h
  have hq : OnGamma (lapIter (v - 1) Parity.blank) ⟨(i, 0), p⟩ :=
    ((hβ (v - 1) (by omega) (by omega)).1).mpr (by omega)
  have hc : (tiling (lapIter (v - 1) Parity.blank)).curveGraph.Connected ⟨(i, 0), p⟩ axisEdge :=
    (tiling (lapIter (v - 1) Parity.blank)).curveGraph.connected_symm hq
  have key : ∀ z : LatticeHalfEdge,
      (tiling (lapIter (v - 1) Parity.blank)).curveGraph.Connected ⟨(i, 0), p⟩ z →
      (DeparturePrefix u v ⟨(i, 0), p⟩ z ∧ (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i, 0), p⟩ z) ∨
      ∃ a : LatticeHalfEdge, DeparturePrefix u v ⟨(i, 0), p⟩ a ∧
        (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i, 0), p⟩ a ∧
        ¬ (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i, 0), p⟩
          ((tiling (lapIter (v - 1) Parity.blank)).internal a) ∧
        (tiling (lapIter (v - 1) Parity.blank)).CurveConnected
          ((tiling (lapIter (v - 1) Parity.blank)).internal a) z := by
    intro z hz
    induction hz with
    | refl => exact Or.inl ⟨.refl, .refl _⟩
    | @segment c _ ih =>
      rcases ih with ⟨hP, hT⟩ | ⟨a, hP, hT, hn, hL⟩
      · have hT' : (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i, 0), p⟩ (cross c) := .segment hT
        exact Or.inl ⟨.segment hP hT', hT'⟩
      · exact Or.inr ⟨a, hP, hT, hn, .segment hL⟩
    | @repairing c _ ih =>
      rcases ih with ⟨hP, hT⟩ | ⟨a, hP, hT, hn, hL⟩
      · by_cases hb : (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i, 0), p⟩
            ((tiling (lapIter (v - 1) Parity.blank)).internal c)
        · exact Or.inl ⟨.repairing hP hb, hb⟩
        · exact Or.inr ⟨c, hP, hT, hb, .refl _⟩
      · exact Or.inr ⟨a, hP, hT, hn, .repairing hL⟩
  rcases key axisEdge hc with ⟨_, hT⟩ | ⟨a, hP, hT, hn, hL⟩
  · have h1 : labelDifference u v axisEdge = 1 := (hδ.constant_on_connected hT).symm.trans hd
    have h0 : labelDifference u v axisEdge = 0 := delta_south u v hu hv h 0
    rw [h0] at h1
    exact absurd h1.symm parity_one_ne_zero
  · have hab : ¬ (tiling (lapIter u Parity.blank)).CurveConnected a
        ((tiling (lapIter (v - 1) Parity.blank)).internal a) := fun e =>
      hn ((tiling (lapIter u Parity.blank)).curveGraph.connected_trans hT e)
    have hW : BetaExchangeWitness u v i p a.cell :=
      ⟨⟨a.side, hT⟩, firstDeparture_exchanged_of_not_connected u v hv h a hab⟩
    have hm : ¬ returnMask u v a.cell := fun hm => hNA ⟨a.cell, hW, hm⟩
    have ha : labelDifference u v ⟨a.cell, a.side⟩ = 1 := (hδ.constant_on_connected hT).symm.trans hd
    refine ⟨a, hP, hT, hn, hab, hL, hW, hm, fun s => ?_⟩
    apply Classical.byContradiction
    intro hs
    exact hm (betaExchange_changeMask_of_sides_ne hδ a.cell a.side s (by rw [ha]; exact fun e => hs e.symm))

/-! ## Target 2 -/

/-- **The intermediary profile**, in any row: an off-mask cell exchanged at `v − 1` with label difference one on every
side has an even symbol at `u`, history zero at `u` and one at `v`, odd edge weights, a positive visit total divisible
by four, and no visit on laps `[u, u + ρ]`. -/
theorem intermediary_profile (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ)
    (x : Cell) (hm : ¬ returnMask u v x)
    (hE : Exchanged (lapIter (v - 1) Parity.blank) x)
    (hd : ∀ s : Side, labelDifference u v ⟨x,s⟩ = 1) :
    IntermediaryProfile u v ρ x := by
  refine ⟨(final_exchange_parity u v hu hv huv h x hE).2.mp hm, fun s => ?_,
    (final_exchange_min_visits u v hu hv huv h x hE).2 hm,
    (final_exchange_mod_four u v hu hv huv h x hE).2 hm, fun k hk => ?_⟩
  · have hHv := (final_exchange_history_even v hv x hE).1 s
    have cv := congrArg Fin.val hHv
    rw [history_val] at cv
    have cv' : countAt v ⟨x, s⟩ % 2 = 1 := cv
    have dv := delta_val u v ⟨x, s⟩
    rw [hd s] at dv
    have dv' : 1 = (countAt u ⟨x, s⟩ % 2 + countAt v ⟨x, s⟩ % 2) % 2 := dv
    have hw := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨x, s⟩
    refine ⟨Fin.ext ?_, hHv, by omega⟩
    rw [history_val]
    show countAt u ⟨x, s⟩ % 2 = 0
    omega
  · refine (visitCount_zero_iff _ _).mpr (fun s hs => ?_)
    have h0 := labelDifference_zero_on_gamma u v ρ hu hv h hρ k hk ⟨x, s⟩ hs
    rw [hd s] at h0
    exact parity_one_ne_zero h0

/-! ## Target 3 -/

/-- The visit total is unchanged over laps that do not visit the cell. -/
theorem firstDeparture_visitTotal_const (u : Nat) (x : Cell) :
    ∀ n : Nat, (∀ m, m < n → visitCount (lapIter (u + m) Parity.blank) x = 0) →
      blankVisitTotal (u + n) x = blankVisitTotal u x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hz
    have e := Parity.blankVisitTotal_succ (u + n) x
    rw [hz n (by omega), ih (fun m hm => hz m (by omega))] at e
    exact e

/-- **The first visit to an intermediary cell** from `u` on is at an even lap in `(u + ρ, v − 3]`. -/
theorem intermediary_first_visit (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ)
    (x : Cell) (hm : ¬ returnMask u v x)
    (hE : Exchanged (lapIter (v - 1) Parity.blank) x)
    (hd : ∀ s : Side, labelDifference u v ⟨x,s⟩ = 1) :
    ∃ t : Nat, IntermediaryFirstVisit u v ρ x t := by
  obtain ⟨_, hH, h4, _, hq⟩ := intermediary_profile u v hu hv huv h ρ hρ x hm hE hd
  have hvis : 0 < visitCount (lapIter (v - 1) Parity.blank) x :=
    Nat.pos_of_ne_zero (fun e => not_exchanged_of_zero _ _ e hE)
  obtain ⟨t, htv, ⟨hut, hpos⟩, hmin⟩ :=
    exists_first (fun j => u ≤ j ∧ 0 < visitCount (lapIter j Parity.blank) x) (v - 1)
      ⟨v - 1, Nat.le_refl _, by omega, hvis⟩
  have hz : ∀ j : Nat, u ≤ j → j < t → visitCount (lapIter j Parity.blank) x = 0 := fun j h1 h2 =>
    Nat.eq_zero_of_not_pos (fun hp => hmin j h2 ⟨h1, hp⟩)
  have hlow : u + ρ < t := by
    apply Classical.byContradiction
    intro hle
    have e := hq (t - u) (by omega)
    rw [show u + (t - u) = t by omega] at e
    omega
  have hev : t % 2 = 0 := by
    obtain ⟨s, hs⟩ := (gammaCell_iff (lapIter t Parity.blank) x).mpr hpos
    have hc := historyParity_blank_const_off_gamma u (t - u) ⟨x, s⟩
      (fun m hm' => (visitCount_zero_iff _ _).mp (hz (u + m) (by omega) (by omega)) s)
    rw [show u + (t - u) = t by omega] at hc
    have e := congrArg Fin.val (hc.trans (hH s).1)
    rw [history_val] at e
    have e' : countAt t ⟨x, s⟩ % 2 = 0 := e
    have g := countAt_mod_two_on_gamma t ⟨x, s⟩ hs
    omega
  have hne : t ≠ v - 1 := by
    intro e
    have c := firstDeparture_visitTotal_const u x (v - 1 - u) (fun m hm' => hz (u + m) (by omega) (by omega))
    rw [show u + (v - 1 - u) = v - 1 by omega] at c
    have s := Parity.blankVisitTotal_succ (v - 1) x
    rw [show v - 1 + 1 = v by omega] at s
    have l := visitCount_le_two (lapIter (v - 1) Parity.blank) x
    have a := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) x
    omega
  exact ⟨t, hlow, by omega, hev, hpos, hz⟩

/-! ## Target 4 -/

/-- **The departure window**: the cell of the first departure lies in a positive row, has the intermediary profile, and
is first visited at one of the listed laps. The offsets are necessary alternatives; none is claimed to occur. -/
theorem beta_first_departure_window (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p)
    (hNA : ¬ (∃ x : Cell, BetaExchangeWitness u v i p x ∧ returnMask u v x)) :
    ∃ (a : LatticeHalfEdge) (t : Nat), BetaDeparture u v i p a ∧
      1 ≤ a.cell.2 ∧ IntermediaryProfile u v ρ a.cell ∧
      IntermediaryFirstVisit u v ρ a.cell t ∧
      ((v = u + ρ + 7 ∧ (t + 5 = v ∨ t + 3 = v)) ∨
       (v = u + ρ + 8 ∧ (t + 7 = v ∨ t + 5 = v ∨ t + 3 = v))) := by
  obtain ⟨a, hD⟩ := beta_first_departure u v hu hv huv h ρ hρ hg i hX p hp hd hβ hNA
  obtain ⟨_, _, _, _, _, hW, hm, hl⟩ := id hD
  obtain ⟨t, hF⟩ := intermediary_first_visit u v hu hv huv h ρ hρ a.cell hm hW.2 hl
  have g7 := five_visit_gap_ge_seven_core u v hu hv huv h ρ hρ i hX
  obtain ⟨h1, h2, h3, _, _⟩ := id hF
  exact ⟨a, t, hD, (beta_exchange_profile u v hu hv huv h ρ hρ hg i hX p hp hd hβ a.cell hW).1,
    intermediary_profile u v hu hv huv h ρ hρ a.cell hm hW.2 hl, hF, by omega⟩

end TurmiteLean.Highways.PlateauRowZero
