import TurmiteLean.Highways.PlateauRowZero.BetaDelta
import TurmiteLean.Parity.ContactParity
import TurmiteLean.Parity.SymmetricPair

/-!
# The positive-row exchange witness of the β schedule

Under the binders of `five_visit_beta_delta` and the β branch `BetaSchedule u v i p`, the supporting side
`q = ⟨(i, 0), p⟩` lies on Γ at `v − 1` but not at `v`; so some cell `z` of the `T_u`-component of `q` is exchanged by
the lap at `v − 1` (`beta_exchange_exists`). The profile and gap results describe any such witness.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-- **A β exchange witness**: a cell `z` incident (on some side) to the `T_u`-component of `⟨(i, 0), p⟩` and exchanged
by the lap at `v − 1`. -/
def BetaExchangeWitness (u v : Nat) (i : Int) (p : Side) (z : Cell) : Prop :=
  (∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ ⟨z,s⟩) ∧
  Exchanged (lapIter (v - 1) Parity.blank) z

/-! ## Target 1 -/

set_option linter.unusedVariables false in
/-- **Some cell of the base component of `q` is exchanged at `v − 1`.** -/
theorem beta_exchange_exists (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p) :
    ∃ z : Cell, BetaExchangeWitness u v i p z := by
  -- q is on Γ at v − 1
  have hq1 : OnGamma (lapIter (v - 1) Parity.blank) ⟨(i, 0), p⟩ :=
    ((hβ (v - 1) (by omega) (by omega)).1).mpr (by omega)
  -- T_v = T_u
  have hT : tiling (lapIter v Parity.blank) = tiling (lapIter u Parity.blank) :=
    tiling_eq_of_rotor (h.2.1)
  -- q is off Γ at u, hence at v
  have hz0 := returnMask_visitCount_zero u v hu hv h (i, 0) hX.1
  have hoffu : ¬ OnGamma (lapIter u Parity.blank) ⟨(i, 0), p⟩ :=
    (visitCount_zero_iff _ _).mp hz0 p
  have hoffv : ¬ OnGamma (lapIter v Parity.blank) ⟨(i, 0), p⟩ := by
    rw [onGamma_eq_of_tiling hT]; exact hoffu
  have hvs : lapIter v Parity.blank = lapSymbols (lapIter (v - 1) Parity.blank) := by
    rw [← lapIter_succ']; congr 1; omega
  refine Classical.byContradiction (fun hne => ?_)
  have hagree : ∀ r : LatticeHalfEdge, (tiling (lapIter v Parity.blank)).CurveConnected ⟨(i, 0), p⟩ r →
      (tiling (lapIter (v - 1) Parity.blank)) r.cell = (tiling (lapIter v Parity.blank)) r.cell := by
    intro r hr
    have hr' : (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i, 0), p⟩ ⟨r.cell, r.side⟩ := by
      rw [← hT]; exact hr
    have hnx : ¬ Exchanged (lapIter (v - 1) Parity.blank) r.cell :=
      fun hx => hne ⟨r.cell, ⟨r.side, hr'⟩, hx⟩
    rw [hvs, tiling_lap_of_not _ _ hnx]
  have cia := connected_iff_of_agree (tiling (lapIter v Parity.blank)) (tiling (lapIter (v - 1) Parity.blank))
    ⟨(i, 0), p⟩ hagree axisEdge
  have c1 : (tiling (lapIter (v - 1) Parity.blank)).CurveConnected ⟨(i, 0), p⟩ axisEdge :=
    (tiling (lapIter (v - 1) Parity.blank)).curveGraph.connected_symm hq1
  have c2 := cia.mp c1
  exact hoffv ((tiling (lapIter v Parity.blank)).curveGraph.connected_symm c2)

/-! ## Local helpers (reproved; the originals elsewhere are private) -/

/-- An admissible δ takes one value on each tile arc. -/
theorem betaExchange_arcEntry_label_eq {σ : SymbolField} {V : Cell → Bool} {δ : Labels}
    (hδ : AdmissibleChange σ V δ) (x : Cell) (s : Side) :
    δ ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ = δ ⟨x, s⟩ := by
  rcases arcEntry_mem (oddColour x) (tiling σ x) s with e | e
  · rw [e]
  · rw [e]
    exact hδ.arc_constant ⟨x, s⟩

/-- Two sides of a cell with different admissible δ put the cell in the mask. -/
theorem betaExchange_changeMask_of_sides_ne {σ : SymbolField} {V : Cell → Bool} {δ : Labels}
    (hδ : AdmissibleChange σ V δ) (x : Cell) (s₁ s : Side) (hne : δ ⟨x, s₁⟩ ≠ δ ⟨x, s⟩) : changeMask δ x := by
  have hu : s ≠ s₁ := by
    intro e
    rw [e] at hne
    exact hne rfl
  have hm : s ≠ (tiling σ x).mate s₁ := by
    intro e
    rw [e] at hne
    exact hne (hδ.arc_constant ⟨x, s₁⟩).symm
  have a₁ := betaExchange_arcEntry_label_eq hδ x s₁
  have a₂ := betaExchange_arcEntry_label_eq hδ x s
  show δ ⟨x, (entryPair (oddColour x)).1⟩ ≠ δ ⟨x, (entryPair (oddColour x)).2⟩
  rcases arcEntry_pair (oddColour x) (tiling σ x) s₁ s hu hm with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁] at a₁
    rw [e₂] at a₂
    rw [a₁, a₂]
    exact hne
  · rw [e₁] at a₁
    rw [e₂] at a₂
    rw [a₁, a₂]
    exact fun e => hne e.symm

/-! ## Target 2 -/

set_option linter.unusedVariables false in
/-- **The profile of a β exchange witness**: positive row, history one at `v` and `1 + Δ` at `u` on every side,
unvisited on laps `[u, u + ρ)`, and an earlier exchange in `[u + ρ, v − 2]`. -/
theorem beta_exchange_profile (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p) :
    ∀ z : Cell, BetaExchangeWitness u v i p z →
      1 ≤ z.2 ∧
      (∀ s : Side, historyParity Parity.blank blank_blockAligned v ⟨z,s⟩ = 1 ∧
        historyParity Parity.blank blank_blockAligned u ⟨z,s⟩ = 1 + labelDifference u v ⟨z,s⟩) ∧
      (∀ k : Nat, k < ρ → visitCount (lapIter (u + k) Parity.blank) z = 0) ∧
      (∃ t : Nat, u + ρ ≤ t ∧ t + 2 ≤ v ∧ Exchanged (lapIter t Parity.blank) z) := by
  intro ⟨j, w⟩ ⟨⟨s₀, hc⟩, hE⟩
  have hδ := labelDifference_admissible u v hu hv h
  have h₁ : labelDifference u v ⟨(j, w), s₀⟩ = 1 := (hδ.constant_on_connected hc).symm.trans hd
  -- the visit at v − 1 and the history at v
  have hvis : 0 < visitCount (lapIter (v - 1) Parity.blank) (j, w) := by
    rcases Nat.eq_zero_or_pos (visitCount (lapIter (v - 1) Parity.blank) (j, w)) with e | e
    · exact absurd hE (not_exchanged_of_zero _ _ e)
    · exact e
  have hgc : GammaCells Parity.blank (v - 1) (j, w) := (gammaCell_iff _ _).mpr hvis
  have hHv : ∀ s : Side, historyParity Parity.blank blank_blockAligned v ⟨(j, w), s⟩ = 1 := by
    intro s
    have e := historyParity_succ_gammaCell Parity.blank blank_blockAligned (v - 1) (j, w) hgc s
    rw [show v - 1 + 1 = v by omega] at e
    rw [e, ite_eq_left (Or.inl hE)]
    exact Fin.ext (show v % 2 = 1 by omega)
  have hHu : ∀ s : Side, historyParity Parity.blank blank_blockAligned u ⟨(j, w), s⟩ =
      1 + labelDifference u v ⟨(j, w), s⟩ := by
    intro s
    have hv1 := hHv s
    simp only [labelDifference]
    rw [hv1]
    generalize historyParity Parity.blank blank_blockAligned u ⟨(j, w), s⟩ = a
    revert a
    decide
  -- the row is nonnegative
  have hnm : ¬ MeetsLine (tiling (lapIter u Parity.blank)) ⟨(i, 0), p⟩ := by
    intro hm
    obtain ⟨hV, hrot, hrec⟩ := (blankReturnDataEq_iff u v).mp h
    have z0 : labelDifference u v ⟨(i, 0), p⟩ = 0 :=
      (blank_returns_classification u v hu hv hV hrot hrec).2.2.2.1 _ hm
    rw [hd] at z0
    exact parity_one_ne_zero z0
  have hab := aboveLine_iff_of_connected_not_meetsLine _ hc hnm
  have h0 : 0 ≤ w := hab.mpr (show (0 : Int) ≤ 0 from Int.le_refl 0)
  -- and not zero
  have hz1 : 1 ≤ w := by
    rcases (show w = 0 ∨ 1 ≤ w by omega) with e | e
    · exfalso
      subst e
      have hds := delta_south u v hu hv h j
      have hm : returnMask u v (j, 0) := betaExchange_changeMask_of_sides_ne hδ (j, 0) s₀ Side.south
        (by rw [h₁, hds]; exact parity_one_ne_zero)
      have hs := history_south_zero_u u v hu hv h j hm
      have hu' := hHu Side.south
      rw [hds] at hu'
      have hv' := congrArg Fin.val hu'
      rw [history_val] at hv'
      rw [hs] at hv'
      exact absurd hv' (by decide)
    · exact e
  -- quiet before u + ρ
  have hq0 : ∀ k, k < ρ → visitCount (lapIter (u + k) Parity.blank) (j, w) = 0 := by
    intro k hk
    apply Classical.byContradiction
    intro hne
    obtain ⟨s, hs⟩ := (gammaCell_iff (lapIter (u + k) Parity.blank) (j, w)).mpr (Nat.pos_of_ne_zero hne)
    have h₀ := labelDifference_zero_on_gamma u v ρ hu hv h hρ k (Nat.le_of_lt hk) ⟨(j, w), s⟩ hs
    have hm : returnMask u v (j, w) := betaExchange_changeMask_of_sides_ne hδ (j, w) s₀ s
      (by rw [h₁, h₀]; exact parity_one_ne_zero)
    exact hne (zero_below u v ρ hu hv h hρ k hk (j, w) hm)
  -- an earlier exchange
  have hex : ∃ t, u + ρ ≤ t ∧ t + 2 ≤ v ∧ Exchanged (lapIter t Parity.blank) (j, w) := by
    refine Classical.byContradiction (fun hne => ?_)
    have step : ∀ t, u ≤ t → t + 2 ≤ v → ¬ Exchanged (lapIter t Parity.blank) (j, w) := by
      intro t h1 h2 hx
      rcases (show t < u + ρ ∨ u + ρ ≤ t by omega) with e | e
      · have z := hq0 (t - u) (by omega)
        rw [show u + (t - u) = t by omega] at z
        exact not_exchanged_of_zero _ _ z hx
      · exact hne ⟨t, e, h2, hx⟩
    have rot : ∀ m, u + m + 1 ≤ v →
        rotorOf (lapIter (u + m) Parity.blank (j, w)) = rotorOf (lapIter u Parity.blank (j, w)) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have nx := step (u + m) (by omega) (by omega)
        have e1 : rotorOf (lapSymbols (lapIter (u + m) Parity.blank) (j, w)) =
            rotorOf (lapIter (u + m) Parity.blank (j, w)) :=
          Classical.byContradiction (fun hne' => nx hne')
        rw [show u + (m + 1) = (u + m) + 1 by omega, lapIter_succ', e1]
        exact ih (by omega)
    have r1 := rot (v - 1 - u) (by omega)
    rw [show u + (v - 1 - u) = v - 1 by omega] at r1
    refine hE ?_
    show rotorOf (lapSymbols (lapIter (v - 1) Parity.blank) (j, w)) = rotorOf (lapIter (v - 1) Parity.blank (j, w))
    rw [← lapIter_succ', show v - 1 + 1 = v by omega, r1]
    exact h.2.1 (j, w)
  exact ⟨hz1, fun s => ⟨hHv s, hHu s⟩, hq0, hex⟩

/-! ## Target 3 -/

set_option linter.unusedVariables false in
/-- **Gap seven**: a β exchange witness is untouched at `u + ρ` and its earlier exchange is in `[u + ρ + 1, v − 2]`. -/
theorem beta_exchange_gap_seven (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg7 : v = u + ρ + 7)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p) :
    ∀ z : Cell, BetaExchangeWitness u v i p z →
      visitCount (lapIter (u + ρ) Parity.blank) z = 0 ∧
      (∃ t : Nat, u + ρ + 1 ≤ t ∧ t + 2 ≤ v ∧ Exchanged (lapIter t Parity.blank) z) := by
  intro z hW
  obtain ⟨_, hHu, hq0, ⟨t, ht1, ht2, htE⟩⟩ :=
    beta_exchange_profile u v hu hv huv h ρ hρ (by omega) i hX p hp hd hβ z hW
  have hV0 : visitCount (lapIter (u + ρ) Parity.blank) z = 0 := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨s, hs⟩ := (gammaCell_iff _ z).mpr (Nat.pos_of_ne_zero hne)
    have h₀ := labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ) ⟨z, s⟩ hs
    have hH := (hHu s).2
    rw [h₀] at hH
    have hc := historyParity_blank_const_off_gamma u ρ ⟨z, s⟩
      (fun m hm => (visitCount_zero_iff _ _).mp (hq0 m hm) s)
    have cm := countAt_mod_two_on_gamma (u + ρ) ⟨z, s⟩ hs
    have hv' := congrArg Fin.val (hc.trans hH)
    rw [history_val] at hv'
    have e10 : ((1 : Parity) + 0).val = 1 := by decide
    rw [e10] at hv'
    omega
  refine ⟨hV0, t, ?_, ht2, htE⟩
  rcases (show t = u + ρ ∨ u + ρ + 1 ≤ t by omega) with e | e
  · subst e
    exact absurd htE (not_exchanged_of_zero _ _ hV0)
  · exact e

/-! ## Target 4 -/

set_option linter.unusedVariables false in
/-- **Gap eight**: a β exchange witness is visited at `u + ρ` exactly when it is exchanged there; then it is a single
pass with odd initial symbol, and its sides on Γ at `u + ρ` are exactly its sides of label difference zero. -/
theorem beta_exchange_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg8 : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1)
    (hβ : BetaSchedule u v i p) :
    ∀ z : Cell, BetaExchangeWitness u v i p z →
      (0 < visitCount (lapIter (u + ρ) Parity.blank) z ↔ Exchanged (lapIter (u + ρ) Parity.blank) z) ∧
      (Exchanged (lapIter (u + ρ) Parity.blank) z →
        SinglePass u v ρ z ∧
        (lapIter u Parity.blank z).val % 2 = 1 ∧
        (∀ s : Side, OnGamma (lapIter (u + ρ) Parity.blank) ⟨z,s⟩ ↔ labelDifference u v ⟨z,s⟩ = 0)) := by
  intro z hW
  obtain ⟨_, hHu, hq0, _⟩ := beta_exchange_profile u v hu hv huv h ρ hρ (by omega) i hX p hp hd hβ z hW
  obtain ⟨⟨s₀, hc⟩, _⟩ := hW
  have hδ := labelDifference_admissible u v hu hv h
  have h₁ : labelDifference u v ⟨z, s₀⟩ = 1 := (hδ.constant_on_connected hc).symm.trans hd
  have hconst : ∀ s : Side, historyParity Parity.blank blank_blockAligned (u + ρ) ⟨z, s⟩ =
      historyParity Parity.blank blank_blockAligned u ⟨z, s⟩ := fun s =>
    historyParity_blank_const_off_gamma u ρ ⟨z, s⟩ (fun m hm => (visitCount_zero_iff _ _).mp (hq0 m hm) s)
  have hstep : ∀ s : Side, ¬ OnGamma (lapIter (u + ρ) Parity.blank) ⟨z, s⟩ →
      historyParity Parity.blank blank_blockAligned (u + ρ + 1) ⟨z, s⟩ =
        historyParity Parity.blank blank_blockAligned (u + ρ) ⟨z, s⟩ := fun s hs =>
    historyParity_blank_const_off_gamma (u + ρ) 1 ⟨z, s⟩ (fun m hm => by
      have e : m = 0 := by omega
      subst e
      exact hs)
  have hnp1 : natParity (u + ρ + 1) = 0 := Fin.ext (show (u + ρ + 1) % 2 = 0 by omega)
  have hnp0 : natParity (u + ρ) = 1 := Fin.ext (show (u + ρ) % 2 = 1 by omega)
  have hoff0 : ¬ OnGamma (lapIter (u + ρ) Parity.blank) ⟨z, s₀⟩ := by
    intro hs
    have e := labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ) ⟨z, s₀⟩ hs
    rw [h₁] at e
    exact parity_one_ne_zero e
  have hH0 : historyParity Parity.blank blank_blockAligned (u + ρ) ⟨z, s₀⟩ = 0 := by
    rw [hconst s₀, (hHu s₀).2, h₁]
    decide
  have fwd : 0 < visitCount (lapIter (u + ρ) Parity.blank) z → Exchanged (lapIter (u + ρ) Parity.blank) z := by
    intro hpos
    apply Classical.byContradiction
    intro hnx
    have e := historyParity_succ_gammaCell Parity.blank blank_blockAligned (u + ρ) z
      ((gammaCell_iff _ _).mpr hpos) s₀
    rw [ite_eq_right (fun hh => hh.elim hnx hoff0), hnp0, hstep s₀ hoff0, hH0] at e
    exact absurd e (by decide)
  have bwd : Exchanged (lapIter (u + ρ) Parity.blank) z → 0 < visitCount (lapIter (u + ρ) Parity.blank) z := by
    intro hx
    rcases Nat.eq_zero_or_pos (visitCount (lapIter (u + ρ) Parity.blank) z) with e | e
    · exact absurd hx (not_exchanged_of_zero _ _ e)
    · exact e
  refine ⟨⟨fwd, bwd⟩, fun hx => ?_⟩
  have hpos := bwd hx
  obtain ⟨s, hs⟩ := (gammaCell_iff _ z).mpr hpos
  have h₀ := labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ) ⟨z, s⟩ hs
  have hm : returnMask u v z := betaExchange_changeMask_of_sides_ne hδ z s₀ s
    (by rw [h₁, h₀]; exact parity_one_ne_zero)
  have hsp : SinglePass u v ρ z := (mask_positive_iff_singlePass u v ρ hu hv h hρ z).mp ⟨hm, hpos⟩
  refine ⟨hsp, ?_, ?_⟩
  · have pe := (exchanged_single_iff _ z hsp.2).mp hx
    have sc := symbol_const u z ρ (fun k hk => hq0 k hk)
    rw [sc] at pe
    exact congrArg Fin.val pe
  · intro s'
    constructor
    · intro hs'
      exact labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ) ⟨z, s'⟩ hs'
    · intro hds
      apply Classical.byContradiction
      intro hoff
      have e := historyParity_succ_gammaCell Parity.blank blank_blockAligned (u + ρ) z
        ((gammaCell_iff _ _).mpr hpos) s'
      rw [ite_eq_left (Or.inl hx), hnp1, hstep s' hoff, hconst s', (hHu s').2, hds] at e
      exact absurd e (by decide)

end TurmiteLean.Highways.PlateauRowZero
