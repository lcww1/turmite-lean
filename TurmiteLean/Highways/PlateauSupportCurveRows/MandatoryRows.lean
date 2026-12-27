import TurmiteLean.Highways.PlateauSupportCurveRows.Incidence
import TurmiteLean.Parity.ContactPersistence

/-!
# Support curves at the shortest strict gap: an odd cell on every support curve, the mandatory row and the excluded rows of each curve, and first contact on a curve (new module)

New in the M2 milestone of 2026-12-14 on support curves at the shortest strict gap. It formalises section 3 of the
paper audit `docs/m2_support_curve_row_coexistence_audit.md` (an odd-symbol cell on every support curve, steps (i)
to (vi), the next Lean target named in its section 8) and the consequences drawn there on one curve: the mandatory
row, the excluded rows and first contact. Until this module these were paper reasoning and not kernel-checked (the
inherited theorems named below were). This module changes no existing module, definition or theorem statement. It
imports the sibling module `TurmiteLean.Highways.PlateauSupportCurveRows.Incidence` and
`TurmiteLean.Parity.ContactPersistence`; every other declaration it uses is reached through these two imports. It
does not import the sibling module `Chronology`.

**Setting.** As in the sibling module `Incidence`: σ_m is `lapIter m Parity.blank`, the stage field at `m`; T_m is
`tiling (lapIter m Parity.blank)`; h_m(p) is `historyParity Parity.blank blank_blockAligned m p`, by its definition
the `Fin 2` value of
`(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport m)).counters p % 2`, the parity of the
actual crossing counter of the half-edge `p` at the time of the return `m`; δ is `labelDifference u v`
(δ p = h_u(p) + h_v(p) in `Fin 2`); M is `returnMask u v`; Γ_m is the origin curve of σ_m, the curve of `axisEdge` in
T_m (`OnGamma (lapIter m Parity.blank)`); n_m(x) is `visitCount (lapIter m Parity.blank) x`;
`Exchanged (lapIter m Parity.blank) x` says that the lap `m` changes the rotor of `x`. For `q` with δ q = 1, K(q) is the
set of `z` with `(tiling (lapIter u Parity.blank)).CurveConnected q z`, b is h_u(q), p(x) is
`parity (lapIter u Parity.blank x)` (odd and even cells refer to this symbol at `u`), `CurveIncident u q x` says that
`x` has a side in K(q), `visitTriple u ρ x` is the triple (n_{u+ρ}(x), n_{u+ρ+1}(x), n_{u+ρ+2}(x)) and
`CurveRows u ρ q t` says that some cell incident to K(q) has the triple `t`. `SinglePass u v ρ x` is the commission's
Contact(x): `x` is in M and n_{u+ρ}(x) = 1.

**What is proved.** Under the common hypotheses `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`,
`FirstSinglePass u v ρ` and `v = u + ρ + 3`, for every half-edge `q` with δ q = 1:
* `support_curve_has_odd_cell_of_gap_three` (B): some cell `x` with a side ⟨x, s⟩ in K(q) has p(x) = 1.
* `support_curve_rows_of_gap_three` (C, the two mandatory-row lines): if b = 0 then K(q) has the row (0, 1, 2) and
  every row of K(q) is (0, 0, 1) or (0, 1, 2); if b = 1 then K(q) has the row (1, 2, 0) and every row of K(q) is
  (0, 1, 0) or (1, 2, 0).
* `support_curve_history_one_iff_contact_of_gap_three` (C, first contact): b = 1 exactly when some cell incident to
  K(q) is a first-contact witness (`SinglePass u v ρ`), and exactly when some cell incident to K(q) is visited by the
  lap u + ρ.

**Hypotheses.** The three theorems take the six common hypotheses in that order, then `q` and δ q = 1, and nothing
else: no hypothesis on b, on a carrying lap, on a lap carrying a named half-edge, no top-right, first-contact-at-x,
last-visit, terminality, reachability or slide-outcome hypothesis (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its
negation), and no bound or parity of ρ beyond `FirstSinglePass u v ρ`. Every fixed hypothesis is used. B's only
premise beyond the common ones is δ q = 1.

**How (the commission's route for B, the audit's section 3, step by step).** B is proved by contradiction: assume that
every cell incident to K(q) has p = 0.
(i) One visit, even symbol: `even_incident_not_exchanged`. For an incident cell `x` with p(x) = 0,
`support_curve_incident_cell_rows_of_gap_three` (C5) at the label b gives the row (0, 0, 1) or (0, 1, 0), and
`zero_below` the zero prefix n_{u+k}(x) = 0 for k < ρ (A2 puts `x` in M): one visit in [u, v), on the lap u + ρ + 2
or u + ρ + 1, and zero counts elsewhere. `parity_last_laps` (`parity_constant_of_no_single_pass`) shows that `x`
enters that lap with p(x) = 0: the parity of its symbol at that lap is its parity at `u`.
(ii) No exchange: on a lap with count 0, `not_exchanged_of_zero`; on the lap with count 1, `exchanged_single_iff` and
the even symbol. So no lap u + k with k < ρ + 3, that is no lap of [u, v), exchanges an incident cell.
(iii) Persistence: `tile_const_of_not_exchanged` (induction with `tiling_lap_of_not` and `lapIter_succ'`, through
`tile_succ_of_not`) gives T_{u+k}(x) = T_u(x) for every incident `x` and every k < ρ + 3.
(iv) Transfer: at each comparison time u + k with k < ρ + 3, `connected_iff_of_agree` (Parity/ContactPersistence),
with T = T_u, T' = T_{u+k}, p = q and agreement on the cell of every half-edge of K(q) (the entire base component:
each such cell is incident, and (iii) applies), turns the connection of `q` to `axisEdge` in T_{u+k} into one in T_u.
(v) K(q) is off Γ_u: `labelDifference_zero_on_gamma` at the offset 0 would give δ q = 0.
(vi) The label: by (iv) and (v) no lap u + k with k < ρ + 3 carries `q`, so
`historyParity_blank_const_off_gamma` at the offset ρ + 3 gives h_v(q) = h_u(q) (v = u + (ρ + 3)), and δ q =
h_u(q) + h_u(q) = 0 (`parity_double`), against δ q = 1.
The contradiction is carried by the label update of the fixed half-edge `q`, never by a count: the counts serve only to
exclude exchanges in (ii), and no step infers from a count which arc of a cell a lap traverses.
C, the mandatory rows: B gives an odd incident cell `x`; C5 at `x` gives the row (0, 1, 2) when b = 0 and (1, 2, 0)
when b = 1 (`curveRows_of`). Every row of K(q) comes from an incident cell `y` (`curveRows_elim`), whose row is read by
C5 from (p(y), b): with b fixed, p(y) = 0 or 1 leaves exactly the two rows of that class.
C, first contact: B and `support_curve_incident_contact_iff_of_gap_three` (C4: at an incident cell, Contact iff
p = 1 and b = 1) give the first equivalence; for the second, the odd cell of B has the row (1, 2, 0) and so
n_{u+ρ} = 1 when b = 1, and when b = 0 every incident cell has the row (0, 0, 1) or (0, 1, 2), with n_{u+ρ} = 0.
Where things are read: the symbol of an incident cell at `u` and its parity at the laps u + ρ + 1 and u + ρ + 2; the
visit counts of incident cells at the laps u + k (k < ρ), u + ρ, u + ρ + 1 and u + ρ + 2; the exchanges at the laps
u + k (k < ρ + 3); the tiles of incident cells at u + k (k ≤ ρ + 2, from the induction up to k < ρ + 3); Γ-membership
of `q` at the laps u + k (k < ρ + 3); the history labels of `q` at the returns u and v = u + (ρ + 3); the history
label of `q` at `u` as b. No lap, field, symbol, visit count, counter, label, walk, footprint, tiling, curve or
return time is evaluated at a concrete index: the indices are the variables u, v, ρ, k, i and n and offsets added to
them.

**Inherited, not reproved.** From the sibling module `Incidence`: `CurveIncident`, `visitTriple`, `CurveRows`,
`curveIncident_iff`, `visitTriple_eq`, `curveRows_iff`, `support_curve_incident_cell_of_gap_three` (A2),
`support_curve_incident_cell_rows_of_gap_three` (C5) and `support_curve_incident_contact_iff_of_gap_three` (C4);
`connected_iff_of_agree` (`Parity.ContactPersistence`); `zero_below` (`PlateauFirstContact.StoppedShadow`);
`SinglePass`, `FirstSinglePass` and `parity_constant_of_no_single_pass` (`PlateauFirstContact.Contact`);
`labelDifference_zero_on_gamma`, `historyParity_blank_const_off_gamma` and `parity_one_ne_zero`
(`PlateauFirstContact.Bounds`); `labelDifference` and `returnMask` (`PlateauSeparation.Shadow`); `parity_double`
(`Parity.Propagation`); `historyParity` (`Parity.DecisionDomains`); `blank`, `blank_blockAligned` and `lapIter_succ'`
(`Parity.Returns`); `BlankReturnDataEq` (`Parity.ReturnDataBridge`); `lapIter` (`Parity.Transport`); `OnGamma`,
`visitCount`, `Exchanged`, `tiling_lap_of_not`, `exchanged_single_iff` and `not_exchanged_of_zero` (`Parity.Lap`);
`axisEdge` (`Parity.Certificate`); `parity`, `tiling` and `parity_cases` (`Parity.Symbols`);
`Configuration.curve_equivalence` (`TilingConnectivity`); `Cell` and `LatticeHalfEdge` (`Lattice`); `Side`
(`Matching`); and, from Lean's core library, among others `Classical.byContradiction`, `Nat.add_assoc`,
`Nat.add_zero`, `Nat.zero_le`, `Nat.lt_trans`, `Nat.lt_or_ge`, `Nat.lt_succ_self`, `Nat.lt_succ_of_lt`,
`Nat.zero_lt_one`, `Nat.lt_irrefl` and `Nat.zero_ne_one`, with the tactic `omega` for the arithmetic on indices.

**Proved again, privately.** No private helper of a frozen module is proved again here. Three private helpers repeat,
with statement and proof unchanged, private helpers of the sibling modules, which this module cannot reach:
`triple_eq_iff` (as in `Incidence`), `parity_last_laps` and `tile_succ_of_not` (as in `Chronology`). The other
private helpers of this module are new.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists, nor that a support curve with a given label exists, nor that any row occurs
on the actual blank trajectory.

**Still open, and outside this module.** Whether every support curve has an EVEN incident cell is left open: this
module proves only the odd cell, and it does not claim that the row (0, 0, 1) or (0, 1, 0) occurs on every curve of
its class. The four-arc geometric argument of section 5 of the audit is outside this module. It says nothing about
P3. The all-odd four-arc obstruction, a fresh P3 forcing or existence audit, longer gaps, base anchors and terminal
reachability are deferred.
-/

namespace TurmiteLean.Highways.PlateauSupportCurveRows
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- The same table as in `Incidence`: a count triple equals (a, b, c) exactly when its three entries do. -/
private theorem triple_eq_iff (c₀ c₁ c₂ a b c : Nat) :
    ((c₀, c₁, c₂) : Nat × Nat × Nat) = (a, b, c) ↔ (c₀ = a ∧ c₁ = b ∧ c₂ = c) := by
  constructor
  · intro e
    injection e with e₀ e'
    injection e' with e₁ e₂
    exact ⟨e₀, e₁, e₂⟩
  · intro e
    rw [e.1, e.2.1, e.2.2]

/-- Opening `CurveRows` through `curveRows_iff`: an incident cell with the triple `t` gives the row `t`. -/
private theorem curveRows_of (u ρ : Nat) (q : LatticeHalfEdge) (t : Nat × Nat × Nat) (x : Cell)
    (hx : CurveIncident u q x) (ht : visitTriple u ρ x = t) : CurveRows u ρ q t := by
  rw [visitTriple_eq u ρ x] at ht
  exact (curveRows_iff u ρ q t).mpr ⟨x, (curveIncident_iff u q x).mp hx, ht⟩

/-- Opening `CurveRows` through `curveRows_iff`: a row `t` comes from an incident cell with the triple `t`. -/
private theorem curveRows_elim (u ρ : Nat) (q : LatticeHalfEdge) (t : Nat × Nat × Nat)
    (hr : CurveRows u ρ q t) : ∃ x : Cell, CurveIncident u q x ∧ visitTriple u ρ x = t := by
  obtain ⟨x, hx, ht⟩ := (curveRows_iff u ρ q t).mp hr
  rw [← visitTriple_eq u ρ x] at ht
  exact ⟨x, (curveIncident_iff u q x).mpr hx, ht⟩

/-- The same as in `Chronology`: the parity of a mask cell at r, at r + 1 if n_r = 0, at r + 2 if
n_r = n_{r+1} = 0 is p. -/
private theorem parity_last_laps (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v ρ) (x : Cell) (hx : returnMask u v x) :
    parity (lapIter (u + ρ) Parity.blank x) = parity (lapIter u Parity.blank x) ∧
      (visitCount (lapIter (u + ρ) Parity.blank) x = 0 →
        parity (lapIter (u + ρ + 1) Parity.blank x) = parity (lapIter u Parity.blank x)) ∧
      (visitCount (lapIter (u + ρ) Parity.blank) x = 0 → visitCount (lapIter (u + ρ + 1) Parity.blank) x = 0 →
        parity (lapIter (u + ρ + 2) Parity.blank x) = parity (lapIter u Parity.blank x)) := by
  have hz : ∀ k, k < ρ → visitCount (lapIter (u + k) Parity.blank) x = 0 :=
    fun k hk => zero_below u v ρ hu hv h hρ k hk x hx
  refine ⟨parity_constant_of_no_single_pass u ρ x (fun k hk e => ?_), fun h0 => ?_, fun h0 h1 => ?_⟩
  · rw [hz k hk] at e
    exact Nat.zero_ne_one e
  · have e1 : u + ρ + 1 = u + (ρ + 1) := Nat.add_assoc u ρ 1
    rw [e1]
    refine parity_constant_of_no_single_pass u (ρ + 1) x (fun k hk e => ?_)
    rcases Nat.lt_or_ge k ρ with hlt | hge
    · rw [hz k hlt] at e
      exact Nat.zero_ne_one e
    · have ek : k = ρ := by omega
      rw [ek, h0] at e
      exact Nat.zero_ne_one e
  · have e2 : u + ρ + 2 = u + (ρ + 2) := by omega
    rw [e2]
    refine parity_constant_of_no_single_pass u (ρ + 2) x (fun k hk e => ?_)
    rcases Nat.lt_or_ge k ρ with hlt | hge
    · rw [hz k hlt] at e
      exact Nat.zero_ne_one e
    · rcases Nat.lt_or_ge k (ρ + 1) with hlt' | hge'
      · have ek : k = ρ := by omega
        rw [ek, h0] at e
        exact Nat.zero_ne_one e
      · have ek : u + k = u + ρ + 1 := by omega
        rw [ek, h1] at e
        exact Nat.zero_ne_one e

/-- Index arithmetic: an offset k < ρ + 3 is below ρ, or ρ, ρ + 1 or ρ + 2. -/
private theorem offset_cases (k ρ : Nat) (hk : k < ρ + 3) : k < ρ ∨ k = ρ ∨ k = ρ + 1 ∨ k = ρ + 2 := by
  omega

/-- Steps (i) and (ii): no lap u + k with k < ρ + 3 exchanges an incident cell whose symbol at u is even. -/
private theorem even_incident_not_exchanged (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (x : Cell) (hx : CurveIncident u q x)
    (hp : parity (lapIter u Parity.blank x) = 0) :
    ∀ k, k < ρ + 3 → ¬ Exchanged (lapIter (u + k) Parity.blank) x := by
  have hmask := (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx).1
  have hz : ∀ k, k < ρ → visitCount (lapIter (u + k) Parity.blank) x = 0 :=
    fun k hk => zero_below u v ρ hu hv h hρ k hk x hmask
  obtain ⟨-, pr1, pr2⟩ := parity_last_laps u v ρ hu hv h hρ x hmask
  obtain ⟨r₀₀, r₀₁, -, -⟩ := support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx
  have hp1 : ¬ parity (lapIter u Parity.blank x) = 1 := fun e => parity_one_ne_zero (e.symm.trans hp)
  -- one visit in [u, v), on the lap u + ρ + 2 (row (0, 0, 1)) or u + ρ + 1 (row (0, 1, 0)), zero counts elsewhere
  have hrow : (visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧
        visitCount (lapIter (u + ρ + 1) Parity.blank) x = 0 ∧ visitCount (lapIter (u + ρ + 2) Parity.blank) x = 1) ∨
      (visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧
        visitCount (lapIter (u + ρ + 1) Parity.blank) x = 1 ∧
        visitCount (lapIter (u + ρ + 2) Parity.blank) x = 0) := by
    rcases parity_cases (historyParity Parity.blank blank_blockAligned u q) with hb | hb
    · have t := r₀₀.mp ⟨hp, hb⟩
      rw [visitTriple_eq u ρ x] at t
      exact Or.inl ((triple_eq_iff _ _ _ _ _ _).mp t)
    · have t := r₀₁.mp ⟨hp, hb⟩
      rw [visitTriple_eq u ρ x] at t
      exact Or.inr ((triple_eq_iff _ _ _ _ _ _).mp t)
  intro k hk
  rcases offset_cases k ρ hk with hlt | e | e | e
  · exact not_exchanged_of_zero _ x (hz k hlt)
  · rw [e]
    rcases hrow with ⟨n₀, -, -⟩ | ⟨n₀, -, -⟩
    · exact not_exchanged_of_zero _ x n₀
    · exact not_exchanged_of_zero _ x n₀
  · rw [e, ← Nat.add_assoc]
    rcases hrow with ⟨-, n₁, -⟩ | ⟨n₀, n₁, -⟩
    · exact not_exchanged_of_zero _ x n₁
    · rw [exchanged_single_iff _ x n₁, pr1 n₀]
      exact hp1
  · rw [e, ← Nat.add_assoc]
    rcases hrow with ⟨n₀, n₁, n₂⟩ | ⟨-, -, n₂⟩
    · rw [exchanged_single_iff _ x n₂, pr2 n₀ n₁]
      exact hp1
    · exact not_exchanged_of_zero _ x n₂

/-- The same as in `Chronology`: one lap that does not exchange `x` keeps its tile (`tiling_lap_of_not`). -/
private theorem tile_succ_of_not (m : Nat) (x : Cell) (hn : ¬ Exchanged (lapIter m Parity.blank) x) :
    tiling (lapIter (m + 1) Parity.blank) x = tiling (lapIter m Parity.blank) x := by
  rw [lapIter_succ']
  exact tiling_lap_of_not _ x hn

/-- Step (iii): laps that do not exchange `x` keep its tile, T_{i+n}(x) = T_i(x). -/
private theorem tile_const_of_not_exchanged (i n : Nat) (x : Cell)
    (hn : ∀ k, k < n → ¬ Exchanged (lapIter (i + k) Parity.blank) x) :
    tiling (lapIter (i + n) Parity.blank) x = tiling (lapIter i Parity.blank) x := by
  induction n with
  | zero => rw [Nat.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, tile_succ_of_not (i + n) x (hn n (Nat.lt_succ_self n))]
    exact ih (fun k hk => hn k (Nat.lt_succ_of_lt hk))

/-- **Every support curve has an incident cell with odd symbol.** For odd return indices `u < v` of the blank start
with equal return data, least single-pass offset ρ and `v = u + ρ + 3`, and a half-edge `q` with label difference 1
(the sum of its actual history labels at the two returns, each the parity of an actual crossing counter at a return
time), some cell `x` has a side ⟨x, s⟩ connected to `q` in the tiling of the stage field at `u` and an odd symbol in
the stage field at `u`. The only premise beyond the common hypotheses is the label difference 1 of `q`. -/
theorem support_curve_has_odd_cell_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) :
    ∃ x : Cell, ∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected q ⟨x, s⟩ ∧
      parity (lapIter u Parity.blank x) = 1 := by
  apply Classical.byContradiction
  intro hno
  -- (i) under the contrary assumption every incident cell has an even symbol at u
  have heven : ∀ x : Cell, CurveIncident u q x → parity (lapIter u Parity.blank x) = 0 := by
    intro x hx
    obtain ⟨s, hs⟩ := (curveIncident_iff u q x).mp hx
    rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
    · exact hp
    · exact (hno ⟨x, s, hs, hp⟩).elim
  -- (ii) and (iii): no lap of [u, v) exchanges an incident cell, so T_{u+k} agrees with T_u on the cells of K(q)
  have hagree : ∀ k, k < ρ + 3 → ∀ w : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q w →
      tiling (lapIter (u + k) Parity.blank) w.cell = tiling (lapIter u Parity.blank) w.cell := by
    intro k hk w hw
    have hxw : CurveIncident u q w.cell := (curveIncident_iff u q w.cell).mpr ⟨w.side, hw⟩
    exact tile_const_of_not_exchanged u k w.cell (fun k' hk' => even_incident_not_exchanged u v ρ hu hv huv h hρ
      hgap q hq w.cell hxw (heven w.cell hxw) k' (Nat.lt_trans hk' hk))
  -- (v) q is not on the origin curve at u
  have hq0 : ¬ OnGamma (lapIter u Parity.blank) q := by
    intro hg
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ 0 (Nat.zero_le ρ) q
      (by rw [Nat.add_zero]; exact hg)
    rw [hq] at hz
    exact parity_one_ne_zero hz
  -- (iv) the transfer at each comparison time u + k with k < ρ + 3: no lap of [u, v) carries q
  have hoff : ∀ k, k < ρ + 3 → ¬ OnGamma (lapIter (u + k) Parity.blank) q := by
    intro k hk hg
    have hT := connected_iff_of_agree (tiling (lapIter u Parity.blank)) (tiling (lapIter (u + k) Parity.blank)) q
      (hagree k hk) axisEdge
    have hg' : (tiling (lapIter (u + k) Parity.blank)).CurveConnected axisEdge q := hg
    exact hq0 ((Configuration.curve_equivalence _).symm (hT.mp ((Configuration.curve_equivalence _).symm hg')))
  -- (vi) so the label of q at v is its label at u, and δ q = 0
  have hconst := historyParity_blank_const_off_gamma u (ρ + 3) q hoff
  rw [(Nat.add_assoc u ρ 3).symm.trans hgap.symm] at hconst
  have hd : historyParity Parity.blank blank_blockAligned u q + historyParity Parity.blank blank_blockAligned v q = 1 :=
    hq
  rw [hconst, parity_double] at hd
  exact parity_one_ne_zero hd.symm

/-- **The mandatory row and the excluded rows of a support curve.** Under the hypotheses of
`support_curve_has_odd_cell_of_gap_three`, for a half-edge `q` with label difference 1 and b its actual history label
at `u`: if b = 0, some cell incident to the curve of `q` has the visit-count triple (0, 1, 2) on the laps u + ρ,
u + ρ + 1 and u + ρ + 2, and every triple of an incident cell is (0, 0, 1) or (0, 1, 2); if b = 1, some incident cell
has the triple (1, 2, 0), and every triple of an incident cell is (0, 1, 0) or (1, 2, 0). -/
theorem support_curve_rows_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) :
    (historyParity Parity.blank blank_blockAligned u q = 0 →
      (CurveRows u ρ q (0, 1, 2) ∧ ∀ t : Nat × Nat × Nat, CurveRows u ρ q t → (t = (0, 0, 1) ∨ t = (0, 1, 2)))) ∧
      (historyParity Parity.blank blank_blockAligned u q = 1 →
        (CurveRows u ρ q (1, 2, 0) ∧ ∀ t : Nat × Nat × Nat, CurveRows u ρ q t → (t = (0, 1, 0) ∨ t = (1, 2, 0)))) := by
  obtain ⟨x, s, hxs, hp⟩ := support_curve_has_odd_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq
  have hx : CurveIncident u q x := (curveIncident_iff u q x).mpr ⟨s, hxs⟩
  obtain ⟨-, -, r₁₀, r₁₁⟩ := support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx
  refine ⟨fun hb => ⟨curveRows_of u ρ q _ x hx (r₁₀.mp ⟨hp, hb⟩), fun t ht => ?_⟩,
    fun hb => ⟨curveRows_of u ρ q _ x hx (r₁₁.mp ⟨hp, hb⟩), fun t ht => ?_⟩⟩
  · obtain ⟨y, hy, hyt⟩ := curveRows_elim u ρ q t ht
    obtain ⟨c₀₀, -, c₁₀, -⟩ := support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap q hq y hy
    rcases parity_cases (parity (lapIter u Parity.blank y)) with hpy | hpy
    · exact Or.inl (hyt.symm.trans (c₀₀.mp ⟨hpy, hb⟩))
    · exact Or.inr (hyt.symm.trans (c₁₀.mp ⟨hpy, hb⟩))
  · obtain ⟨y, hy, hyt⟩ := curveRows_elim u ρ q t ht
    obtain ⟨-, c₀₁, -, c₁₁⟩ := support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap q hq y hy
    rcases parity_cases (parity (lapIter u Parity.blank y)) with hpy | hpy
    · exact Or.inl (hyt.symm.trans (c₀₁.mp ⟨hpy, hb⟩))
    · exact Or.inr (hyt.symm.trans (c₁₁.mp ⟨hpy, hb⟩))

/-- **A support curve has label 1 exactly when one of its incident cells is a first-contact witness.** Under the
hypotheses of `support_curve_has_odd_cell_of_gap_three`, for a half-edge `q` with label difference 1: its actual history
label at `u` is 1 exactly when some cell incident to its curve is a mask cell passed exactly once by the
lap u + ρ (`SinglePass u v ρ`), and exactly when some cell incident to its curve is visited by the lap u + ρ. -/
theorem support_curve_history_one_iff_contact_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) :
    (historyParity Parity.blank blank_blockAligned u q = 1 ↔ ∃ y : Cell, CurveIncident u q y ∧ SinglePass u v ρ y) ∧
      (historyParity Parity.blank blank_blockAligned u q = 1 ↔
        ∃ x : Cell, CurveIncident u q x ∧ 0 < visitCount (lapIter (u + ρ) Parity.blank) x) := by
  obtain ⟨x, s, hxs, hp⟩ := support_curve_has_odd_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq
  have hx : CurveIncident u q x := (curveIncident_iff u q x).mpr ⟨s, hxs⟩
  refine ⟨⟨fun hb => ⟨x, hx, (support_curve_incident_contact_iff_of_gap_three u v ρ hu hv huv h hρ hgap q hq x
      hx).mpr ⟨hp, hb⟩⟩, fun hy => ?_⟩, ⟨fun hb => ⟨x, hx, ?_⟩, fun hpos => ?_⟩⟩
  · obtain ⟨y, hyq, hys⟩ := hy
    exact ((support_curve_incident_contact_iff_of_gap_three u v ρ hu hv huv h hρ hgap q hq y hyq).mp hys).2
  · obtain ⟨-, -, -, r₁₁⟩ := support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx
    have t := r₁₁.mp ⟨hp, hb⟩
    rw [visitTriple_eq u ρ x] at t
    rw [((triple_eq_iff _ _ _ _ _ _).mp t).1]
    exact Nat.zero_lt_one
  · obtain ⟨y, hyq, hpos'⟩ := hpos
    rcases parity_cases (historyParity Parity.blank blank_blockAligned u q) with hb | hb
    · obtain ⟨c₀₀, -, c₁₀, -⟩ := support_curve_incident_cell_rows_of_gap_three u v ρ hu hv huv h hρ hgap q hq y hyq
      have hr0 : visitCount (lapIter (u + ρ) Parity.blank) y = 0 := by
        rcases parity_cases (parity (lapIter u Parity.blank y)) with hpy | hpy
        · have t := c₀₀.mp ⟨hpy, hb⟩
          rw [visitTriple_eq u ρ y] at t
          exact ((triple_eq_iff _ _ _ _ _ _).mp t).1
        · have t := c₁₀.mp ⟨hpy, hb⟩
          rw [visitTriple_eq u ρ y] at t
          exact ((triple_eq_iff _ _ _ _ _ _).mp t).1
      rw [hr0] at hpos'
      exact absurd hpos' (Nat.lt_irrefl 0)
    · exact hb

#print axioms support_curve_has_odd_cell_of_gap_three
#print axioms support_curve_rows_of_gap_three
#print axioms support_curve_history_one_iff_contact_of_gap_three

end TurmiteLean.Highways.PlateauSupportCurveRows
