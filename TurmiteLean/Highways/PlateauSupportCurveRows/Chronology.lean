import TurmiteLean.Highways.PlateauSupportCurveRows.Incidence
import TurmiteLean.Parity.ContactPersistence

/-!
# Support curves at the shortest strict gap: the one carrying lap of a support curve in [u, v), the passes and exchanges of its incident cells, their tiles from u to v, and the component of q (new module)

New in the M2 milestone of 2026-12-14 on support curves at the shortest strict gap. It formalises the chronology of
section 4, steps (c1) to (c5), of the paper audit `docs/m2_support_curve_row_coexistence_audit.md`, which until this
module was paper reasoning and not kernel-checked (the inherited theorems named below were). This module changes no
existing module, definition or theorem statement. It imports the sibling module
`TurmiteLean.Highways.PlateauSupportCurveRows.Incidence` and `TurmiteLean.Parity.ContactPersistence`; every other
declaration it uses is reached through these two imports.

**Setting.** As in the sibling module `Incidence`: σ_m is `lapIter m Parity.blank`, the stage field at `m`; T_m is
`tiling (lapIter m Parity.blank)`, the tiling of that stage field; h_m(p) is
`historyParity Parity.blank blank_blockAligned m p`, by its definition the `Fin 2` value of
`(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport m)).counters p % 2`, the parity of
the actual crossing counter of the half-edge `p` at the time of the return `m`; δ is `labelDifference u v`
(δ p = h_u(p) + h_v(p) in `Fin 2`); M is `returnMask u v`. Γ_m is the origin curve of σ_m, the curve of `axisEdge`
in T_m, and the lap `m` CARRIES the half-edge `p` when `OnGamma (lapIter m Parity.blank) p`. n_m(x) is
`visitCount (lapIter m Parity.blank) x`, the number of the two FIXED entry half-edges of `x` on Γ_m. The lap `m`
EXCHANGES `x` when `Exchanged (lapIter m Parity.blank) x` (the rotor of `x` changes), and then the tile of `x` in
T_{m+1} is the switched tile of `x` in T_m (`tiling_lap`). r is u + ρ, written out and never defined. For `q` with
δ q = 1, K(q) is the set of `z` with `(tiling (lapIter u Parity.blank)).CurveConnected q z`, b is h_u(q) and p(x) is
`parity (lapIter u Parity.blank x)`; a cell is incident to K(q) when `CurveIncident u q x`.

**Definition (new, transparent).** `carryingLap u ρ q`, the commission's j: u + ρ + 1 when h_u(q) = 1 and u + ρ + 2
otherwise. `carryingLap_cases` states its meaning: either h_u(q) = 1 and j = u + ρ + 1, or h_u(q) = 0 and
j = u + ρ + 2. Later steps open the definition only through this theorem.

**What is proved.** Under the common hypotheses `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`,
`FirstSinglePass u v ρ` and `v = u + ρ + 3`, for every half-edge `q` with δ q = 1 and j = `carryingLap u ρ q`:
* `support_curve_onGamma_iff_carryingLap_of_gap_three` (D1): for every `z` in K(q) and every lap `m` with
  u ≤ m < v, the lap `m` carries `z` exactly when m = j. So j is the one lap of [u, v) that carries any half-edge of
  K(q), the same for all of them; any first carriage here is the first within [u, v), and nothing is said about a lap
  before `u`.
* `support_curve_incident_cell_passes_of_gap_three` (D2): for a cell `x` incident to K(q), the lap before j (every
  `m` with m + 1 = j) visits `x` exactly p(x) times (0 or 1), exchanges `x` exactly when p(x) = 1, and carries a side
  ⟨x, s⟩ exactly when p(x) = 1 and δ ⟨x, s⟩ = 0: the odd cells, once each, through the arc of `x` that is not on
  K(q); the lap j visits `x` 1 + p(x) times (the odd cells twice, the even cells once) and exchanges `x` exactly when
  p(x) = 1.
* `support_curve_incident_cell_tiles_of_gap_three` (D4): for a cell `x` incident to K(q), the tile of `x` in T_m is its
  tile in T_u at every m with u ≤ m ≤ v other than j (the laps before j, the lap j + 1 and, when j + 1 < v, also v),
  and in T_j it is the switched tile when p(x) = 1 and the same tile when p(x) = 0.
* `support_curve_component_of_gap_three` (D5): at every m with u ≤ m ≤ v other than j, the curve of `q` in T_m is
  K(q), half-edge for half-edge (before the exchange and at j + 1, including j + 1 = v); at j every half-edge of
  K(q) is connected to `q` in T_j, `q` is connected to `axisEdge` in T_j, and `axisEdge` is not in K(q): the curve
  of `q` in T_j is Γ_j, which strictly contains K(q). Component equality (D5) and tile agreement on the incident cells
  (D4) are separate theorems.

**Hypotheses.** D1, D2, D4 and D5 take the six common hypotheses in that order, then `q` and δ q = 1; D1 then a
half-edge `z`, its connection to `q` in T_u, a lap `m`, u ≤ m and m < v; D2 and D4 a cell `x` and its incidence to
K(q). There is no hypothesis on the value of h_u(q), on a carrying lap, on a named lap carrying a named half-edge, no
top-right, first-contact, last-visit, terminality, reachability or slide-outcome hypothesis (neither
`BlankReturnDataEq (u + 2) (v + 2)` nor its negation), and no bound or parity of ρ beyond `FirstSinglePass u v ρ`:
that r is even is DERIVED, and j is defined from h_u(q). Every fixed hypothesis is used. `carryingLap_cases` has no
hypotheses.

**How.**
(1) D1, step (c1): `support_onGamma_profile`, re-derived from the private `support_profile` of the classification:
`labelDifference_zero_on_gamma` excludes the laps u + k with k ≤ ρ; `onGamma_succ_xor_succ_succ` leaves exactly one of
the laps u + ρ + 1 and u + ρ + 2; `historyParity_blank_const_off_gamma` gives h_{u+ρ+1}(z) = h_u(z); and
`history_label_on_gamma` (the stage certificate at the lap's return, `Certificate.gamma_label`, `originIter_eq`)
reads the label `natParity` of the carrying lap: u + ρ + 1 is odd (`lap_r_even`), so a carriage by u + ρ + 1 forces
h_u(z) = 1, and a carriage by u + ρ + 2 alone forces h_u(z) = 0 (`history_label_succ`). By A1 every `z` in K(q) has
δ z = 1 and h_u(z) = h_u(q), so the carrying lap of `z` is j; `lap_cases` splits [u, v) into u + k (k ≤ ρ),
u + ρ + 1 and u + ρ + 2.
(2) The rows: `incident_counts` reads `returnMask_visit_classification_of_gap_three` at a side ⟨x, s⟩ of `x` in K(q)
(A2 puts `x` in M, A1 gives h_u(⟨x, s⟩) = h_u(q)): the zero prefix n_{u+k}(x) = 0 for k < ρ and the four rows with b.
(3) Parities and exchanges, step (c2): `parity_last_laps` (`parity_constant_of_no_single_pass` with the zero prefix
`zero_below`) gives the parity of the symbol of `x` at the laps r, r + 1 (when n_r(x) = 0) and r + 2 (when
n_r(x) = n_{r+1}(x) = 0) equal to p(x); `incident_exchanges` then reads each exchange off `exchanged_single_iff`
(count 1, by that parity), `exchanged_of_double` (count 2) and `not_exchanged_of_zero` (count 0).
(4) Tiles, step (c3): `tile_const_of_zero` (induction on the laps of the zero prefix with `tiling_lap_of_not` and
`lapIter_succ'`) keeps the tile up to r; `tile_step`, `tile_succ_of` and `tile_succ_of_not` follow it through r, r + 1
and r + 2 to r + 3 = v (`incident_tiles`), with `Tile.switch_involutive` for the double pass that restores a switched
tile. D4 combines these with `lap_cases_le`.
(5) D2: the count and the exchange at j − 1 and at j come from (2) and (3). For the sides at j − 1 with p(x) = 1:
`sides_onGamma_iff_of_single` uses T_{j−1}(x) = T_u(x) from (4), `onGamma_arcEntry` at T_{j−1} and the re-proved
`labelDifference_arcEntry` at T_u to reduce a side to the entry side of its arc, and `entry_onGamma_iff_of_single`:
the entry side with δ = 1 lies in K(q) (A2), which j − 1 does not carry (D1), so by `visitCount_one_iff` the other
entry side, with δ = 0, is carried (`entry_sides_of_changeMask`). With p(x) = 0 the count 0 and `visitCount_zero_iff`
exclude every side. A positive count alone is never used to name the traversed arc: the arc comes from the
Γ-membership of the fixed half-edges of K(q) (D1).
(6) D5, steps (c4) and (c5): at m ≠ j, `connected_iff_of_agree` (Parity/ContactPersistence) with T = T_u, T' = T_m
and agreement on the cell of every half-edge of K(q) (each such cell is incident, and D4 applies) transfers the
component; at j, D1 at `q` and at `z` joins both to `axisEdge` in T_j; and D1 at m = u, with u ≠ j
(`carryingLap_bounds`), keeps `axisEdge` out of K(q).
Where things are read: history labels at the returns u, u + ρ + 1, u + ρ + 2 and v; Γ-membership at the laps u + k
(k ≤ ρ), u + ρ + 1 and u + ρ + 2; visit counts at the laps u + k (k < ρ), r, r + 1 and r + 2; symbol parities at u,
r, r + 1 and r + 2; exchanges at the laps u + k (k < ρ), r, r + 1 and r + 2; tiles at u + k (k ≤ ρ), r + 1, r + 2
and r + 3 = v; δ at the sides of incident cells. No lap, field, symbol, visit count, counter, label, walk,
footprint, tiling, curve or return time is evaluated at a concrete index: the indices are the variables u, v, ρ, m, k,
i and n and offsets added to them, and the tables range over `Fin 2`.

**Inherited, not reproved.** From the sibling module `Incidence`: `CurveIncident`, `curveIncident_iff`,
`support_curve_label_and_history_of_gap_three` and `support_curve_incident_cell_of_gap_three`;
`returnMask_visit_classification_of_gap_three` (`PlateauMaskVisitClassification.Classification`);
`connected_iff_of_agree` (`Parity.ContactPersistence`); `zero_below` (`PlateauFirstContact.StoppedShadow`);
`SinglePass`, `FirstSinglePass` and `parity_constant_of_no_single_pass` (`PlateauFirstContact.Contact`);
`labelDifference_zero_on_gamma`, `historyParity_blank_const_off_gamma` and `parity_one_ne_zero`
(`PlateauFirstContact.Bounds`); `labelDifference`, `returnMask` and `labelDifference_admissible`
(`PlateauSeparation.Shadow`); `entry_sides_of_changeMask` (`Parity.PairChangeConstraints`); `AdmissibleChange`
with its field `arc_constant` (`Parity.AdmissibleChange`); `Certificate.gamma_label` and `parity_add_zero`
(`Parity.Propagation`); `stageCertificate_succ_τ` (`Parity.ContactParity`); `stageCertificate_eq_history`
(`Parity.History`); `historyParity` (`Parity.DecisionDomains`); `blank`, `blank_blockAligned`, `stageCertificate`
and `lapIter_succ'` (`Parity.Returns`); `BlankReturnDataEq` (`Parity.ReturnDataBridge`); `lapIter`, `originIter_eq`
and `natParity` (`Parity.Transport`); `OnGamma`, `gammaParity`, `visitCount`, `Exchanged`, `onGamma_arcEntry`,
`gammaParity_of`, `gammaParity_of_not`, `tiling_lap_of`, `tiling_lap_of_not`, `exchanged_single_iff`,
`exchanged_of_double`, `not_exchanged_of_zero`, `visitCount_zero_iff` and `visitCount_one_iff` (`Parity.Lap`);
`axisEdge` (`Parity.Certificate`); `parity`, `tiling`, `entryPair`, `arcEntry`, `arcEntry_mem`, `arcEntry_entry`,
`entry_iff_pair` and `parity_cases` (`Parity.Symbols`); `Tile.switch` and `Tile.switch_involutive` (`TruchetTiles`);
`Configuration.curve_equivalence` (`TilingConnectivity`); the constructor `refl` of `AlternatingGraph.Connected`
(`AlternatingGraph`); `Cell` and `LatticeHalfEdge` (`Lattice`); `Side` (`Matching`); and, from Lean's core library,
among others `ite_eq_left`, `ite_eq_right`, `Fin.ext`, `Nat.add_assoc`, `Nat.add_zero`, `Nat.le_refl`, `Nat.lt_or_ge`,
`Nat.lt_of_lt_of_le`, `Nat.lt_succ_self`, `Nat.lt_succ_of_le`, `Nat.lt_succ_of_lt`, `Nat.le_of_lt_succ` and
`Nat.zero_ne_one`, with the tactics `omega` for the arithmetic on indices and `decide` for the tables over `Fin 2`.

**Proved again, privately.** From `TurmiteLean.Highways.PlateauMaskVisitClassification.Classification` (frozen; its
helpers are private and cannot be reached from another module), each with statement and proof unchanged:
`zero_add_parity_table` (its line 209), `history_label_succ` (line 152), `onGamma_succ_xor_succ_succ` (lines 165 to
201), `lap_r_even` (line 204), `natParity_eq_one_of_odd_index` (line 214), `natParity_eq_zero_of_even_index` (line
218) and `history_label_on_gamma` (line 222); and `support_profile` (line 232), adapted as `support_onGamma_profile`:
the same proof, concluding Γ-membership instead of Γ-indicators. From
`TurmiteLean.Highways.PlateauMaskVisitClassification.SupportSide` (frozen): `labelDifference_arcEntry` (its line 100),
statement and proof unchanged. The other private helpers of this module are new.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists, nor that a support curve, an incident cell or an odd incident cell exists.

**Still open, and outside this module.** The odd cell on every support curve and the mandatory rows are proved in the
sibling module `MandatoryRows`, without this module. This module does not claim that an even cell lies on every
support curve, and it says nothing about P3. The all-odd four-arc obstruction, a fresh P3 forcing or existence
audit, longer gaps, base anchors and terminal reachability are deferred.
-/

namespace TurmiteLean.Highways.PlateauSupportCurveRows
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- j: the lap u + ρ + 1 when the history label of `q` at the return `u` is 1, the lap u + ρ + 2 otherwise (the
commission's carrying lap of a support curve, defined from the label of `q` alone). -/
noncomputable def carryingLap (u ρ : Nat) (q : LatticeHalfEdge) : Nat :=
  if historyParity Parity.blank blank_blockAligned u q = 1 then u + ρ + 1 else u + ρ + 2

/-- **The meaning of `carryingLap`.** Either the actual history label of `q` at the return `u` is 1 and the carrying
lap is u + ρ + 1, or that label is 0 and the carrying lap is u + ρ + 2. -/
theorem carryingLap_cases (u ρ : Nat) (q : LatticeHalfEdge) :
    (historyParity Parity.blank blank_blockAligned u q = 1 ∧ carryingLap u ρ q = u + ρ + 1) ∨
      (historyParity Parity.blank blank_blockAligned u q = 0 ∧ carryingLap u ρ q = u + ρ + 2) := by
  rcases parity_cases (historyParity Parity.blank blank_blockAligned u q) with hb | hb
  · have hne : ¬ (historyParity Parity.blank blank_blockAligned u q = 1) :=
      fun h1 => parity_one_ne_zero (h1.symm.trans hb)
    exact Or.inr ⟨hb, ite_eq_right hne⟩
  · exact Or.inl ⟨hb, ite_eq_left hb⟩

/-- Proved again (`Classification.lean` line 209, unchanged): a parity table, 0 + a = a. -/
private theorem zero_add_parity_table (a : Parity) : 0 + a = a := by
  revert a
  decide

/-- Proved again (`Classification.lean` line 152, unchanged): the one-lap update of the actual label. -/
private theorem history_label_succ (m : Nat) (p : LatticeHalfEdge) :
    historyParity Parity.blank blank_blockAligned (m + 1) p =
      historyParity Parity.blank blank_blockAligned m p + gammaParity (lapIter m Parity.blank) p := by
  have h1 : (stageCertificate Parity.blank blank_blockAligned (m + 1)).τ p =
      historyParity Parity.blank blank_blockAligned (m + 1) p :=
    stageCertificate_eq_history Parity.blank blank_blockAligned (m + 1) p
  have h0 : (stageCertificate Parity.blank blank_blockAligned m).τ p =
      historyParity Parity.blank blank_blockAligned m p :=
    stageCertificate_eq_history Parity.blank blank_blockAligned m p
  rw [← h1, ← h0]
  exact stageCertificate_succ_τ Parity.blank blank_blockAligned m p

/-- Proved again (`Classification.lean` lines 165 to 201, unchanged): δ q = 1 puts q on exactly one of Γ_{r+1},
Γ_{r+2}. -/
private theorem onGamma_succ_xor_succ_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    (OnGamma (lapIter (u + ρ + 1) Parity.blank) q ∧ ¬ OnGamma (lapIter (u + ρ + 2) Parity.blank) q) ∨
      (¬ OnGamma (lapIter (u + ρ + 1) Parity.blank) q ∧ OnGamma (lapIter (u + ρ + 2) Parity.blank) q) := by
  -- the laps u, …, u + ρ do not carry q
  have hoff : ∀ m, m < ρ + 1 → ¬ OnGamma (lapIter (u + m) Parity.blank) q := by
    intro m hm hg
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m (Nat.le_of_lt_succ hm) q hg
    rw [hq] at hz
    exact parity_one_ne_zero hz
  -- the label of q: unchanged up to u + ρ + 1, then updated by the laps u + ρ + 1 and u + ρ + 2
  have h1 := historyParity_blank_const_off_gamma u (ρ + 1) q hoff
  rw [← Nat.add_assoc] at h1
  have h2 := history_label_succ (u + ρ + 1) q
  have h3 := history_label_succ (u + ρ + 1 + 1) q
  have ev : v = u + ρ + 1 + 1 + 1 := by omega
  have hd : labelDifference u v q =
      gammaParity (lapIter (u + ρ + 1) Parity.blank) q + gammaParity (lapIter (u + ρ + 1 + 1) Parity.blank) q := by
    show historyParity Parity.blank blank_blockAligned u q + historyParity Parity.blank blank_blockAligned v q = _
    rw [ev, h3, h2, h1]
    generalize historyParity Parity.blank blank_blockAligned u q = a
    generalize gammaParity (lapIter (u + ρ + 1) Parity.blank) q = g₁
    generalize gammaParity (lapIter (u + ρ + 1 + 1) Parity.blank) q = g₂
    revert a g₁ g₂
    decide
  have e₂ : u + ρ + 2 = u + ρ + 1 + 1 := by omega
  rw [e₂]
  rw [hd] at hq
  by_cases g₁ : OnGamma (lapIter (u + ρ + 1) Parity.blank) q <;>
    by_cases g₂ : OnGamma (lapIter (u + ρ + 1 + 1) Parity.blank) q
  · rw [gammaParity_of _ _ g₁, gammaParity_of _ _ g₂] at hq
    exact absurd hq (by decide)
  · exact Or.inl ⟨g₁, g₂⟩
  · exact Or.inr ⟨g₁, g₂⟩
  · rw [gammaParity_of_not _ _ g₁, gammaParity_of_not _ _ g₂] at hq
    exact absurd hq (by decide)

/-- Proved again (`Classification.lean` line 204, unchanged): r = u + ρ is even, since u and v = u + ρ + 3 are odd. -/
private theorem lap_r_even (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (hgap : v = u + ρ + 3) :
    (u + ρ) % 2 = 0 := by
  omega

/-- Proved again (`Classification.lean` line 214, unchanged): the parity of an odd lap index is 1. -/
private theorem natParity_eq_one_of_odd_index (n : Nat) (hn : n % 2 = 1) : natParity n = 1 :=
  Fin.ext hn

/-- Proved again (`Classification.lean` line 218, unchanged): the parity of an even lap index is 0. -/
private theorem natParity_eq_zero_of_even_index (n : Nat) (hn : n % 2 = 0) : natParity n = 0 :=
  Fin.ext hn

/-- Proved again (`Classification.lean` line 222, unchanged): a half-edge on Γ_m has the label `natParity m` at m. -/
private theorem history_label_on_gamma (m : Nat) (p : LatticeHalfEdge)
    (hg : OnGamma (lapIter m Parity.blank) p) :
    historyParity Parity.blank blank_blockAligned m p = natParity m := by
  have h0 : (stageCertificate Parity.blank blank_blockAligned m).τ p =
      historyParity Parity.blank blank_blockAligned m p :=
    stageCertificate_eq_history Parity.blank blank_blockAligned m p
  rw [← h0, (stageCertificate Parity.blank blank_blockAligned m).gamma_label hg, originIter_eq]
  exact zero_add_parity_table (natParity m)

/-- Step (1), adapted from `support_profile` (`Classification.lean` line 232): the carriages of q with δ q = 1. -/
private theorem support_onGamma_profile (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    (∀ k, k ≤ ρ → ¬ OnGamma (lapIter (u + k) Parity.blank) q) ∧
      (historyParity Parity.blank blank_blockAligned u q = 1 →
        OnGamma (lapIter (u + ρ + 1) Parity.blank) q ∧ ¬ OnGamma (lapIter (u + ρ + 2) Parity.blank) q) ∧
      (historyParity Parity.blank blank_blockAligned u q = 0 →
        ¬ OnGamma (lapIter (u + ρ + 1) Parity.blank) q ∧ OnGamma (lapIter (u + ρ + 2) Parity.blank) q) := by
  -- the laps u, …, u + ρ do not carry q (`labelDifference_zero_on_gamma`)
  have hoff : ∀ m, m < ρ + 1 → ¬ OnGamma (lapIter (u + m) Parity.blank) q := by
    intro m hm hg
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m (Nat.le_of_lt_succ hm) q hg
    rw [hq] at hz
    exact parity_one_ne_zero hz
  -- so its label at the return u + ρ + 1 is its label at u
  have hc := historyParity_blank_const_off_gamma u (ρ + 1) q hoff
  rw [← Nat.add_assoc] at hc
  have hr := lap_r_even u v ρ hu hv hgap
  refine ⟨fun k hk => hoff k (Nat.lt_succ_of_le hk), ?_⟩
  rcases onGamma_succ_xor_succ_succ u v ρ hu hv h hρ hgap q hq with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
  · -- carried by the lap u + ρ + 1: its label at that return is natParity (u + ρ + 1) = 1
    have l₁ := history_label_on_gamma (u + ρ + 1) q g₁
    rw [hc, natParity_eq_one_of_odd_index (u + ρ + 1) (by omega)] at l₁
    exact ⟨fun _ => ⟨g₁, g₂⟩, fun h0 => absurd (l₁.symm.trans h0) parity_one_ne_zero⟩
  · -- carried by the lap u + ρ + 2 only: its label at that return is natParity (u + ρ + 2) = 0
    have l₂ := history_label_on_gamma (u + ρ + 2) q g₂
    have s₁ := history_label_succ (u + ρ + 1) q
    have e₂ : u + ρ + 1 + 1 = u + ρ + 2 := by omega
    rw [e₂, gammaParity_of_not _ _ g₁, parity_add_zero, hc] at s₁
    rw [s₁, natParity_eq_zero_of_even_index (u + ρ + 2) (by omega)] at l₂
    exact ⟨fun h1 => absurd (h1.symm.trans l₂) parity_one_ne_zero, fun _ => ⟨g₁, g₂⟩⟩

/-- Index arithmetic: a lap m with u ≤ m < v = u + ρ + 3 is u + k with k ≤ ρ, or u + ρ + 1, or u + ρ + 2. -/
private theorem lap_cases (u v ρ m : Nat) (hgap : v = u + ρ + 3) (hum : u ≤ m) (hmv : m < v) :
    (∃ k, k ≤ ρ ∧ m = u + k) ∨ m = u + ρ + 1 ∨ m = u + ρ + 2 := by
  by_cases hk : m ≤ u + ρ
  · exact Or.inl ⟨m - u, by omega, by omega⟩
  · by_cases h1 : m = u + ρ + 1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (by omega))

/-- Index arithmetic: a lap m with u ≤ m ≤ v = u + ρ + 3 is u + k with k ≤ ρ, u + ρ + 1, u + ρ + 2 or u + ρ + 3. -/
private theorem lap_cases_le (u v ρ m : Nat) (hgap : v = u + ρ + 3) (hum : u ≤ m) (hmv : m ≤ v) :
    (∃ k, k ≤ ρ ∧ m = u + k) ∨ m = u + ρ + 1 ∨ m = u + ρ + 2 ∨ m = u + ρ + 3 := by
  by_cases hk : m ≤ u + ρ
  · exact Or.inl ⟨m - u, by omega, by omega⟩
  · by_cases h1 : m = u + ρ + 1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : m = u + ρ + 2
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Index arithmetic: u + k with k ≤ ρ is not u + ρ + 1. -/
private theorem offset_ne_r1 (u ρ k : Nat) (hk : k ≤ ρ) : u + k ≠ u + ρ + 1 := by
  omega

/-- Index arithmetic: u + k with k ≤ ρ is not u + ρ + 2. -/
private theorem offset_ne_r2 (u ρ k : Nat) (hk : k ≤ ρ) : u + k ≠ u + ρ + 2 := by
  omega

/-- Index arithmetic: u + ρ + 1 is not u + ρ + 2. -/
private theorem r1_ne_r2 (u ρ : Nat) : u + ρ + 1 ≠ u + ρ + 2 := by
  omega

/-- Index arithmetic: u ≤ u + ρ, u ≤ u + ρ + 1 and u ≤ u + ρ + 2. -/
private theorem u_le_laps (u ρ : Nat) : u ≤ u + ρ ∧ u ≤ u + ρ + 1 ∧ u ≤ u + ρ + 2 :=
  ⟨by omega, by omega, by omega⟩

/-- Index arithmetic: u + ρ, u + ρ + 1 and u + ρ + 2 lie below v = u + ρ + 3. -/
private theorem laps_lt_v (u v ρ : Nat) (hgap : v = u + ρ + 3) :
    u + ρ < v ∧ u + ρ + 1 < v ∧ u + ρ + 2 < v :=
  ⟨by omega, by omega, by omega⟩

/-- Index arithmetic: m + 1 = u + ρ + 1 gives m = u + ρ. -/
private theorem pred_r1 (u ρ m : Nat) (hm : m + 1 = u + ρ + 1) : m = u + ρ := by
  omega

/-- Index arithmetic: m + 1 = u + ρ + 2 gives m = u + ρ + 1. -/
private theorem pred_r2 (u ρ m : Nat) (hm : m + 1 = u + ρ + 2) : m = u + ρ + 1 := by
  omega

/-- Index arithmetic: u + ρ + 2 = (u + ρ + 1) + 1 and u + ρ + 3 = (u + ρ + 2) + 1. -/
private theorem succ_laps (u ρ : Nat) : u + ρ + 2 = u + ρ + 1 + 1 ∧ u + ρ + 3 = u + ρ + 2 + 1 :=
  ⟨by omega, by omega⟩

/-- Index arithmetic: u ≤ j, j < v = u + ρ + 3 and u ≠ j for the carrying lap j. -/
private theorem carryingLap_bounds (u v ρ : Nat) (q : LatticeHalfEdge) (hgap : v = u + ρ + 3) :
    u ≤ carryingLap u ρ q ∧ carryingLap u ρ q < v ∧ u ≠ carryingLap u ρ q := by
  rcases carryingLap_cases u ρ q with ⟨-, hj⟩ | ⟨-, hj⟩
  · rw [hj]
    exact ⟨by omega, by omega, by omega⟩
  · rw [hj]
    exact ⟨by omega, by omega, by omega⟩

/-- **The one carrying lap of a support curve in [u, v).** For odd return indices `u < v` of the blank start with
equal return data, least single-pass offset ρ and `v = u + ρ + 3`, a half-edge `q` with label difference 1 and every
half-edge `z` connected to `q` in the tiling of the stage field at `u`: for every lap `m` with u ≤ m < v, the origin
curve of the stage field at `m` contains `z` exactly when `m` is the carrying lap of `q` (u + ρ + 1 when the actual
history label of `q` at `u` is 1, u + ρ + 2 when it is 0). -/
theorem support_curve_onGamma_iff_carryingLap_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) (z : LatticeHalfEdge)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q z) (m : Nat) (hum : u ≤ m) (hmv : m < v) :
    OnGamma (lapIter m Parity.blank) z ↔ m = carryingLap u ρ q := by
  obtain ⟨hδz, hhz⟩ := support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap q z hq hz
  obtain ⟨hoff, hb1, hb0⟩ := support_onGamma_profile u v ρ hu hv h hρ hgap z hδz
  rcases carryingLap_cases u ρ q with ⟨hb, hj⟩ | ⟨hb, hj⟩
  · obtain ⟨g₁, g₂⟩ := hb1 (hhz.trans hb)
    rw [hj]
    rcases lap_cases u v ρ m hgap hum hmv with ⟨k, hk, e⟩ | e | e
    · rw [e]
      exact ⟨fun hg => absurd hg (hoff k hk), fun e' => absurd e' (offset_ne_r1 u ρ k hk)⟩
    · rw [e]
      exact ⟨fun _ => rfl, fun _ => g₁⟩
    · rw [e]
      exact ⟨fun hg => absurd hg g₂, fun e' => absurd e' (r1_ne_r2 u ρ).symm⟩
  · obtain ⟨g₁, g₂⟩ := hb0 (hhz.trans hb)
    rw [hj]
    rcases lap_cases u v ρ m hgap hum hmv with ⟨k, hk, e⟩ | e | e
    · rw [e]
      exact ⟨fun hg => absurd hg (hoff k hk), fun e' => absurd e' (offset_ne_r2 u ρ k hk)⟩
    · rw [e]
      exact ⟨fun hg => absurd hg g₁, fun e' => absurd e' (r1_ne_r2 u ρ)⟩
    · rw [e]
      exact ⟨fun _ => rfl, fun _ => g₂⟩

/-- Step (2): at a cell incident to the curve of q, mask membership, the zero prefix and the four rows
with b = h_u(q). -/
private theorem incident_counts (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (x : Cell) (hx : CurveIncident u q x) :
    returnMask u v x ∧ (∀ k, k < ρ → visitCount (lapIter (u + k) Parity.blank) x = 0) ∧
      (parity (lapIter u Parity.blank x) = 0 → historyParity Parity.blank blank_blockAligned u q = 0 →
        visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧ visitCount (lapIter (u + ρ + 1) Parity.blank) x = 0 ∧
          visitCount (lapIter (u + ρ + 2) Parity.blank) x = 1) ∧
      (parity (lapIter u Parity.blank x) = 0 → historyParity Parity.blank blank_blockAligned u q = 1 →
        visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧ visitCount (lapIter (u + ρ + 1) Parity.blank) x = 1 ∧
          visitCount (lapIter (u + ρ + 2) Parity.blank) x = 0) ∧
      (parity (lapIter u Parity.blank x) = 1 → historyParity Parity.blank blank_blockAligned u q = 0 →
        visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧ visitCount (lapIter (u + ρ + 1) Parity.blank) x = 1 ∧
          visitCount (lapIter (u + ρ + 2) Parity.blank) x = 2) ∧
      (parity (lapIter u Parity.blank x) = 1 → historyParity Parity.blank blank_blockAligned u q = 1 →
        visitCount (lapIter (u + ρ) Parity.blank) x = 1 ∧ visitCount (lapIter (u + ρ + 1) Parity.blank) x = 2 ∧
          visitCount (lapIter (u + ρ + 2) Parity.blank) x = 0) := by
  obtain ⟨s, hs⟩ := (curveIncident_iff u q x).mp hx
  obtain ⟨hδs, hhs⟩ := support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap q ⟨x, s⟩ hq hs
  have hmask := (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx).1
  obtain ⟨hz, hrows⟩ :=
    PlateauMaskVisitClassification.returnMask_visit_classification_of_gap_three u v ρ hu hv huv h hρ hgap x hmask
  obtain ⟨r₁, r₂, r₃, r₄⟩ := hrows s hδs
  rw [hhs] at r₁ r₂ r₃ r₄
  exact ⟨hmask, hz, fun hp hb => r₁.mp ⟨hp, hb⟩, fun hp hb => r₂.mp ⟨hp, hb⟩, fun hp hb => r₃.mp ⟨hp, hb⟩,
    fun hp hb => r₄.mp ⟨hp, hb⟩⟩

/-- Step (3): the symbol parity of a mask cell at r, at r + 1 (if n_r = 0) and at r + 2 (if n_r = n_{r+1} = 0) is p. -/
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

/-- Step (4): one lap that does not exchange `x` keeps its tile (`tiling_lap_of_not`, `lapIter_succ'`). -/
private theorem tile_succ_of_not (m : Nat) (x : Cell) (hn : ¬ Exchanged (lapIter m Parity.blank) x) :
    tiling (lapIter (m + 1) Parity.blank) x = tiling (lapIter m Parity.blank) x := by
  rw [lapIter_succ']
  exact tiling_lap_of_not _ x hn

/-- Step (4): one lap that exchanges `x` switches its tile (`tiling_lap_of`, `lapIter_succ'`). -/
private theorem tile_succ_of (m : Nat) (x : Cell) (he : Exchanged (lapIter m Parity.blank) x) :
    tiling (lapIter (m + 1) Parity.blank) x = (tiling (lapIter m Parity.blank) x).switch := by
  rw [lapIter_succ']
  exact tiling_lap_of _ x he

/-- Step (4): a lap that exchanges `x` exactly when `P` switches its tile under `P` and keeps it otherwise. -/
private theorem tile_step (m : Nat) (x : Cell) (P : Prop) (hE : Exchanged (lapIter m Parity.blank) x ↔ P) :
    (P → tiling (lapIter (m + 1) Parity.blank) x = (tiling (lapIter m Parity.blank) x).switch) ∧
      (¬ P → tiling (lapIter (m + 1) Parity.blank) x = tiling (lapIter m Parity.blank) x) :=
  ⟨fun hP => tile_succ_of m x (hE.mpr hP), fun hP => tile_succ_of_not m x (fun he => hP (hE.mp he))⟩

/-- Step (4): laps that do not visit `x` keep its tile, T_{i+n}(x) = T_i(x) if n_{i+k}(x) = 0 for every k < n. -/
private theorem tile_const_of_zero (i n : Nat) (x : Cell)
    (hz : ∀ k, k < n → visitCount (lapIter (i + k) Parity.blank) x = 0) :
    tiling (lapIter (i + n) Parity.blank) x = tiling (lapIter i Parity.blank) x := by
  induction n with
  | zero => rw [Nat.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, tile_succ_of_not (i + n) x (not_exchanged_of_zero _ x (hz n (Nat.lt_succ_self n)))]
    exact ih (fun k hk => hz k (Nat.lt_succ_of_lt hk))

/-- Step (3): the exchanges of a cell incident to the curve of q on the laps r, r + 1 and r + 2, by the rows. -/
private theorem incident_exchanges (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (x : Cell) (hx : CurveIncident u q x) :
    (historyParity Parity.blank blank_blockAligned u q = 1 →
      (Exchanged (lapIter (u + ρ) Parity.blank) x ↔ parity (lapIter u Parity.blank x) = 1) ∧
      (Exchanged (lapIter (u + ρ + 1) Parity.blank) x ↔ parity (lapIter u Parity.blank x) = 1) ∧
      ¬ Exchanged (lapIter (u + ρ + 2) Parity.blank) x) ∧
    (historyParity Parity.blank blank_blockAligned u q = 0 →
      ¬ Exchanged (lapIter (u + ρ) Parity.blank) x ∧
      (Exchanged (lapIter (u + ρ + 1) Parity.blank) x ↔ parity (lapIter u Parity.blank x) = 1) ∧
      (Exchanged (lapIter (u + ρ + 2) Parity.blank) x ↔ parity (lapIter u Parity.blank x) = 1)) := by
  obtain ⟨hmask, -, c₀₀, c₀₁, c₁₀, c₁₁⟩ := incident_counts u v ρ hu hv huv h hρ hgap q hq x hx
  obtain ⟨pr, pr1, pr2⟩ := parity_last_laps u v ρ hu hv h hρ x hmask
  constructor
  · intro hb
    rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
    · obtain ⟨n₀, n₁, n₂⟩ := c₀₁ hp hb
      have hp1 : ¬ parity (lapIter u Parity.blank x) = 1 := fun e => parity_one_ne_zero (e.symm.trans hp)
      refine ⟨⟨fun he => absurd he (not_exchanged_of_zero _ x n₀), fun e => absurd e hp1⟩,
        ⟨fun he => ?_, fun e => absurd e hp1⟩, not_exchanged_of_zero _ x n₂⟩
      rw [exchanged_single_iff _ x n₁, pr1 n₀] at he
      exact absurd he hp1
    · obtain ⟨n₀, n₁, n₂⟩ := c₁₁ hp hb
      refine ⟨⟨fun _ => hp, fun _ => ?_⟩, ⟨fun _ => hp, fun _ => exchanged_of_double _ x n₁⟩,
        not_exchanged_of_zero _ x n₂⟩
      rw [exchanged_single_iff _ x n₀, pr]
      exact hp
  · intro hb
    rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
    · obtain ⟨n₀, n₁, n₂⟩ := c₀₀ hp hb
      have hp1 : ¬ parity (lapIter u Parity.blank x) = 1 := fun e => parity_one_ne_zero (e.symm.trans hp)
      refine ⟨not_exchanged_of_zero _ x n₀, ⟨fun he => absurd he (not_exchanged_of_zero _ x n₁),
        fun e => absurd e hp1⟩, ⟨fun he => ?_, fun e => absurd e hp1⟩⟩
      rw [exchanged_single_iff _ x n₂, pr2 n₀ n₁] at he
      exact absurd he hp1
    · obtain ⟨n₀, n₁, n₂⟩ := c₁₀ hp hb
      refine ⟨not_exchanged_of_zero _ x n₀, ⟨fun _ => hp, fun _ => ?_⟩,
        ⟨fun _ => hp, fun _ => exchanged_of_double _ x n₂⟩⟩
      rw [exchanged_single_iff _ x n₁, pr1 n₀]
      exact hp

/-- Step (4): the tile of a cell incident to the curve of q at the laps u + k (k ≤ ρ), r + 1, r + 2 and r + 3. -/
private theorem incident_tiles (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (x : Cell) (hx : CurveIncident u q x) :
    (∀ k, k ≤ ρ → tiling (lapIter (u + k) Parity.blank) x = tiling (lapIter u Parity.blank) x) ∧
      (historyParity Parity.blank blank_blockAligned u q = 1 →
        (parity (lapIter u Parity.blank x) = 1 →
          tiling (lapIter (u + ρ + 1) Parity.blank) x = (tiling (lapIter u Parity.blank) x).switch) ∧
        (parity (lapIter u Parity.blank x) = 0 →
          tiling (lapIter (u + ρ + 1) Parity.blank) x = tiling (lapIter u Parity.blank) x) ∧
        tiling (lapIter (u + ρ + 2) Parity.blank) x = tiling (lapIter u Parity.blank) x ∧
        tiling (lapIter (u + ρ + 3) Parity.blank) x = tiling (lapIter u Parity.blank) x) ∧
      (historyParity Parity.blank blank_blockAligned u q = 0 →
        tiling (lapIter (u + ρ + 1) Parity.blank) x = tiling (lapIter u Parity.blank) x ∧
        (parity (lapIter u Parity.blank x) = 1 →
          tiling (lapIter (u + ρ + 2) Parity.blank) x = (tiling (lapIter u Parity.blank) x).switch) ∧
        (parity (lapIter u Parity.blank x) = 0 →
          tiling (lapIter (u + ρ + 2) Parity.blank) x = tiling (lapIter u Parity.blank) x) ∧
        tiling (lapIter (u + ρ + 3) Parity.blank) x = tiling (lapIter u Parity.blank) x) := by
  obtain ⟨-, hz, -, -, -, -⟩ := incident_counts u v ρ hu hv huv h hρ hgap q hq x hx
  obtain ⟨eb1, eb0⟩ := incident_exchanges u v ρ hu hv huv h hρ hgap q hq x hx
  obtain ⟨e₂, e₃⟩ := succ_laps u ρ
  have tk : ∀ k, k ≤ ρ → tiling (lapIter (u + k) Parity.blank) x = tiling (lapIter u Parity.blank) x :=
    fun k hk => tile_const_of_zero u k x (fun k' hk' => hz k' (Nat.lt_of_lt_of_le hk' hk))
  have tr := tk ρ (Nat.le_refl ρ)
  refine ⟨tk, fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨x₀, x₁, x₂⟩ := eb1 hb
    obtain ⟨s₀, n₀⟩ := tile_step (u + ρ) x _ x₀
    obtain ⟨s₁, n₁⟩ := tile_step (u + ρ + 1) x _ x₁
    have t₂ := tile_succ_of_not (u + ρ + 2) x x₂
    rw [← e₂] at s₁ n₁
    rw [← e₃] at t₂
    rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
    · have hp1 : ¬ parity (lapIter u Parity.blank x) = 1 := fun e => parity_one_ne_zero (e.symm.trans hp)
      have a₁ := (n₀ hp1).trans tr
      have a₂ := (n₁ hp1).trans a₁
      exact ⟨fun e => absurd e hp1, fun _ => a₁, a₂, t₂.trans a₂⟩
    · have a₁ : tiling (lapIter (u + ρ + 1) Parity.blank) x = (tiling (lapIter u Parity.blank) x).switch := by
        rw [s₀ hp, tr]
      have a₂ : tiling (lapIter (u + ρ + 2) Parity.blank) x = tiling (lapIter u Parity.blank) x := by
        rw [s₁ hp, a₁, Tile.switch_involutive]
      exact ⟨fun _ => a₁, fun e => absurd (hp.symm.trans e) parity_one_ne_zero, a₂, t₂.trans a₂⟩
  · obtain ⟨x₀, x₁, x₂⟩ := eb0 hb
    have t₁ := tile_succ_of_not (u + ρ) x x₀
    obtain ⟨s₁, n₁⟩ := tile_step (u + ρ + 1) x _ x₁
    obtain ⟨s₂, n₂⟩ := tile_step (u + ρ + 2) x _ x₂
    rw [← e₂] at s₁ n₁
    rw [← e₃] at s₂ n₂
    have a₁ := t₁.trans tr
    rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
    · have hp1 : ¬ parity (lapIter u Parity.blank x) = 1 := fun e => parity_one_ne_zero (e.symm.trans hp)
      have a₂ := (n₁ hp1).trans a₁
      exact ⟨a₁, fun e => absurd e hp1, fun _ => a₂, (n₂ hp1).trans a₂⟩
    · have a₂ : tiling (lapIter (u + ρ + 2) Parity.blank) x = (tiling (lapIter u Parity.blank) x).switch := by
        rw [s₁ hp, a₁]
      have a₃ : tiling (lapIter (u + ρ + 3) Parity.blank) x = tiling (lapIter u Parity.blank) x := by
        rw [s₂ hp, a₂, Tile.switch_involutive]
      exact ⟨a₁, fun _ => a₂, fun e => absurd (hp.symm.trans e) parity_one_ne_zero, a₃⟩

/-- Proved again (`SupportSide.lean` line 100, unchanged): δ at a side of `x` is δ at the entry side of its arc in
T_u. -/
private theorem labelDifference_arcEntry (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (x : Cell) (s : Side) :
    labelDifference u v ⟨x, s⟩ =
      labelDifference u v ⟨x, arcEntry (oddColour x) (tiling (lapIter u Parity.blank) x) s⟩ := by
  rcases arcEntry_mem (oddColour x) (tiling (lapIter u Parity.blank) x) s with e | e
  · rw [e]
  · rw [e]
    exact ((labelDifference_admissible u v hu hv h).arc_constant ⟨x, s⟩).symm

/-- Step (5): at a mask cell passed once by a lap carrying no supporting side, an entry side is carried
iff δ = 0 there. -/
private theorem entry_onGamma_iff_of_single (u v : Nat) (x : Cell) (hx : returnMask u v x) (σ : SymbolField)
    (hc : visitCount σ x = 1) (hoff : ∀ s : Side, labelDifference u v ⟨x, s⟩ = 1 → ¬ OnGamma σ ⟨x, s⟩) :
    (OnGamma σ ⟨x, (entryPair (oddColour x)).1⟩ ↔ labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 0) ∧
      (OnGamma σ ⟨x, (entryPair (oddColour x)).2⟩ ↔ labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = 0) := by
  rcases entry_sides_of_changeMask (labelDifference u v) x hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have n₁ := hoff _ h₁
    rcases (visitCount_one_iff σ x).mp hc with ⟨g₁, -⟩ | ⟨-, g₂⟩
    · exact absurd g₁ n₁
    · exact ⟨⟨fun g => absurd g n₁, fun e => absurd (h₁.symm.trans e) parity_one_ne_zero⟩,
        ⟨fun _ => h₂, fun _ => g₂⟩⟩
  · have n₂ := hoff _ h₂
    rcases (visitCount_one_iff σ x).mp hc with ⟨g₁, -⟩ | ⟨-, g₂⟩
    · exact ⟨⟨fun _ => h₁, fun _ => g₁⟩,
        ⟨fun g => absurd g n₂, fun e => absurd (h₂.symm.trans e) parity_one_ne_zero⟩⟩
    · exact absurd g₂ n₂

/-- Step (5): with the tile of T_u at `x` and the hypotheses above, any side is carried iff its δ is 0. -/
private theorem sides_onGamma_iff_of_single (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (x : Cell) (hx : returnMask u v x) (σ : SymbolField)
    (hc : visitCount σ x = 1) (hT : tiling σ x = tiling (lapIter u Parity.blank) x)
    (hoff : ∀ s : Side, labelDifference u v ⟨x, s⟩ = 1 → ¬ OnGamma σ ⟨x, s⟩) (s : Side) :
    OnGamma σ ⟨x, s⟩ ↔ labelDifference u v ⟨x, s⟩ = 0 := by
  have hOn : OnGamma σ ⟨x, s⟩ ↔
      OnGamma σ ⟨x, arcEntry (oddColour x) (tiling (lapIter u Parity.blank) x) s⟩ := by
    rw [← hT]
    exact (onGamma_arcEntry σ x s).symm
  rw [hOn, labelDifference_arcEntry u v hu hv h x s]
  have hent := entry_onGamma_iff_of_single u v x hx σ hc hoff
  rcases (entry_iff_pair (oddColour x) _).mp
      (arcEntry_entry (oddColour x) (tiling (lapIter u Parity.blank) x) s) with e | e
  · rw [e]
    exact hent.1
  · rw [e]
    exact hent.2

/-- **The passes and exchanges of a cell incident to a support curve on the carrying lap and the lap before it.**
Under the hypotheses of `support_curve_onGamma_iff_carryingLap_of_gap_three`, for a half-edge `q` with label
difference 1, its carrying lap j and a cell `x` incident to its curve in the tiling at `u`, with p the parity of the
symbol of `x` at the return `u`: the lap before j (every `m` with m + 1 = j) visits `x` p times (0 or 1), exchanges
`x` exactly when p = 1, and carries a side ⟨x, s⟩ exactly when p = 1 and ⟨x, s⟩ has label difference 0 (the arc of `x`
that is not on the curve of `q`); and the lap j visits `x` 1 + p times and exchanges `x` exactly when p = 1. -/
theorem support_curve_incident_cell_passes_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) (x : Cell) (hx : CurveIncident u q x) :
    (∀ m : Nat, m + 1 = carryingLap u ρ q →
      (visitCount (lapIter m Parity.blank) x = (parity (lapIter u Parity.blank x)).val ∧
        (Exchanged (lapIter m Parity.blank) x ↔ parity (lapIter u Parity.blank x) = 1) ∧
        ∀ s : Side, (OnGamma (lapIter m Parity.blank) ⟨x, s⟩ ↔
          (parity (lapIter u Parity.blank x) = 1 ∧ labelDifference u v ⟨x, s⟩ = 0)))) ∧
      visitCount (lapIter (carryingLap u ρ q) Parity.blank) x = 1 + (parity (lapIter u Parity.blank x)).val ∧
      (Exchanged (lapIter (carryingLap u ρ q) Parity.blank) x ↔ parity (lapIter u Parity.blank x) = 1) := by
  obtain ⟨hmask, -, c₀₀, c₀₁, c₁₀, c₁₁⟩ := incident_counts u v ρ hu hv huv h hρ hgap q hq x hx
  obtain ⟨eb1, eb0⟩ := incident_exchanges u v ρ hu hv huv h hρ hgap q hq x hx
  obtain ⟨tk, -, tb0⟩ := incident_tiles u v ρ hu hv huv h hρ hgap q hq x hx
  have hK := (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx).2.1
  have hoffK : ∀ m, u ≤ m → m < v → m ≠ carryingLap u ρ q → ∀ s : Side, labelDifference u v ⟨x, s⟩ = 1 →
      ¬ OnGamma (lapIter m Parity.blank) ⟨x, s⟩ := fun m hum hmv hne s hs hg =>
    hne ((support_curve_onGamma_iff_carryingLap_of_gap_three u v ρ hu hv huv h hρ hgap q hq ⟨x, s⟩
      ((hK s).mpr hs) m hum hmv).mp hg)
  obtain ⟨lt₀, lt₁, -⟩ := laps_lt_v u v ρ hgap
  obtain ⟨le₀, le₁, -⟩ := u_le_laps u ρ
  rcases carryingLap_cases u ρ q with ⟨hb, hj⟩ | ⟨hb, hj⟩
  · -- b = 1: the carrying lap is r + 1 and the lap before it is r
    obtain ⟨x₀, x₁, -⟩ := eb1 hb
    have hne₀ : u + ρ ≠ carryingLap u ρ q := fun e => (offset_ne_r1 u ρ ρ (Nat.le_refl ρ)) (e.trans hj)
    rw [hj]
    refine ⟨fun m hm => ?_, ?_, x₁⟩
    · rw [pred_r1 u ρ m hm]
      refine ⟨?_, x₀, fun s => ?_⟩
      · rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
        · rw [hp]
          exact (c₀₁ hp hb).1
        · rw [hp]
          exact (c₁₁ hp hb).1
      · rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
        · have hn := (c₀₁ hp hb).1
          exact ⟨fun hg => absurd hg ((visitCount_zero_iff _ x).mp hn s),
            fun hc => absurd (hc.1.symm.trans hp) parity_one_ne_zero⟩
        · have hn := (c₁₁ hp hb).1
          have hs := sides_onGamma_iff_of_single u v hu hv h x hmask (lapIter (u + ρ) Parity.blank) hn
            (tk ρ (Nat.le_refl ρ)) (hoffK (u + ρ) le₀ lt₀ hne₀) s
          exact hs.trans ⟨fun hd => ⟨hp, hd⟩, fun hc => hc.2⟩
    · rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
      · rw [hp]
        exact (c₀₁ hp hb).2.1
      · rw [hp]
        exact (c₁₁ hp hb).2.1
  · -- b = 0: the carrying lap is r + 2 and the lap before it is r + 1
    obtain ⟨-, x₁, x₂⟩ := eb0 hb
    have hne₁ : u + ρ + 1 ≠ carryingLap u ρ q := fun e => (r1_ne_r2 u ρ) (e.trans hj)
    rw [hj]
    refine ⟨fun m hm => ?_, ?_, x₂⟩
    · rw [pred_r2 u ρ m hm]
      refine ⟨?_, x₁, fun s => ?_⟩
      · rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
        · rw [hp]
          exact (c₀₀ hp hb).2.1
        · rw [hp]
          exact (c₁₀ hp hb).2.1
      · rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
        · have hn := (c₀₀ hp hb).2.1
          exact ⟨fun hg => absurd hg ((visitCount_zero_iff _ x).mp hn s),
            fun hc => absurd (hc.1.symm.trans hp) parity_one_ne_zero⟩
        · have hn := (c₁₀ hp hb).2.1
          have hs := sides_onGamma_iff_of_single u v hu hv h x hmask (lapIter (u + ρ + 1) Parity.blank) hn
            (tb0 hb).1 (hoffK (u + ρ + 1) le₁ lt₁ hne₁) s
          exact hs.trans ⟨fun hd => ⟨hp, hd⟩, fun hc => hc.2⟩
    · rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
      · rw [hp]
        exact (c₀₀ hp hb).2.2
      · rw [hp]
        exact (c₁₀ hp hb).2.2

/-- **The tiles of a cell incident to a support curve from u to v.** Under the hypotheses of
`support_curve_onGamma_iff_carryingLap_of_gap_three`, for a half-edge `q` with label difference 1, its carrying lap
j and a cell `x` incident to its curve in the tiling at `u`: at every lap index `m` with u ≤ m ≤ v other than j the
tile of `x` in the tiling of the stage field at `m` is its tile at `u`; at j it is the switched tile when the symbol
of `x` at `u` is odd and the same tile when that symbol is even. -/
theorem support_curve_incident_cell_tiles_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) (x : Cell) (hx : CurveIncident u q x) :
    (∀ m : Nat, u ≤ m → m ≤ v → m ≠ carryingLap u ρ q →
      tiling (lapIter m Parity.blank) x = tiling (lapIter u Parity.blank) x) ∧
      (parity (lapIter u Parity.blank x) = 1 →
        tiling (lapIter (carryingLap u ρ q) Parity.blank) x = (tiling (lapIter u Parity.blank) x).switch) ∧
      (parity (lapIter u Parity.blank x) = 0 →
        tiling (lapIter (carryingLap u ρ q) Parity.blank) x = tiling (lapIter u Parity.blank) x) := by
  obtain ⟨tk, tb1, tb0⟩ := incident_tiles u v ρ hu hv huv h hρ hgap q hq x hx
  rcases carryingLap_cases u ρ q with ⟨hb, hj⟩ | ⟨hb, hj⟩
  · obtain ⟨a₁s, a₁, a₂, a₃⟩ := tb1 hb
    rw [hj]
    refine ⟨fun m hum hmv hne => ?_, a₁s, a₁⟩
    rcases lap_cases_le u v ρ m hgap hum hmv with ⟨k, hk, e⟩ | e | e | e
    · rw [e]
      exact tk k hk
    · exact absurd e hne
    · rw [e]
      exact a₂
    · rw [e]
      exact a₃
  · obtain ⟨a₁, a₂s, a₂, a₃⟩ := tb0 hb
    rw [hj]
    refine ⟨fun m hum hmv hne => ?_, a₂s, a₂⟩
    rcases lap_cases_le u v ρ m hgap hum hmv with ⟨k, hk, e⟩ | e | e | e
    · rw [e]
      exact tk k hk
    · rw [e]
      exact a₁
    · exact absurd e hne
    · rw [e]
      exact a₃

/-- **The component of q from u to v.** Under the hypotheses of `support_curve_onGamma_iff_carryingLap_of_gap_three`,
for a half-edge `q` with label difference 1 and its carrying lap j: at every lap index `m` with u ≤ m ≤ v other than j,
a half-edge is connected to `q` in the tiling of the stage field at `m` exactly when it is connected to `q` in the
tiling at `u`; every half-edge connected to `q` at `u` is connected to `q` at j; `q` is connected to the axis edge at
j; and `q` is not connected to the axis edge at `u`. -/
theorem support_curve_component_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) :
    (∀ m : Nat, u ≤ m → m ≤ v → m ≠ carryingLap u ρ q → ∀ z : LatticeHalfEdge,
      ((tiling (lapIter m Parity.blank)).CurveConnected q z ↔ (tiling (lapIter u Parity.blank)).CurveConnected q z)) ∧
      (∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected q z →
        (tiling (lapIter (carryingLap u ρ q) Parity.blank)).CurveConnected q z) ∧
      (tiling (lapIter (carryingLap u ρ q) Parity.blank)).CurveConnected q axisEdge ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q axisEdge := by
  obtain ⟨hju, hjv, hne⟩ := carryingLap_bounds u v ρ q hgap
  have hqK : (tiling (lapIter u Parity.blank)).CurveConnected q q := .refl _
  have hgj : (tiling (lapIter (carryingLap u ρ q) Parity.blank)).CurveConnected axisEdge q :=
    (support_curve_onGamma_iff_carryingLap_of_gap_three u v ρ hu hv huv h hρ hgap q hq q hqK
      (carryingLap u ρ q) hju hjv).mpr rfl
  refine ⟨fun m hum hmv hmj z => ?_, fun z hz => ?_, (Configuration.curve_equivalence _).symm hgj, fun hax => ?_⟩
  · exact connected_iff_of_agree (tiling (lapIter u Parity.blank)) (tiling (lapIter m Parity.blank)) q
      (fun w hw => (support_curve_incident_cell_tiles_of_gap_three u v ρ hu hv huv h hρ hgap q hq w.cell
        ((curveIncident_iff u q w.cell).mpr ⟨w.side, hw⟩)).1 m hum hmv hmj) z
  · have hgz : (tiling (lapIter (carryingLap u ρ q) Parity.blank)).CurveConnected axisEdge z :=
      (support_curve_onGamma_iff_carryingLap_of_gap_three u v ρ hu hv huv h hρ hgap q hq z hz
        (carryingLap u ρ q) hju hjv).mpr rfl
    exact (Configuration.curve_equivalence _).trans ((Configuration.curve_equivalence _).symm hgj) hgz
  · have hgu : OnGamma (lapIter u Parity.blank) q := (Configuration.curve_equivalence _).symm hax
    exact hne ((support_curve_onGamma_iff_carryingLap_of_gap_three u v ρ hu hv huv h hρ hgap q hq q hqK u
      (Nat.le_refl u) huv).mp hgu)

#print axioms carryingLap_cases
#print axioms support_curve_onGamma_iff_carryingLap_of_gap_three
#print axioms support_curve_incident_cell_passes_of_gap_three
#print axioms support_curve_incident_cell_tiles_of_gap_three
#print axioms support_curve_component_of_gap_three

end TurmiteLean.Highways.PlateauSupportCurveRows
