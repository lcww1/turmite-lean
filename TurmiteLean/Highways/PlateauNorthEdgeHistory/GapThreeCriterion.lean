import TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory
import TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion
import TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap

/-!
# At v = u + ρ + 3, the lap u + ρ visits a cell of the base curve of the south side of the prescribed top-right cell exactly when the history label of its north edge is odd (new module)

New in the M2 milestone of 2026-12-10 on the north-edge history criterion at the shortest strict gap. It formalises
(F2) of lines 125 to 128 of `docs/m2_strict_gap_visit_forcing_audit.md`, a paper audit (the derivation is its section
2, a paper deduction there; (F2) is stated at its line 127). It changes no existing module,
definition or theorem statement. It imports the module of (F1),
`TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory`, whose public theorem it applies, together with
`TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion` and
`TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap`; every other declaration it uses is reached through
these three imports. Importing this module gives both public theorems of the milestone.

**Setting.** As in the module of (F1): t(i) is `returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`, the
time of the return `i` of the actual walk `W Parity.blank`; F is `walkFootprint Parity.blank (t u) (t v)`, the HALF-OPEN
walk footprint, the head cells of the actual walk at the times t u, …, t v − 1; σ_m is `lapIter m Parity.blank`, the
stage field at `m`; T_u is `tiling (lapIter u Parity.blank)`, the tiling of the stage field at `u`; Γ_m is the origin
curve of the stage field at `m` (`OnGamma (lapIter m Parity.blank)`); h_m(p) is
`historyParity Parity.blank blank_blockAligned m p`, by its definition the `Fin 2` value of
`(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport m)).counters p % 2`, the parity of the
actual crossing counter of the half-edge `p` at the return time t(m); δ is `labelDifference u v`, which is h_u + h_v.
For the offset ρ write r = u + ρ. The cell `c` is prescribed by the top-right conjunction of
`TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean` lines 182 to 190, written out in the statement; qS is
`⟨c, Side.south⟩` and qN is `⟨(c.1, c.2 + 1), Side.south⟩`, the south side of the north neighbour of `c`, which
represents the north edge of `c` from the neighbouring cell. In this text only, Visit(c) is the proposition

  `∃ z : Cell, ∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨z, s⟩ ∧
    0 < visitCount (lapIter (u + ρ) Parity.blank) z`,

which the statement writes out (it has no definition of its own); `z` and `s` are existential. The visit is to the
CELL `z`, a positive visit count in the stage field at r; the side `s` only witnesses that ⟨z, s⟩ is connected to qS by
a curve of T_u, the tiling of the stage field at `u`, and the lap at r is not required to traverse `s`.

**What is proved.** `topRight_cell_visit_iff_north_history_odd_of_gap_three`: if `u % 2 = 1`, `v % 2 = 1`, `u < v`,
`BlankReturnDataEq u v`, `FirstSinglePass u v ρ` and `v = u + ρ + 3`, then for every cell `c` that is top-right in F,
Visit(c) ↔ h_u(qN) = 1. The cell `c` is PRESCRIBED: it is bound with its top-right hypothesis before the statement. The
right-hand side is the label of the literal qN read at the return `u`: the parity of the actual counter of qN at the
time t(u).

**Hypotheses.** Exactly those listed, in that order, then the cell `c` and its top-right conjunction. There is no lower
bound and no parity hypothesis on ρ, no hypothesis on the two-step slide in either direction (neither
`BlankReturnDataEq (u + 2) (v + 2)` nor its negation), no terminal hypothesis, and none that selects a contact, a sweep
lap, a label or the origin curve that carries qS.

**How (the commission's route, in its order).**
(a) `south_off_gamma_upto`: δ(qS) = 1 by `topRight_cell_south_support_side` (labels read at the returns u and v), and
δ vanishes on the origin curves of the laps u + k with k ≤ ρ (`labelDifference_zero_on_gamma`); so qS lies on none of
Γ_u, …, Γ_r.
(b) `history_label_of_onGamma`: on the origin curve of the stage field at a lap `j` the label read at the return `j` is
`natParity j` (`stageCertificate_eq_history`, then `Certificate.gamma_label` with the origin label `originIter j 0`,
then `originIter_eq` and `parity_zero_add`).
(c) `south_history_one_of_visit`: Visit(c) gives the sharing statement by the reverse direction of
`topRight_cell_shares_iff_visit`, and sharing puts qS on Γ_{r+1} by `topRight_cell_shares_iff_onGamma_succ`; with (a),
the first lap from `u` on whose origin curve qS lies is r + 1. `historyParity_blank_const_off_gamma` over the
half-open interval of the laps u, …, r (n = ρ + 1, by (a)) makes the label of qS at the return r + 1 its label at the
return `u`; by (b) at the lap r + 1 it is `natParity (r + 1)`, which is 1 because odd `v` and v = r + 3 make r even.
So h_u(qS) = 1.
(d) `south_history_zero_of_not_visit`: ¬Visit(c) gives the negated sharing statement by the forward direction of
`topRight_cell_shares_iff_visit`; `topRight_cell_not_shares_iff_onGamma_succ_succ` puts qS on Γ_{r+2}, and the exclusive
alternative `topRight_cell_onGamma_succ_xor_succ_succ` keeps it off Γ_{r+1}; with (a), the first lap from `u` on whose
origin curve qS lies is r + 2. `historyParity_blank_const_off_gamma` over the laps u, …, r + 1 (n = ρ + 2, by (a) and
that exclusion) makes the label of qS at the return r + 2 its label at the return `u`; by (b) at the lap r + 2 it is
`natParity (r + 2)`, which is 0. So h_u(qS) = 0.
(e) The theorem: (F1), `topRight_cell_even_and_south_history_eq_north_history` of the sibling module, applied at the
same `u`, `v` and `c`, gives h_u(qS) = h_u(qN) (its second conjunct, both labels read at the return `u`) and transfers
(c) and (d) to qN. Forward: Visit(c) gives h_u(qN) = h_u(qS) = 1. Reverse: if h_u(qN) = 1 and Visit(c) failed, (d)
would give h_u(qN) = h_u(qS) = 0, and 1 ≠ 0 in `Parity` (`parity_one_ne_zero`).
Every connection of the statement holds in T_u. The labels are read at the return `u` (h_u(qS) and h_u(qN)), at the
returns r + 1 and r + 2 (the origin labels of (c) and (d)) and, through δ in (a), at `v`. The offsets 1, 2 and 3 are
added to the variable index u + ρ only; no lap, field, visit count, label, walk, footprint, tiling, curve or return
time is evaluated at a concrete index.

**Inherited, not reproved.** `topRight_cell_even_and_south_history_eq_north_history`
(`PlateauNorthEdgeHistory.ColumnHistory`, this milestone); `topRight_cell_shares_iff_visit`
(`PlateauAllGapSharing.VisitCriterion`); `topRight_cell_shares_iff_onGamma_succ`,
`topRight_cell_not_shares_iff_onGamma_succ_succ` and `topRight_cell_onGamma_succ_xor_succ_succ`
(`PlateauFirstContactVisitCount.ShortestGap`); `topRight_cell_south_support_side` (`PlateauSouthSupportSide.SouthSide`);
`historyParity_blank_const_off_gamma`, `labelDifference_zero_on_gamma` and `parity_one_ne_zero`
(`PlateauFirstContact.Bounds`); `SinglePass` and `FirstSinglePass` (`PlateauFirstContact.Contact`); `labelDifference`
(`PlateauSeparation.Shadow`); `stageCertificate`, `W`, `blank`, `blank_blockAligned`, `BlockAligned.finiteRotorSupport`
and `returnTime` (`Parity.Returns`); `stageCertificate_eq_history` (`Parity.History`); `Certificate.gamma_label`
(`Parity.Propagation`); `originIter`, `originIter_eq`, `natParity` and `lapIter` (`Parity.Transport`); `parity_zero_add`
(`Parity.Decision`); `historyParity` (`Parity.DecisionDomains`); `OnGamma` and `visitCount` (`Parity.Lap`); `tiling`
(`Parity.Symbols`); `Configuration.CurveConnected` (`TilingConnectivity`); `walkFootprint` (`Parity.NonRepetition`);
`BlankReturnDataEq` (`Parity.ReturnDataBridge`); `Cell` (`Lattice`); and, from Lean's core library,
`Classical.byContradiction`, `absurd`, `Nat.add_assoc`, `Nat.le_of_lt_succ`, `Nat.lt_or_ge`, `Fin.ext`, `Eq.symm`,
`Eq.trans`, `Iff.mp` and `Iff.mpr`, with the tactic `omega` for the arithmetic on the indices.

**Proved again, privately.** No private helper of a frozen module is proved again here: the three gap-three theorems of
`TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` are applied through their public statements. Two
helpers restate steps of private proofs of that module: `south_off_gamma_upto` follows its lines 309 to 313 (in the
private `onGamma_succ_xor_succ_succ`), stated for the prescribed qS with δ(qS) = 1 taken from
`topRight_cell_south_support_side`; `history_label_of_onGamma` follows its lines 411 to 413 and 415 (in the private
`onGamma_succ_of_shares`), stated for an arbitrary lap `j`. The interval step of (d), which keeps qS off the origin
curves of all the laps u, …, r + 1, follows its lines 400 to 408 (in the same private proof).
`south_history_one_of_visit` and `south_history_zero_of_not_visit` are new.

**The theorem is CONDITIONAL** on its hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists; it asserts neither Visit(c) nor its negation at any pair, and no value of the
label of qN at any pair. Every helper is private.

**Still open, and outside this module.** The theorem is a criterion at hypothetical pairs with v = u + ρ + 3. Whether
the label of qN is odd at every such pair, whether Visit(c) holds at every strict-gap pair, and whether any pair with
these hypotheses exists are separate questions that this module does not address. The general column count, base
anchors, terminal pairs and reachability are not formalised here.
-/

namespace TurmiteLean.Highways.PlateauNorthEdgeHistory
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Step (b): on the origin curve of the stage field at `j` the label read at the return `j` is `natParity j`. -/
private theorem history_label_of_onGamma (j : Nat) (p : LatticeHalfEdge)
    (hg : OnGamma (lapIter j Parity.blank) p) :
    historyParity Parity.blank blank_blockAligned j p = natParity j := by
  have hl : historyParity Parity.blank blank_blockAligned j p = originIter j 0 :=
    (stageCertificate_eq_history Parity.blank blank_blockAligned j p).symm.trans
      ((stageCertificate Parity.blank blank_blockAligned j).gamma_label hg)
  rw [hl, originIter_eq, parity_zero_add]

/-- Step (a): qS lies on none of the origin curves of the laps u, …, u + ρ (δ(qS) = 1, δ = 0 on those curves). -/
private theorem south_off_gamma_upto (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    ∀ m, m ≤ ρ → ¬ OnGamma (lapIter (u + m) Parity.blank) ⟨c, Side.south⟩ := by
  have hq : labelDifference u v ⟨c, Side.south⟩ = 1 :=
    PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  intro m hm hg
  have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m hm ⟨c, Side.south⟩ hg
  rw [hq] at hz
  exact parity_one_ne_zero hz

/-- Step (c): Visit(c) makes u + ρ + 1 the first lap carrying qS, so the label of qS read at the return `u` is 1. -/
private theorem south_history_one_of_visit (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (hvis : ∃ z : Cell, ∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨z, s⟩ ∧
      0 < visitCount (lapIter (u + ρ) Parity.blank) z) :
    historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1 := by
  -- Visit(c) gives the sharing statement (the reverse direction of the all-gap visit criterion)
  have hshares := (PlateauAllGapSharing.topRight_cell_shares_iff_visit u v ρ hu hv huv h hρ c hc).mpr hvis
  -- at v = u + ρ + 3 sharing puts qS on the origin curve of the lap u + ρ + 1
  have hg : OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩ :=
    (PlateauFirstContactVisitCount.topRight_cell_shares_iff_onGamma_succ u v ρ hu hv huv h hρ hgap c hc).mp hshares
  -- the laps u, …, u + ρ do not carry qS: its label at the return u + ρ + 1 is its label at the return u
  have hoff : ∀ m, m < ρ + 1 → ¬ OnGamma (lapIter (u + m) Parity.blank) ⟨c, Side.south⟩ :=
    fun m hm => south_off_gamma_upto u v ρ hu hv huv h hρ c hc m (Nat.le_of_lt_succ hm)
  have hconst := historyParity_blank_const_off_gamma u (ρ + 1) ⟨c, Side.south⟩ hoff
  rw [← Nat.add_assoc] at hconst
  -- the origin label at the return u + ρ + 1, an odd index
  rw [← hconst, history_label_of_onGamma (u + ρ + 1) ⟨c, Side.south⟩ hg]
  exact Fin.ext (show (u + ρ + 1) % 2 = 1 by omega)

/-- Step (d): ¬Visit(c) makes u + ρ + 2 the first lap carrying qS, so the label of qS read at the return `u` is 0. -/
private theorem south_history_zero_of_not_visit (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (hnv : ¬ ∃ z : Cell, ∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨z, s⟩ ∧
      0 < visitCount (lapIter (u + ρ) Parity.blank) z) :
    historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0 := by
  -- ¬Visit(c) gives the negated sharing statement (the forward direction of the all-gap visit criterion)
  have hns : ¬ ∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩ :=
    fun hs => hnv ((PlateauAllGapSharing.topRight_cell_shares_iff_visit u v ρ hu hv huv h hρ c hc).mp hs)
  -- at v = u + ρ + 3 the negated sharing statement puts qS on the origin curve of the lap u + ρ + 2
  have hg₂ : OnGamma (lapIter (u + ρ + 2) Parity.blank) ⟨c, Side.south⟩ :=
    (PlateauFirstContactVisitCount.topRight_cell_not_shares_iff_onGamma_succ_succ u v ρ hu hv huv h hρ hgap c
      hc).mp hns
  -- the exclusive alternative keeps qS off the origin curve of the lap u + ρ + 1
  have hg₁ : ¬ OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩ := by
    rcases PlateauFirstContactVisitCount.topRight_cell_onGamma_succ_xor_succ_succ u v ρ hu hv huv h hρ hgap c hc
      with ⟨-, hn₂⟩ | ⟨hn₁, -⟩
    · exact absurd hg₂ hn₂
    · exact hn₁
  -- the laps u, …, u + ρ + 1 do not carry qS: its label at the return u + ρ + 2 is its label at the return u
  have hoff : ∀ m, m < ρ + 2 → ¬ OnGamma (lapIter (u + m) Parity.blank) ⟨c, Side.south⟩ := by
    intro m hm
    rcases Nat.lt_or_ge m (ρ + 1) with hlt | hge
    · exact south_off_gamma_upto u v ρ hu hv huv h hρ c hc m (Nat.le_of_lt_succ hlt)
    · have e : u + m = u + ρ + 1 := by omega
      rw [e]
      exact hg₁
  have hconst := historyParity_blank_const_off_gamma u (ρ + 2) ⟨c, Side.south⟩ hoff
  rw [← Nat.add_assoc] at hconst
  -- the origin label at the return u + ρ + 2, an even index
  rw [← hconst, history_label_of_onGamma (u + ρ + 2) ⟨c, Side.south⟩ hg₂]
  exact Fin.ext (show (u + ρ + 2) % 2 = 0 by omega)

/-- **At v = u + ρ + 3 the lap at u + ρ visits a cell of the base curve of the south side of the prescribed top-right
cell exactly when the history label of the north edge of that cell is odd.** For odd return indices `u < v` of the
blank start with equal return data, least single-pass offset ρ and `v = u + ρ + 3`, let `c` be a top-right cell of the
half-open walk footprint of the times t u, …, t v − 1, where t i is
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`. Then some cell `z` with a side `s` whose half-edge is
curve-connected to the south side of `c` in the tiling of the stage field at `u` has a positive visit count in the
stage field at u + ρ if and only if the actual history label at the return `u` of the south side of the cell above `c`
(the parity of the actual crossing counter of that half-edge, which represents the north edge of `c` from the
neighbouring cell, at the time t u) is 1. No hypothesis selects a contact, a lap, a label, a slide outcome or
terminality. -/
theorem topRight_cell_visit_iff_north_history_odd_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    ((∃ z : Cell, ∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨z, s⟩ ∧
        0 < visitCount (lapIter (u + ρ) Parity.blank) z) ↔
      historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩ = 1) := by
  -- (F1) at the same u, v and c: the labels of qS and qN read at the return u agree
  have hcol := (topRight_cell_even_and_south_history_eq_north_history u v hu hv huv h c hc).2
  constructor
  · -- forward: Visit(c) gives the label 1 at qS, hence at qN
    intro hvis
    rw [← hcol]
    exact south_history_one_of_visit u v ρ hu hv huv h hρ hgap c hc hvis
  · -- reverse: without Visit(c) the label at qS, hence at qN, would be 0
    intro hN
    apply Classical.byContradiction
    intro hnv
    have h0 := south_history_zero_of_not_visit u v ρ hu hv huv h hρ hgap c hc hnv
    rw [hcol, hN] at h0
    exact parity_one_ne_zero h0

#print axioms topRight_cell_visit_iff_north_history_odd_of_gap_three

end TurmiteLean.Highways.PlateauNorthEdgeHistory
