import TurmiteLean.Highways.PlateauFirstContact.Bounds

/-!
# At the shortest strict gap no cell of the lattice carries label difference 1 on both of its entry sides (new module)

New in the M2 milestone of 2026-12-12 on the last visit to the top-right cell and the exclusion of two support arcs.
It formalises the argument stated in section 2 of the commission of this milestone, which the commission asks to check
("Check this argument."); until this module it was not kernel-checked. This module changes no existing module,
definition or theorem statement. It imports `TurmiteLean.Highways.PlateauFirstContact.Bounds` only; every other
declaration it uses is reached through that import.

**Setting.** For return indices `u` and `v` of the blank start write t(i) for
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`, the time of the return `i` of the actual walk
`W Parity.blank`; σ_m for `lapIter m Parity.blank`, the stage field at `m`, which is the field of the actual symbols at
the time t(m) (`W_returnTime_symbols`); and h_m(p) for `historyParity Parity.blank blank_blockAligned m p`, the actual
history label, by its definition the `Fin 2` value of
`(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport m)).counters p % 2`: the parity of the
actual crossing counter of the half-edge `p` at the return time t(m). δ is `labelDifference u v`, by its definition
δ q = h_u(q) + h_v(q) in `Fin 2`; r is u + ρ (written out, never defined). The two ENTRY sides of a cell `x` are
`(entryPair (oddColour x)).1` and `(entryPair (oddColour x)).2` (north and south at an even cell, east and west at an
odd cell); they depend on the colour of `x` only, lie on the two different arcs of `x` in every tiling, and
`visitCount σ x` is the sum of the origin-curve indicators `gammaIndicator σ` of these two half-edges, a natural number
0, 1 or 2.

**What is proved.** `not_both_entry_sides_support_of_gap_three` (D): if `u % 2 = 1`, `v % 2 = 1`, `u < v`,
`BlankReturnDataEq u v`, `FirstSinglePass u v ρ` and `v = u + ρ + 3`, then for EVERY cell `x` of the lattice δ is not 1
at both entry sides of `x`.

**Hypotheses.** Exactly those six, with the offset ρ and the cell `x` bound by the statement. The cell `x` carries NO
hypothesis: no top-right conjunction and no prescribed cell, no `returnMask u v x` (which would make the statement
trivial: `not_changeMask_of_both`), no slide outcome (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation), no
bound or parity of ρ beyond `FirstSinglePass u v ρ`, no value of a history label, and nothing on whether the two arcs
of `x` lie on one base curve. The hypothesis `u < v` follows from the gap equality and the proof does not use it; it is
named `_huv` for that reason (Lean's unused-variable linter), and the statement is the fixed one.

**How (the commission's argument, checked step by step).** Suppose δ = 1 at both entry sides q₁ and q₂ of `x`. Every
index below is `u`, `ρ`, `m` or an offset added to them.
(i) `gammaIndicator_profile_of_labelDifference_one`, first part, for q = q₁ and q = q₂: `labelDifference_zero_on_gamma`
at the offsets `m ≤ ρ` gives δ = 0 on the origin curve of each lap u + m, so δ q = 1 excludes q from the origin curves
of all the laps u, …, u + ρ = r: the indicator `gammaIndicator (lapIter (u + m) Parity.blank) q` is 0.
(ii) The remaining laps before v = r + 3 are r + 1 and r + 2. `onGamma_succ_xor_succ_succ` (proved again): the label of
q is constant from the return u to the return r + 1 (`historyParity_blank_const_off_gamma u (ρ + 1)`), and the actual
history update at the laps r + 1 and r + 2 (`history_label_succ`, proved again, from `stageCertificate_succ_τ` and
`stageCertificate_eq_history`) gives δ q = `gammaParity (lapIter (u + ρ + 1) Parity.blank) q +
gammaParity (lapIter (u + ρ + 2) Parity.blank) q` (a table over `Fin 2`); with δ q = 1, q lies on exactly one of the two
origin curves.
(iii) The profile, second part: the two indicators of q on the laps r + 1 and r + 2 sum to 1 in `Nat`.
(iv) and (v) `visitCounts_of_both_entry_sides`: `visitCount` is the sum of the indicators of q₁ and q₂ (its definition,
`Parity/Lap.lean` line 70, with the entry pair of `Parity/Symbols.lean` line 84); so the visit counts of `x` read in the
stage fields at u + m, `m ≤ ρ`, are 0, and the visit counts read at r + 1 and r + 2 sum to 2 in `Nat`. Each entry side
contributes exactly one visit across the interval; the sum covers the splits 2 + 0, 1 + 1 and 0 + 2, so both sides may
contribute on one lap.
(vi) `symbol_gap_three_of_counts`: `symbol_const_of_zero_visits` (`iter_symbol` with `lapIter_add`) over the laps
u, …, r gives σ_{r+1}(x) = σ_u(x); `symbol_succ` (`lapIter_succ'` and `lapSymbols` at the variable indices r + 1 and
r + 2) twice gives σ_{r+3}(x) = σ_u(x) + `increment` c₁ + `increment` c₂, with c₁ and c₂ the visit counts at r + 1 and
r + 2; the symbol table `symbol_add_assoc_table` (over `Fin 4`) and `increment_add_increment` (the counts are kept in
`Nat` until this step) make it σ_u(x) + `increment (c₁ + c₂)` = σ_u(x) + `increment 2`; the gap equality turns u + ρ + 3
into v.
(vii) The rotor conjunct of `blankReturnDataEq_iff` at `x`: `rotorOf (lapIter v Parity.blank x) =
rotorOf (lapIter u Parity.blank x)`; `rotorOf_add_two` makes the left side `Tile.switchRotor` of the right side, and
`switchRotor_ne` excludes that. Contradiction.
The mask lemma `not_changeMask_of_both`, by which the two changes cancel in the toggle mask, is not used: it leaves the
simultaneous-support case open, and the contradiction comes from the rotor field. No lap, field, symbol, visit count,
counter, label, walk or return time is evaluated at a concrete index: the arithmetic is on the variable indices, on the
visit counts and indicators 0, 1 and 2, on the increment 2 and on the modulus 4, and the tables range over `Fin 2` and
`Fin 4`.

**Inherited, not reproved.** `labelDifference_zero_on_gamma`, `historyParity_blank_const_off_gamma` and
`parity_one_ne_zero` (`PlateauFirstContact.Bounds`); `FirstSinglePass` (`PlateauFirstContact.Contact`);
`labelDifference` (`PlateauSeparation.Shadow`); `stageCertificate_succ_τ` (`Parity.ContactParity`);
`stageCertificate_eq_history` (`Parity.History`); `historyParity` and `lapIter_add` (`Parity.DecisionDomains`);
`blank`, `blank_blockAligned` (with `BlockAligned.finiteRotorSupport`), `stageCertificate` and `lapIter_succ'`
(`Parity.Returns`); `BlankReturnDataEq` and `blankReturnDataEq_iff` (`Parity.ReturnDataBridge`); `lapIter` and
`iter_symbol` (`Parity.Transport`); `OnGamma`, `gammaIndicator`, `gammaParity`, `visitCount`, `gammaIndicator_of`,
`gammaIndicator_of_not`, `gammaParity_of` and `gammaParity_of_not` (`Parity.Lap`); `Symbol`, `increment`, `rotorOf`,
`entryPair`, `rotorOf_add_two` and `switchRotor_ne` (`Parity.Symbols`); `oddColour` (`TruchetTiles`); `Cell` and
`LatticeHalfEdge` (`Lattice`); and, from Lean's core library, among others `Fin.ext`, `Fin.val_add`, `congrFun`,
`Nat.add_assoc`, `Nat.le_of_lt_succ`, `Or.inl`, `Or.inr` and `absurd`, with the tactic `omega` for the arithmetic on
indices and counts and `decide` for the two tables.

**Proved again, privately.** From `TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` (frozen; its helpers
are private and cannot be reached from another module; that module is not imported here): `history_label_succ` (its
line 259) and `onGamma_succ_xor_succ_succ` (its lines 303 to 339; the commission of this milestone cites 303–338), each
with its statement and proof unchanged. The public top-right specialisation `topRight_cell_onGamma_succ_xor_succ_succ`
of that module is not used: it concerns the south side of a prescribed top-right cell only. The other seven private
helpers of this module are new.

**The theorem is CONDITIONAL** on its hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists, nor that a cell with exactly one entry side of label difference 1 exists.

**Still open, and outside this module.** The statement excludes the simultaneous support of the two arcs of one cell and
nothing more: it states nothing about the top-right cell, about the parity of a last visiting lap (the sibling module
`TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit` concerns that lap) or about the label of a north edge. The
full visit-count classification, longer-gap forcing, the general column-count formalisation, base anchors and terminal
reachability are left for later.
-/

namespace TurmiteLean.Highways.PlateauLastVisitSupportArcs
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Proved again (model `ShortestGap.lean` line 259, unchanged): the one-lap update of the actual label. -/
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

/-- Proved again (`ShortestGap.lean` lines 303 to 339, unchanged): δ q = 1 puts q on exactly one of Γ_{r+1}, Γ_{r+2}. -/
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

/-- Steps (i) to (iii): if δ q = 1, no lap u, …, u + ρ carries q and its indicators at r + 1 and r + 2 sum to 1. -/
private theorem gammaIndicator_profile_of_labelDifference_one (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    (∀ m, m ≤ ρ → gammaIndicator (lapIter (u + m) Parity.blank) q = 0) ∧
      gammaIndicator (lapIter (u + ρ + 1) Parity.blank) q +
        gammaIndicator (lapIter (u + ρ + 2) Parity.blank) q = 1 := by
  constructor
  · -- (i) δ vanishes on the origin curves of the laps u, …, u + ρ, and δ q = 1
    intro m hm
    apply gammaIndicator_of_not
    intro hg
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m hm q hg
    rw [hq] at hz
    exact parity_one_ne_zero hz
  · -- (ii) and (iii) exactly one of the laps u + ρ + 1 and u + ρ + 2 carries q
    rcases onGamma_succ_xor_succ_succ u v ρ hu hv h hρ hgap q hq with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
    · have a₁ := gammaIndicator_of _ _ g₁
      have a₂ := gammaIndicator_of_not _ _ g₂
      omega
    · have a₁ := gammaIndicator_of_not _ _ g₁
      have a₂ := gammaIndicator_of _ _ g₂
      omega

/-- Steps (iv) and (v): δ = 1 at both entry sides of `x`: no visit at u, …, u + ρ, counts summing to 2 at r + 1, r + 2. -/
private theorem visitCounts_of_both_entry_sides (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell)
    (h₁ : labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 1)
    (h₂ : labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = 1) :
    (∀ m, m ≤ ρ → visitCount (lapIter (u + m) Parity.blank) x = 0) ∧
      visitCount (lapIter (u + ρ + 1) Parity.blank) x + visitCount (lapIter (u + ρ + 2) Parity.blank) x = 2 := by
  obtain ⟨z₁, s₁⟩ :=
    gammaIndicator_profile_of_labelDifference_one u v ρ hu hv h hρ hgap ⟨x, (entryPair (oddColour x)).1⟩ h₁
  obtain ⟨z₂, s₂⟩ :=
    gammaIndicator_profile_of_labelDifference_one u v ρ hu hv h hρ hgap ⟨x, (entryPair (oddColour x)).2⟩ h₂
  constructor
  · -- (iv) both indicators vanish on the laps u, …, u + ρ
    intro m hm
    have a₁ := z₁ m hm
    have a₂ := z₂ m hm
    unfold visitCount
    omega
  · -- (v) each entry side contributes exactly one visit on the laps u + ρ + 1 and u + ρ + 2
    unfold visitCount
    omega

/-- Step (vi): one lap adds the increment of the visit count to the symbol (`lapIter_succ'`, `lapSymbols`). -/
private theorem symbol_succ (m : Nat) (x : Cell) :
    lapIter (m + 1) Parity.blank x =
      lapIter m Parity.blank x + increment (visitCount (lapIter m Parity.blank) x) :=
  congrFun (lapIter_succ' m Parity.blank) x

/-- Step (vi): laps that do not visit the cell `x` keep its symbol (`iter_symbol` with `lapIter_add`). -/
private theorem symbol_const_of_zero_visits (i n : Nat) (x : Cell)
    (hz : ∀ m, m < n → visitCount (lapIter (i + m) Parity.blank) x = 0) :
    lapIter (i + n) Parity.blank x = lapIter i Parity.blank x := by
  rw [lapIter_add i n Parity.blank]
  apply iter_symbol n x
  intro m hm
  show visitCount (lapIter m (lapIter i Parity.blank)) x = 0
  rw [← lapIter_add i m Parity.blank]
  exact hz m hm

/-- Step (vi), a symbol table: addition of symbols is associative. -/
private theorem symbol_add_assoc_table (a b c : Symbol) : a + b + c = a + (b + c) := by
  revert a b c
  decide

/-- Step (vi), arithmetic on visit counts: the increments of two counts add up to the increment of their sum. -/
private theorem increment_add_increment (a b : Nat) : increment a + increment b = increment (a + b) := by
  apply Fin.ext
  rw [Fin.val_add]
  show (a % 4 + b % 4) % 4 = (a + b) % 4
  omega

/-- Step (vi): zero visits at u, …, u + ρ and counts summing to 2 at r + 1, r + 2 give σ_{r+3} x = σ_u x + increment 2. -/
private theorem symbol_gap_three_of_counts (u ρ : Nat) (x : Cell)
    (hz : ∀ m, m ≤ ρ → visitCount (lapIter (u + m) Parity.blank) x = 0)
    (hsum : visitCount (lapIter (u + ρ + 1) Parity.blank) x +
      visitCount (lapIter (u + ρ + 2) Parity.blank) x = 2) :
    lapIter (u + ρ + 3) Parity.blank x = lapIter u Parity.blank x + increment 2 := by
  -- the laps u, …, u + ρ keep the symbol of x
  have hconst := symbol_const_of_zero_visits u (ρ + 1) x (fun m hm => hz m (Nat.le_of_lt_succ hm))
  rw [← Nat.add_assoc] at hconst
  -- the laps u + ρ + 1 and u + ρ + 2 add the increments of their visit counts
  have s₁ := symbol_succ (u + ρ + 1) x
  have s₂ := symbol_succ (u + ρ + 1 + 1) x
  have e₂ : u + ρ + 2 = u + ρ + 1 + 1 := by omega
  have e₃ : u + ρ + 3 = u + ρ + 1 + 1 + 1 := by omega
  rw [e₂] at hsum
  -- the counts stay in Nat until they become one increment
  rw [e₃, s₂, s₁, hconst, symbol_add_assoc_table, increment_add_increment, hsum]

/-- **At the shortest strict gap no cell has label difference 1 on both of its entry sides.** For odd return indices
`u < v` of the blank start with equal return data, least single-pass offset ρ and `v = u + ρ + 3`, and for every cell
`x` of the lattice, the label difference of the returns `u` and `v` (the sum of the two actual history labels, each the
parity of an actual crossing counter at a return time) is not 1 at both entry sides of `x`. The cell `x` is arbitrary:
no top-right, mask, slide-outcome, label or base-curve hypothesis is made; `u < v` follows from the gap equality and is
not used by the proof. -/
theorem not_both_entry_sides_support_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (_huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell) :
    ¬ (labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 1 ∧
       labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = 1) := by
  rintro ⟨h₁, h₂⟩
  -- (i) to (v) the visit counts of x on the laps u, …, u + ρ + 2
  obtain ⟨hz, hsum⟩ := visitCounts_of_both_entry_sides u v ρ hu hv h hρ hgap x h₁ h₂
  -- (vi) the symbol of x at v is its symbol at u plus increment 2
  have hsym := symbol_gap_three_of_counts u ρ x hz hsum
  rw [← hgap] at hsym
  -- (vii) the rotor conjunct of the equal return data at x is contradicted
  obtain ⟨-, hrot, -⟩ := (blankReturnDataEq_iff u v).mp h
  have hr : rotorOf (lapIter v Parity.blank x) = rotorOf (lapIter u Parity.blank x) := hrot x
  rw [hsym, rotorOf_add_two] at hr
  exact switchRotor_ne (rotorOf (lapIter u Parity.blank x)) hr

#print axioms not_both_entry_sides_support_of_gap_three

end TurmiteLean.Highways.PlateauLastVisitSupportArcs
