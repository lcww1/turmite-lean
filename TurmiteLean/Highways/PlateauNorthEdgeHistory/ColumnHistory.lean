import TurmiteLean.Highways.PlateauTopRightCell.FirstContact
import TurmiteLean.Parity.VisitFluxHistory

/-!
# The prescribed top-right cell: an even symbol, and one history label at its south edge and at its north edge (new module)

New in the M2 milestone of 2026-12-10 on the north-edge history criterion at the shortest strict gap. It formalises
(F1) of lines 125 to 128 of `docs/m2_strict_gap_visit_forcing_audit.md`, a paper audit (the derivation is its section
3, a paper deduction there; (F1) is stated at its line 126). It changes no existing module,
definition or theorem statement. It imports `TurmiteLean.Highways.PlateauTopRightCell.FirstContact` and
`TurmiteLean.Parity.VisitFluxHistory`; every other declaration it uses is reached through these two imports.

**Setting.** For return indices `u` and `v` of the blank start write t(i) for
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`, the time of the return `i` of the actual walk
`W Parity.blank`; F for `walkFootprint Parity.blank (t u) (t v)`, the HALF-OPEN walk footprint, the head cells of the
actual walk at the times t u, …, t v − 1; σ_m for `lapIter m Parity.blank`, the stage field at `m`, which is the field of
the actual symbols at the time t(m) (`W_returnTime_symbols`); and h_m(p) for
`historyParity Parity.blank blank_blockAligned m p`, the actual history label, by its definition the `Fin 2` value of
`(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport m)).counters p % 2`: the parity of the
actual crossing counter of the half-edge `p` at the return time t(m). A cell `c` is top-right in F when `c ∈ F`,
`d.2 ≤ c.2` for every `d ∈ F` (the row maximum) and `d.1 ≤ c.1` for every `d ∈ F` with `d.2 = c.2` (the column maximum
on that row): the conjunction of `TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean` lines 182 to 190,
written out in the statement. The two half-edges are literal: qS is `⟨c, Side.south⟩`, the south side of `c`, and qN is
`⟨(c.1, c.2 + 1), Side.south⟩`, the south side of the north neighbour of `c`, which represents the north edge of `c`
from the neighbouring cell. No tiling and no curve occur in the statement.

**What is proved.** `topRight_cell_even_and_south_history_eq_north_history`: if `u % 2 = 1`, `v % 2 = 1`, `u < v` and
`BlankReturnDataEq u v`, then for every cell `c` that is top-right in F, `parity (lapIter u Parity.blank c) = 0` and
h_u(qS) = h_u(qN). The cell `c` is PRESCRIBED: it is bound with its top-right hypothesis before the conclusion. The
symbol is that of the stage field at `u`, and both labels are read at the return `u`, that is from the actual counters
at the time t(u).

**Hypotheses.** Exactly `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`, then the cell `c` and its
top-right conjunction. There is no offset ρ, no `FirstSinglePass` hypothesis, no gap equality and no gap inequality
other than `u < v`, no hypothesis on the two-step slide in either direction (neither `BlankReturnDataEq (u + 2) (v + 2)`
nor its negation), and no hypothesis on the visited set near `c` (no unvisited-neighbour premise): the single departure
of `c` is derived, and the offset that its derivation needs is obtained inside the proof from `firstSinglePass_exists`.

**How (the commission's route, in its order).**
(i) `topRight_cell_one_departure`: `firstSinglePass_exists` gives an offset τ with `FirstSinglePass u v τ` (obtained in
the proof, not assumed); `topRight_cell_ne_first_contact` at τ gives a top-right cell of F departed from exactly once at
the times t u, …, t v − 1; `topRight_cell_unique` (the row maxima in both directions, then the column maxima on the
common row) identifies that cell with the prescribed `c`. So `departureCount Parity.blank (t u) (t v - t u) c = 1`.
(ii) `topRight_cell_symbol_succ`: `W_symbols_interval` over the times t u, …, t v − 1 (t u < t v by
`returnTime_lt_of_lt`) and `W_returnTime_symbols` at the returns `u` and `v` turn the one departure into
`lapIter v Parity.blank c = lapIter u Parity.blank c + increment 1`: the symbol at `v` is the symbol at `u` plus one
increment.
(iii) and (iv) `topRight_cell_symbol_even`: the rotor conjunct of `BlankReturnDataEq u v` (`blankReturnDataEq_iff`),
read at `c`, gives σ_v c and σ_u c one rotor; with (ii), `parity_zero_of_rotor_add_one` makes σ_u c even.
(v) `column_identity_length_one`: `return_column_symbol_flux_emod_four` at the return index `u`, the length L = 1, the
column `c.1` and the row `c.2`, with `alternatingSum` unfolded at length one (`alternatingSum_succ`,
`alternatingSum_zero`) and the sign (−1)^1 = −1: the value of the actual symbol of `c` at t(u) is congruent modulo 4 to
the sum of the actual counters at t(u) of ⟨c, Side.south⟩ (the lower counter) and of ⟨(c.1, c.2 + 1), Side.south⟩ (the
upper counter). At length one the upper counter stays in the identity, so no boundary hypothesis is used.
(vi) `south_history_eq_north_history_of_even`: `W_returnTime_symbols` at `u` makes that symbol σ_u c, which is even by
(iii) and (iv); so the sum of the two counters is even, the two counters at t(u) have the same remainder modulo 2, and
the two labels at `u` are equal (`Fin.ext`).
The public theorem chains (i) to (vi). `blank_counters_north_eq_south` (`TurmiteLean/Parity/VisitFlux.lean` line 137),
which the audit lists among the sources of (F1), is not needed: qN is written as the south side of the north
neighbour. Offsets are added to the variable indices only; the length 1 is the length of a column segment, not an index
or a time; no lap, field, symbol, counter, label, walk, footprint or return time is evaluated at a concrete index.

**Inherited, not reproved.** `topRight_cell_ne_first_contact` (`PlateauTopRightCell.FirstContact`);
`firstSinglePass_exists` and `FirstSinglePass` (`PlateauFirstContact.Contact`); `departureCount` and
`W_symbols_interval` (`Parity.IntervalVisits`); `walkFootprint` and `parity_zero_of_rotor_add_one`
(`Parity.NonRepetition`); `W`, `blank`, `blank_blockAligned`, `BlockAligned.finiteRotorSupport`, `returnTime` and
`W_returnTime_symbols` (`Parity.Returns`); `returnTime_lt_of_lt` (`Parity.BoundedReturns`); `BlankReturnDataEq` and
`blankReturnDataEq_iff` (`Parity.ReturnDataBridge`); `historyParity` (`Parity.DecisionDomains`);
`return_column_symbol_flux_emod_four` (`Parity.VisitFluxHistory`); `alternatingSum`, `alternatingSum_succ` and
`alternatingSum_zero` (`Parity.VisitFlux`); `parity`, `rotorOf` and `increment` (`Parity.Symbols`); `lapIter`
(`Parity.Transport`); `Cell` (`Lattice`); and, from Lean's core library, `Int.pow_succ`, `Int.pow_zero`, `Int.one_mul`,
`Int.zero_add`, `Int.add_zero`, `Int.neg_one_mul`, `Int.sub_neg`, `Nat.add_sub_of_le`, `Nat.le_of_lt`, `Prod.ext`,
`Fin.ext`, `congrArg` and `Eq.symm`, with the tactic `omega` for the arithmetic on cell coordinates and counters.

**Proved again, privately.** From `TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide` (frozen; its helpers are
private and cannot be reached from another module): `topRight_cell_unique` (its line 89) and
`topRight_cell_one_departure` (its line 101), each with its statement and proof unchanged; the steps of
`topRight_cell_symbol_succ` are its lines 127 to 143 (the first part of the private `one_departure_mem_returnMask`),
which stop at the symbol identity. `topRight_cell_symbol_even`, `column_identity_length_one` and
`south_history_eq_north_history_of_even` are new.

**The theorem is CONDITIONAL** on its hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists, and it states no value of either label at any pair. Every helper is private.

**Still open, and outside this module.** The statement concerns no lap after `u`, no origin curve, no visit, no base
curve and no tiling (the criterion at v = u + ρ + 3 is the sibling module
`TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion`); which value the label of qN takes at a pair is not
addressed; the general column count (a longer column segment up to an unvisited cell), base anchors, terminal pairs and
reachability are not formalised here.
-/

namespace TurmiteLean.Highways.PlateauNorthEdgeHistory
open TurmiteLean.Parity PlateauFirstContact

/-- Step (i), proved again (model `SouthSide.lean` line 89, unchanged): two top-right cells of one list are equal. -/
private theorem topRight_cell_unique (L : List Cell) (c c' : Cell)
    (hc : c ∈ L ∧ (∀ d ∈ L, d.2 ≤ c.2) ∧ (∀ d ∈ L, d.2 = c.2 → d.1 ≤ c.1))
    (hc' : c' ∈ L ∧ (∀ d ∈ L, d.2 ≤ c'.2) ∧ (∀ d ∈ L, d.2 = c'.2 → d.1 ≤ c'.1)) : c' = c := by
  have r₁ : c'.2 ≤ c.2 := hc.2.1 c' hc'.1
  have r₂ : c.2 ≤ c'.2 := hc'.2.1 c hc.1
  have hrow : c'.2 = c.2 := by omega
  have k₁ : c'.1 ≤ c.1 := hc.2.2 c' hc'.1 hrow
  have k₂ : c.1 ≤ c'.1 := hc'.2.2 c hc.1 hrow.symm
  have hcol : c'.1 = c.1 := by omega
  exact Prod.ext hcol hrow

/-- Step (i), proved again (model `SouthSide.lean` line 101, unchanged): the prescribed cell is departed from once. -/
private theorem topRight_cell_one_departure (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    departureCount Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) c = 1 := by
  obtain ⟨τ, hτ, -⟩ := firstSinglePass_exists u v hu hv huv h
  obtain ⟨c', hc', hone, -⟩ := PlateauTopRightCell.topRight_cell_ne_first_contact u v τ hu hv huv h hτ
  rw [← topRight_cell_unique _ c c' hc hc']
  exact hone

/-- Step (ii): one departure in [t u, t v) makes the symbol at `v` the symbol at `u` plus one increment. -/
private theorem topRight_cell_symbol_succ (u v : Nat) (huv : u < v) (c : Cell)
    (hdep : departureCount Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) c = 1) :
    lapIter v Parity.blank c = lapIter u Parity.blank c + increment 1 := by
  have hlt : returnTime Parity.blank blank_blockAligned.finiteRotorSupport u <
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport v :=
    returnTime_lt_of_lt Parity.blank blank_blockAligned.finiteRotorSupport huv
  have hs := W_symbols_interval Parity.blank
    (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
    (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) c
  change (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u +
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport u))).symbols c =
    (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).symbols c +
      increment (departureCount Parity.blank
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
          returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) c) at hs
  rw [hdep, Nat.add_sub_of_le (Nat.le_of_lt hlt), W_returnTime_symbols Parity.blank blank_blockAligned v,
    W_returnTime_symbols Parity.blank blank_blockAligned u] at hs
  exact hs

/-- Steps (iii) and (iv): the rotor conjunct at `c` and `parity_zero_of_rotor_add_one` make the symbol at `u` even. -/
private theorem topRight_cell_symbol_even (u v : Nat) (h : BlankReturnDataEq u v) (c : Cell)
    (hsucc : lapIter v Parity.blank c = lapIter u Parity.blank c + increment 1) :
    parity (lapIter u Parity.blank c) = 0 := by
  obtain ⟨-, hrot, -⟩ := (blankReturnDataEq_iff u v).mp h
  have hr : rotorOf (lapIter v Parity.blank c) = rotorOf (lapIter u Parity.blank c) := hrot c
  rw [hsucc] at hr
  exact parity_zero_of_rotor_add_one (lapIter u Parity.blank c) hr

/-- Step (v): the column identity at the return `u`, length 1, column `c.1`, row `c.2`, with both counters kept. -/
private theorem column_identity_length_one (u : Nat) (c : Cell) :
    (((W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).symbols c).val : Int) % 4 =
      (((W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters
          ⟨c, Side.south⟩ : Int) +
        ((W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters
          ⟨(c.1, c.2 + 1), Side.south⟩ : Int)) % 4 := by
  have hk := return_column_symbol_flux_emod_four u 1 c.1 c.2
  have hsum : alternatingSum 1 (fun a => (((W Parity.blank
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).symbols (c.1, c.2 + (a : Int))).val : Int)) =
      (((W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).symbols
        (c.1, c.2 + ((0 : Nat) : Int))).val : Int) := by
    have e := alternatingSum_succ 0 (fun a => (((W Parity.blank
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).symbols (c.1, c.2 + (a : Int))).val : Int))
    rw [alternatingSum_zero, Int.pow_zero, Int.one_mul, Int.zero_add] at e
    exact e
  have h0 : c.2 + ((0 : Nat) : Int) = c.2 := Int.add_zero c.2
  have hsign : (-1 : Int) ^ 1 = -1 := by
    rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [hsum, h0, hsign, Int.neg_one_mul, Int.sub_neg] at hk
  exact hk

/-- Step (vi): with an even symbol at `c`, the column identity modulo two equates the labels of qS and qN at `u`. -/
private theorem south_history_eq_north_history_of_even (u : Nat) (c : Cell)
    (heven : parity (lapIter u Parity.blank c) = 0) :
    historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ =
      historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩ := by
  have hk := column_identity_length_one u c
  rw [W_returnTime_symbols Parity.blank blank_blockAligned u] at hk
  have hev : (lapIter u Parity.blank c).val % 2 = 0 := congrArg Fin.val heven
  apply Fin.ext
  show (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters
      ⟨c, Side.south⟩ % 2 =
    (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters
      ⟨(c.1, c.2 + 1), Side.south⟩ % 2
  omega

/-- **The prescribed top-right cell has an even symbol at the return `u`, and the history labels of its south side
and of the south side of its north neighbour agree at the return `u`.** For odd return indices `u < v` of the blank
start with equal return data, let `c` be a top-right cell of the half-open walk footprint of the times t u, …, t v − 1,
where t i is `returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`. Then the symbol of `c` in the stage field
at `u` is even, and the actual history label at the return `u` (the parity of the actual crossing counter at the time
t u) is the same for the south side of `c` and for the south side of the cell above `c`; the latter represents the
north edge of `c` from the neighbouring cell, so the south edge and the north edge of `c` carry one label at `u`. No
offset, first-contact, gap or unvisited-neighbour hypothesis is assumed. -/
theorem topRight_cell_even_and_south_history_eq_north_history (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    parity (lapIter u Parity.blank c) = 0 ∧
      historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ =
        historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩ := by
  -- (i) the single departure of the prescribed cell at the times t u, …, t v − 1
  have hdep := topRight_cell_one_departure u v hu hv huv h c hc
  -- (ii) the symbol at v is the symbol at u plus one increment
  have hsucc := topRight_cell_symbol_succ u v huv c hdep
  -- (iii) and (iv) the rotor conjunct and the evenness of the symbol at u
  have heven := topRight_cell_symbol_even u v h c hsucc
  -- (v) and (vi) the column identity at length one, reduced modulo two, with both labels read at u
  exact ⟨heven, south_history_eq_north_history_of_even u c heven⟩

#print axioms topRight_cell_even_and_south_history_eq_north_history

end TurmiteLean.Highways.PlateauNorthEdgeHistory
