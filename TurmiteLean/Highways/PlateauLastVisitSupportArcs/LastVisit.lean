import TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory

/-!
# The last lap before the return `u` that visits the prescribed top-right cell: it exchanges the cell, and at `u` the four sides of the cell and its north edge carry the parity of that lap's index plus one (new module)

New in the M2 milestone of 2026-12-12 on the last visit to the top-right cell and the exclusion of two support arcs.
It formalises the lemma `topRight_cell_north_history_eq_natParity_last_pass` proposed at lines 124 to 137 of
`docs/m2_p3_north_edge_history_forcing_audit.md`, a paper audit, together with the two consequences that its section 3
derives on paper in its item (5) (the lemma itself is derived there in item (4)): the last lap before `u` that visits
the cell exchanges it, and every side of the cell carries one label at `u`. Until this module none of the three was
kernel-checked: the audit proposes the lemma as one worth proving next and marks the two consequences as its own new
paper reasoning. This module changes no existing module, definition or theorem statement. It imports
`TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory` only; every other declaration it uses is reached through
that import.

**Setting.** For return indices `u` and `v` of the blank start write t(i) for
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`, the time of the return `i` of the actual walk
`W Parity.blank`; F for `walkFootprint Parity.blank (t u) (t v)`, the HALF-OPEN walk footprint, the head cells of the
actual walk at the times t u, …, t v − 1; σ_m for `lapIter m Parity.blank`, the stage field at `m`, which is the field
of the actual symbols at the time t(m) (`W_returnTime_symbols`); and h_m(p) for
`historyParity Parity.blank blank_blockAligned m p`, the actual history label, by its definition the `Fin 2` value of
`(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport m)).counters p % 2`: the parity of the
actual crossing counter of the half-edge `p` at the return time t(m). The cell `c` is PRESCRIBED with exactly the
top-right conjunction of the accepted (F1) (`ColumnHistory.lean` lines 208 to 216): `c ∈ F`, `d.2 ≤ c.2` for every
`d ∈ F`, and `d.1 ≤ c.1` for every `d ∈ F` with `d.2 = c.2`. qS is the literal `⟨c, Side.south⟩` and qN the literal
`⟨(c.1, c.2 + 1), Side.south⟩`, the south side of the cell above `c`, which represents the north edge of `c` from the
neighbouring cell. The visit count `visitCount σ x` is the number of arcs of `x` on the origin curve of `σ`, counted on
the two ENTRY sides `(entryPair (oddColour x)).1` and `(entryPair (oddColour x)).2` of `x` (north and south at an even
cell, east and west at an odd cell; one per arc). The commission's Last(k) has no definition here: it is written out at
every use as the conjunction
`k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧ (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0)`,
that is, the lap `k < u` visits the cell `c` and no lap strictly between `k` and `u` does. It concerns visits to the
CELL `c` (not the contact of a whole component, as `LastContact` does), and it names no side of `c`.

**What is proved.**
* `topRight_cell_last_pass_exchanged` (B): for every `k` with Last(k), `Exchanged (lapIter k Parity.blank) c`: the lap
  `k` switches the tile of `c`.
* `topRight_cell_side_history_eq_natParity_last_pass` (C): for every `k` with Last(k) and every side `s`,
  h_u(⟨c, s⟩) = `natParity (k + 1)`.
* `topRight_cell_north_history_eq_natParity_last_pass` (A, the audit's statement of lines 124 to 137 character for
  character): some `k` satisfies the three clauses of Last(k), and h_u(qN) = `natParity (k + 1)`.

**Hypotheses.** Each of the three has exactly the hypotheses of (F1): `u % 2 = 1`, `v % 2 = 1`, `u < v`,
`BlankReturnDataEq u v`, the cell `c` and its top-right conjunction; B and C then take a prescribed `k : Nat` with ONE
hypothesis, the conjunction Last(k). There is no offset ρ, no `FirstSinglePass`, no gap condition, no slide hypothesis
in either direction and no terminality. B and C assume neither that the lap `k` exchanges `c`, nor a value of a label,
nor that a named side of `c` lies on the origin curve of the lap `k`: they hold for every qualifying `k`. A supplies its
own witness `k`.

**How (the commission's route, B and C first).** Every index and time below is a variable or an offset added to one.
(a) `footprint_cell_visited_at_u`: from `c ∈ F` (`mem_walkFootprint`) the head is at `c` at a time t u + n with
t u + n < t v; `W_visited_iff` at the time t v puts `c` in the actual visited set at t v, `W_returnTime_visited` at the
return `v` makes that the stage visited set `visitedIter v Parity.blank emptyVisited`, and the visited conjunct of
`blankReturnDataEq_iff` gives `visitedIter u Parity.blank emptyVisited c = true`: `c` is visited at the return `u`.
(b) `exists_last_visiting_lap`: `visited_gammaCells` at the index `u` gives a lap `j < u` whose origin curve passes `c`
(`GammaCells Parity.blank j c`); `exists_greatest_below` gives the greatest such lap `k < u`; `gammaCell_iff` turns this
into `0 < visitCount (lapIter k Parity.blank) c` (the visit count read in the stage field at `k`) and, for every `m`
with `k < m < u`, into `visitCount (lapIter m Parity.blank) c = 0` (read at `m`): Last(k).
(c) `last_interval_zero_visits` (the index arithmetic: the laps `k + 1 + m` with `m < u − (k + 1)` lie strictly
between `k` and `u`, and `k + 1 + (u − (k + 1)) = u`) and `symbol_const_of_zero_visits` (`iter_symbol` with
`lapIter_add`): the laps `k + 1, …, u − 1` do not visit `c`, so the symbol of `c` in the stage field at `u` is its
symbol in the stage field at `k + 1`; `lapIter_succ'` makes that
`lapSymbols (lapIter k Parity.blank) c`, which is
`lapIter k Parity.blank c + increment (visitCount (lapIter k Parity.blank) c)` by definition at the variable index `k`.
(d) (F1), `topRight_cell_even_and_south_history_eq_north_history`, first conjunct, at the same `u`, `v` and `c`:
`parity (lapIter u Parity.blank c) = 0`, the symbol read in the stage field at `u`.
(e) B, `exchanged_of_visit_even_after`: the visit count of `c` at `k` is 1 or 2 (`visitCount_cases`; it is positive).
For a single pass, `parity_add`, `parity_increment_one` and the parity table `parity_eq_one_of_add_one_eq_zero` make
the symbol at `k` odd, `parity (lapIter k Parity.blank c) = 1`, and `exchanged_single_iff` gives the exchange; a double
pass exchanges by `exchanged_of_double`. Both lemmas are read off `exchanged_iff` (`Parity/Lap.lean` line 153).
(f) C, for each side `s`: `c` is a cell of the origin curve of the lap `k` (`gammaCell_iff`), and
`historyParity_succ_gammaCell` at `j = k` with the exchange of (e) (`ite_eq_left_of_eq_true`) gives the label
h_{k+1}(⟨c, s⟩) = `natParity (k + 1)`, read at the return `k + 1`.
(g) C, continued: no side of `c` lies on the origin curves of the laps `k + 1 + m` with `m < u − (k + 1)`
(`visitCount_zero_iff` with `last_interval_zero_visits`, from the third clause of Last(k)), so
`historyParity_blank_const_off_gamma (k + 1) (u − (k + 1))` carries the label from the return `k + 1` to the return
`k + 1 + (u − (k + 1)) = u`. The empty intervening interval `k + 1 = u` is the case `u − (k + 1) = 0`: then (c) and
(g) apply their lemmas at length zero, whose conclusions are identities at the index `k + 1 = u`, and the third clause
of Last(k) is vacuous.
(h) A: the witness `k` comes from (a) and (b), not from B or C; C at `Side.south` gives h_u(qS) = `natParity (k + 1)`,
and the second conjunct of (F1) at the same `c`, h_u(qS) = h_u(qN), transfers the value to qN. Both labels are those
of the actual counters at the time t(u).
No lap, field, symbol, visit count, counter, label, walk, footprint or return time is evaluated at a concrete index: the
arithmetic is on the variable indices and times and on the visit counts 0, 1 and 2, and the one table ranges over
`Fin 2`.

**Inherited, not reproved.** (F1) `topRight_cell_even_and_south_history_eq_north_history`
(`PlateauNorthEdgeHistory.ColumnHistory`); `historyParity_blank_const_off_gamma` (`PlateauFirstContact.Bounds`);
`historyParity_succ_gammaCell` (`Parity.ContactParity`); `visited_gammaCells` and `exists_greatest_below`
(`Parity.ContactIndex`); `GammaCells`, `historyParity` and `lapIter_add` (`Parity.DecisionDomains`); `gammaCell_iff`
(`Parity.Companions`); `W_visited_iff` (`Parity.History`); `W`, `blank`, `blank_blockAligned`,
`BlockAligned.finiteRotorSupport`, `emptyVisited`, `returnTime`, `lapIter_succ'` and `W_returnTime_visited`
(`Parity.Returns`); `walkFootprint` and `mem_walkFootprint` (`Parity.NonRepetition`); `BlankReturnDataEq` and
`blankReturnDataEq_iff` (`Parity.ReturnDataBridge`); `lapIter`, `visitedIter`, `iter_symbol` and `natParity`
(`Parity.Transport`); `OnGamma`, `visitCount`, `lapSymbols`, `Exchanged`, `visitCount_cases`, `exchanged_single_iff`,
`exchanged_of_double` and `visitCount_zero_iff` (`Parity.Lap`); `Parity`, `SymbolField`, `parity`, `increment`,
`parity_add` and `parity_increment_one` (`Parity.Symbols`); `Cell` (`Lattice`); `Side`; and, from Lean's core library,
among others `ite_eq_left_of_eq_true`, `eq_true`, `Or.inl`, `Eq.trans` and `Eq.symm`, with the tactics `omega` for the
index arithmetic and `decide` for the parity table.

**Proved again, privately.** Nothing: no private helper of a frozen module is proved again here, and all six private
helpers of this module are new. The bodies of the three public theorems call no `omega`: the index arithmetic of B and
C sits in the private `last_interval_zero_visits`.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists; it does not say whether the index `k` is even or odd at any pair, and it gives
the label of qN only as the formula `natParity (k + 1)`.

**Still open, and outside this module.** Nothing here concerns a lap after `u`, an offset ρ or the gap v = u + ρ + 3;
whether the hypotheses of the shortest strict gap force the index `k` of A to be even is not addressed. The full
visit-count classification, longer-gap forcing, the general column-count formalisation, base anchors and terminal
reachability are left for later.
-/

namespace TurmiteLean.Highways.PlateauLastVisitSupportArcs
open TurmiteLean.Parity PlateauFirstContact

/-- Step (a): a cell of the half-open footprint of the times t u, …, t v − 1 is in the stage visited set at `u`. -/
private theorem footprint_cell_visited_at_u (u v : Nat) (h : BlankReturnDataEq u v) (c : Cell)
    (hmem : c ∈ walkFootprint Parity.blank
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)) :
    visitedIter u Parity.blank emptyVisited c = true := by
  -- the head is at c at a time t u + n before t v
  obtain ⟨n, hn, hcell⟩ := (mem_walkFootprint Parity.blank
    (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
    (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) c).mp hmem
  -- so c is in the actual visited set at the time t v, which is the stage visited set at the return v
  have hW : (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).visited c = true :=
    (W_visited_iff Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) c).mpr
      ⟨returnTime Parity.blank blank_blockAligned.finiteRotorSupport u + n, by omega, hcell⟩
  rw [W_returnTime_visited Parity.blank blank_blockAligned v] at hW
  -- the visited conjunct of the equal return data: the stage visited sets at u and at v are equal
  obtain ⟨hV, -, -⟩ := (blankReturnDataEq_iff u v).mp h
  rw [hV]
  exact hW

/-- Step (b): a cell of the stage visited set at `u` has a last lap `k < u` that visits it (Last(k)). -/
private theorem exists_last_visiting_lap (u : Nat) (c : Cell)
    (hvis : visitedIter u Parity.blank emptyVisited c = true) :
    ∃ k, k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0) := by
  -- the greatest lap k < u whose origin curve passes c
  obtain ⟨k, hk, hg, hmax⟩ :=
    exists_greatest_below (P := fun j => GammaCells Parity.blank j c) u (visited_gammaCells Parity.blank u c hvis)
  refine ⟨k, hk, (gammaCell_iff (lapIter k Parity.blank) c).mp hg, fun m h₁ h₂ => ?_⟩
  -- no later lap before u passes c: zero visits
  have hnot : ¬ 0 < visitCount (lapIter m Parity.blank) c :=
    fun hpos => hmax m h₁ h₂ ((gammaCell_iff (lapIter m Parity.blank) c).mpr hpos)
  omega

/-- Step (c): laps that do not visit the cell `x` keep its symbol (`iter_symbol` with `lapIter_add`). -/
private theorem symbol_const_of_zero_visits (i n : Nat) (x : Cell)
    (hz : ∀ m, m < n → visitCount (lapIter (i + m) Parity.blank) x = 0) :
    lapIter (i + n) Parity.blank x = lapIter i Parity.blank x := by
  rw [lapIter_add i n Parity.blank]
  apply iter_symbol n x
  intro m hm
  show visitCount (lapIter m (lapIter i Parity.blank)) x = 0
  rw [← lapIter_add i m Parity.blank]
  exact hz m hm

/-- Step (e), a parity table: `a + 1 = 0` in `Parity` forces `a = 1`. -/
private theorem parity_eq_one_of_add_one_eq_zero (a : Parity) (h : a + 1 = 0) : a = 1 := by
  revert a
  decide

/-- Step (e): a lap that visits `x` and leaves it an even symbol exchanges it (single pass: odd symbol; double pass). -/
private theorem exchanged_of_visit_even_after (σ : SymbolField) (x : Cell) (hpos : 0 < visitCount σ x)
    (heven : parity (lapSymbols σ x) = 0) : Exchanged σ x := by
  rcases visitCount_cases σ x with h0 | h1 | h2
  · -- no visit: excluded by the positive visit count
    exfalso
    omega
  · -- a single pass: the symbol before the lap is odd, so the lap exchanges
    apply (exchanged_single_iff σ x h1).mpr
    have e : parity (σ x + increment (visitCount σ x)) = 0 := heven
    rw [h1, parity_add, parity_increment_one] at e
    exact parity_eq_one_of_add_one_eq_zero (parity (σ x)) e
  · -- a double pass exchanges in any case
    exact exchanged_of_double σ x h2

/-- Steps (c) and (g), index arithmetic: under Last(k) the laps k + 1 + m, m < u − (k + 1), do not visit `c`. -/
private theorem last_interval_zero_visits (u k : Nat) (c : Cell) (hku : k < u)
    (hzero : ∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0) :
    (∀ m, m < u - (k + 1) → visitCount (lapIter (k + 1 + m) Parity.blank) c = 0) ∧ k + 1 + (u - (k + 1)) = u :=
  ⟨fun m hm => hzero (k + 1 + m) (by omega) (by omega), by omega⟩

/-- **Every last visiting lap before the return `u` exchanges the prescribed top-right cell.** For odd return indices
`u < v` of the blank start with equal return data, let `c` be a top-right cell of the half-open walk footprint of the
times t u, …, t v − 1, where t i is `returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`, and let `k < u`
be a lap whose origin curve passes `c` (a positive visit count of `c` in the stage field at `k`) such that no lap
strictly between `k` and `u` passes `c`. Then the lap `k` exchanges `c`: the rotor of the symbol of `c` changes. The
exchange, a label value and the side by which the lap passes `c` are not assumed; no offset, first-single-pass, gap or
slide hypothesis is used. -/
theorem topRight_cell_last_pass_exchanged (u v : Nat) (hu : u % 2 = 1)
    (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (k : Nat)
    (hk : k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0)) :
    Exchanged (lapIter k Parity.blank) c := by
  obtain ⟨hku, hpos, hzero⟩ := hk
  -- (d) (F1) at the same u, v and c: the symbol of c in the stage field at u is even
  have heven :=
    (PlateauNorthEdgeHistory.topRight_cell_even_and_south_history_eq_north_history u v hu hv huv h c hc).1
  -- (c) the laps k + 1, …, u − 1 do not visit c: its symbol at u is its symbol at k + 1, the lap image at k
  obtain ⟨hz, e⟩ := last_interval_zero_visits u k c hku hzero
  have hconst := symbol_const_of_zero_visits (k + 1) (u - (k + 1)) c hz
  rw [e, lapIter_succ'] at hconst
  rw [hconst] at heven
  -- (e) the lap k visits c and leaves it an even symbol: it exchanges c
  exact exchanged_of_visit_even_after (lapIter k Parity.blank) c hpos heven

/-- **At the return `u` every side of the prescribed top-right cell carries the parity of the last visiting lap's
index plus one.** Under the hypotheses of `topRight_cell_last_pass_exchanged` (odd return indices `u < v` of the blank
start with equal return data, `c` top-right in the half-open walk footprint of the times t u, …, t v − 1, and a lap
`k < u` that visits `c` with no visit to `c` by the laps strictly between `k` and `u`), for every side `s` the actual
history label of the half-edge `⟨c, s⟩` at the return `u`, the parity of its actual crossing counter at the time t u,
is `natParity (k + 1)`. No exchange, label value or side is assumed, and at `k + 1 = u` no lap lies in between. -/
theorem topRight_cell_side_history_eq_natParity_last_pass (u v : Nat) (hu : u % 2 = 1)
    (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (k : Nat)
    (hk : k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0)) :
    ∀ s : Side, historyParity Parity.blank blank_blockAligned u ⟨c, s⟩ = natParity (k + 1) := by
  -- (e) the lap k exchanges c
  have hex := topRight_cell_last_pass_exchanged u v hu hv huv h c hc k hk
  obtain ⟨hku, hpos, hzero⟩ := hk
  obtain ⟨hz, e⟩ := last_interval_zero_visits u k c hku hzero
  intro s
  -- (f) c is a cell of the origin curve of the lap k; the label of ⟨c, s⟩ at the return k + 1
  have hg : GammaCells Parity.blank k c := (gammaCell_iff (lapIter k Parity.blank) c).mpr hpos
  have hsucc := historyParity_succ_gammaCell Parity.blank blank_blockAligned k c hg s
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hex))] at hsucc
  -- (g) no side of c is on the origin curves of the laps k + 1, …, u − 1: the label is constant up to the return u
  have hoff : ∀ m, m < u - (k + 1) → ¬ OnGamma (lapIter (k + 1 + m) Parity.blank) ⟨c, s⟩ :=
    fun m hm => (visitCount_zero_iff (lapIter (k + 1 + m) Parity.blank) c).mp (hz m hm) s
  have hconst := historyParity_blank_const_off_gamma (k + 1) (u - (k + 1)) ⟨c, s⟩ hoff
  rw [e] at hconst
  exact hconst.trans hsucc

/-- **A last lap before the return `u` visits the prescribed top-right cell, and the history label of its north edge at
`u` is the parity of that lap's index plus one.** For odd return indices `u < v` of the blank start with equal return
data and a top-right cell `c` of the half-open walk footprint of the times t u, …, t v − 1, there is a lap `k < u` that
visits `c` (a positive visit count of `c` in the stage field at `k`) such that no lap strictly between `k` and `u`
visits `c`, and the actual history label at the return `u` of the south side of the cell above `c` (the parity of its
actual crossing counter at the time t u; the half-edge represents the north edge of `c`) is `natParity (k + 1)`. The
witness `k` comes from the visited set at `u`; no offset, first-single-pass, gap or slide hypothesis is used. -/
theorem topRight_cell_north_history_eq_natParity_last_pass (u v : Nat) (hu : u % 2 = 1)
    (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    ∃ k, k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0) ∧
      historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩ = natParity (k + 1) := by
  -- (a) and (b) the witness: the last lap before u that visits c, from the visited set at u
  obtain ⟨k, hku, hpos, hzero⟩ :=
    exists_last_visiting_lap u c (footprint_cell_visited_at_u u v h c hc.1)
  -- (h) C at the south side, and the second conjunct of (F1) at the same c
  have hS := topRight_cell_side_history_eq_natParity_last_pass u v hu hv huv h c hc k ⟨hku, hpos, hzero⟩
    Side.south
  have hcol :=
    (PlateauNorthEdgeHistory.topRight_cell_even_and_south_history_eq_north_history u v hu hv huv h c hc).2
  exact ⟨k, hku, hpos, hzero, hcol.symm.trans hS⟩

#print axioms topRight_cell_last_pass_exchanged
#print axioms topRight_cell_side_history_eq_natParity_last_pass
#print axioms topRight_cell_north_history_eq_natParity_last_pass

end TurmiteLean.Highways.PlateauLastVisitSupportArcs
