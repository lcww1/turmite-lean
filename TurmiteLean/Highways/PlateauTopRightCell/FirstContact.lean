import TurmiteLean.Highways.PlateauFirstContact.Bounds
import TurmiteLean.Parity.CornerVisits
import TurmiteLean.Parity.BoundedReturns

/-!
# The top-right footprint cell differs from every first-contact cell (new module)

New in the M2 milestone of 2026-12-05. It formalises the cell inequality of Section 1 of
`docs/m2_rho_ge_four_audit_corrections_note.md`: the top-right footprint cell c★ differs from every first-contact
cell y. It changes no existing module, definition or theorem statement. It imports
`TurmiteLean.Highways.PlateauFirstContact.Bounds` (and through it `Contact` of the first-single-pass milestone and the
plateau-separation shadow module), `TurmiteLean.Parity.CornerVisits` (and through it `NonRepetition`,
`IntervalVisits` and `ExtremalCell`) and `TurmiteLean.Parity.BoundedReturns`.

**Setting.** For return indices `u` and `v` of the blank start write t(r) for
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport r` and F for
`walkFootprint Parity.blank (t u) (t v)`, the HALF-OPEN walk footprint: the head cells of the actual walk at the times
t u, …, t v − 1. A departure from a cell is a step taken at it; `departureCount Parity.blank (t u) (t v - t u) c`
counts the departures from `c` at those times (the arrival at t v is not counted).

**What is proved.** `topRight_cell_ne_first_contact`: for odd `u < v` with `BlankReturnDataEq u v` and
`FirstSinglePass u v ρ` there is a cell `c`, chosen once by the existential before the quantifier over `y`, such that
* `c` is the top-right cell of F: `c ∈ F`, `d.2 ≤ c.2` for every `d ∈ F`, and `d.1 ≤ c.1` for every `d ∈ F` with
  `d.2 = c.2`;
* the walk departs from `c` exactly once at the times t u, …, t v − 1:
  `departureCount Parity.blank (t u) (t v - t u) c = 1`;
* `c ≠ y` for every cell `y` with `SinglePass u v ρ y`, that is every cell of the return mask `returnMask u v` whose
  visit count on the lap of `lapIter (u + ρ) Parity.blank` is one.
The statement is uniform in ρ: it assumes neither `4 ≤ ρ` nor the failure of the immediate two-step slide.

**How (the commission's route).** The witness (`topRight_footprint_witness`) is the cell that `exists_topRight` gives
for F (nonempty by `walkFootprint_ne_nil`), kept by name through the proof: `corner_visit_count`, with its north and
east neighbours absent and the two return poses equal (`atOrigin_W_returnTime`), gives one or two departures, and two
would switch its rotor (`W_symbols_interval`, `rotorOf_add_two`, `switchRotor_ne`) against the rotor conjunct of
`BlankReturnDataEq u v` read at the two return times (`W_returnTime_symbols`). The lap-to-departure bridge
(`lap_visit_departure_pos`): a positive visit count of a cell on the lap of `lapIter m Parity.blank` (one or two, by
`visitCount_le_two`) changes its stage symbol (`lapIter_succ'`, `lapSymbols`, `symbol_add_increment_ne`), whereas no
departure in [t m, t (m + 1)) would leave that symbol fixed (`W_symbols_interval`, `W_returnTime_symbols`); so the walk
departs from the cell in that interval. A first-contact cell `y` is passed once by the lap at `u + ρ`. From its mask
membership a half-edge `q` of `y` has `labelDifference u v q = 1`; `historyParity_blank_const_off_gamma` over the whole
interval puts `q` on the origin curve of some lap before `v`, and `labelDifference_zero_on_gamma` excludes the laps
`u` to `u + ρ`, so that lap `j` satisfies u + ρ < j < v (`singlePass_later_lap`); `gammaCell_iff` makes the visit
count of `y` on the lap `j` positive. The bridge at the laps `u + ρ` and `j`, with `departureCount_add` over the ordered
return times (`returnTime_lt_of_lt`), gives `y` two departures in disjoint subintervals of [t u, t v)
(`singlePass_two_departures`), against the single departure of `c` (`one_departure_ne_singlePass`).

**Inherited, not reproved.** `exists_topRight` (`ExtremalCell`); `walkFootprint`, `walkFootprint_ne_nil` and
`symbol_add_increment_ne` (`NonRepetition`); `departureCount` and `W_symbols_interval` (`IntervalVisits`);
`corner_visit_count` and `departureCount_add` (`CornerVisits`); `blank`, `blank_blockAligned`,
`BlockAligned.finiteRotorSupport`, `W`, `returnTime`, `returnTime_lt`, `lapIter_succ'`, `W_returnTime_symbols` and
`atOrigin_W_returnTime` (`Returns`); `returnTime_lt_of_lt` (`BoundedReturns`); `BlankReturnDataEq`
(`ReturnDataBridge`); `OnGamma`, `visitCount`, `visitCount_le_two` and `lapSymbols` (`Lap`); `GammaCell` and
`gammaCell_iff` (`Companions`); `lapIter` (`Transport`); `rotorOf`, `increment`, `entryPair`, `add_increment_zero`,
`rotorOf_add_two` and `switchRotor_ne` (`Symbols`); `changeMask` (`AdmissibleChange`); `labelDifference` and
`returnMask` (plateau-separation shadow module); `SinglePass` and `FirstSinglePass` (`Contact`);
`historyParity_blank_const_off_gamma`, `labelDifference_zero_on_gamma`, `parity_eq_one_of_ne` and
`parity_one_ne_zero` (`Bounds`); and, reached through the imports of `Bounds`, `historyParity`, `parity_double` and
`oddColour`.

**The theorem is CONDITIONAL** on its hypotheses `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v` and
`FirstSinglePass u v ρ`. This module does not assert that a pair of returns with these hypotheses exists, nor that
none exists. Every helper is private.

**Still open, and outside this module.** The reachability obstruction for ρ ≥ 4 remains open. The selected offset-3
companion cell is written x, apart from c★: whether c★ = x remains open in general, and nothing here concerns x.
Nothing here states anything about support arcs, base curves, base anchors, terminal pairs or reachability; the
location of the support arc of c★ keeps its existing paper status. Offsets are added to the variable indices only; no
stage is evaluated at a concrete index.
-/

namespace TurmiteLean.Highways.PlateauTopRightCell
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- The return times of the blank start are monotone in the index. -/
private theorem blank_returnTime_mono (a b : Nat) (hab : a ≤ b) :
    returnTime Parity.blank blank_blockAligned.finiteRotorSupport a ≤
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport b := by
  rcases Nat.lt_or_eq_of_le hab with hlt | heq
  · exact Nat.le_of_lt (returnTime_lt_of_lt Parity.blank blank_blockAligned.finiteRotorSupport hlt)
  · subst heq
    exact Nat.le_refl _

/-- For return indices `a ≤ b ≤ c` the departures in [t a, t c) are those in [t a, t b) plus those in [t b, t c). -/
private theorem departureCount_split_returns (a b c : Nat) (x : Cell) (hab : a ≤ b) (hbc : b ≤ c) :
    departureCount Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport a)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport c -
          returnTime Parity.blank blank_blockAligned.finiteRotorSupport a) x =
      departureCount Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport a)
          (returnTime Parity.blank blank_blockAligned.finiteRotorSupport b -
            returnTime Parity.blank blank_blockAligned.finiteRotorSupport a) x +
        departureCount Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport b)
          (returnTime Parity.blank blank_blockAligned.finiteRotorSupport c -
            returnTime Parity.blank blank_blockAligned.finiteRotorSupport b) x := by
  have m1 := blank_returnTime_mono a b hab
  have m2 := blank_returnTime_mono b c hbc
  have e1 : returnTime Parity.blank blank_blockAligned.finiteRotorSupport c -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport a =
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport b -
          returnTime Parity.blank blank_blockAligned.finiteRotorSupport a) +
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport c -
          returnTime Parity.blank blank_blockAligned.finiteRotorSupport b) := by
    omega
  have e2 : returnTime Parity.blank blank_blockAligned.finiteRotorSupport a +
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport b -
          returnTime Parity.blank blank_blockAligned.finiteRotorSupport a) =
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport b := by
    omega
  rw [e1, departureCount_add, e2]

/-- A symbol of `x` that differs at the times `b` and `a ≤ b` forces a departure from `x` in [a, b). -/
private theorem departureCount_pos_of_symbol_ne (σ₀ : SymbolField) (a b : Nat) (x : Cell) (hab : a ≤ b)
    (hne : (W σ₀ b).symbols x ≠ (W σ₀ a).symbols x) : 0 < departureCount σ₀ a (b - a) x := by
  apply Nat.pos_of_ne_zero
  intro hz
  apply hne
  have hs := W_symbols_interval σ₀ a (b - a) x
  change (W σ₀ (a + (b - a))).symbols x = (W σ₀ a).symbols x + increment (departureCount σ₀ a (b - a) x) at hs
  rw [hz, add_increment_zero, Nat.add_sub_of_le hab] at hs
  exact hs

/-- **The lap-to-departure bridge.** A positive visit count on the lap `m` gives a departure in [t m, t (m + 1)). -/
private theorem lap_visit_departure_pos (m : Nat) (x : Cell) (hpos : 0 < visitCount (lapIter m Parity.blank) x) :
    0 < departureCount Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport m)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport (m + 1) -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport m) x := by
  apply departureCount_pos_of_symbol_ne Parity.blank _ _ x
    (Nat.le_of_lt (returnTime_lt Parity.blank blank_blockAligned.finiteRotorSupport m))
  rw [W_returnTime_symbols Parity.blank blank_blockAligned (m + 1),
    W_returnTime_symbols Parity.blank blank_blockAligned m, lapIter_succ']
  show lapIter m Parity.blank x + increment (visitCount (lapIter m Parity.blank) x) ≠ lapIter m Parity.blank x
  have hle := visitCount_le_two (lapIter m Parity.blank) x
  rcases (show visitCount (lapIter m Parity.blank) x = 1 ∨ visitCount (lapIter m Parity.blank) x = 2 by omega)
    with h1 | h2
  · rw [h1]
    exact (symbol_add_increment_ne (lapIter m Parity.blank x)).1
  · rw [h2]
    exact (symbol_add_increment_ne (lapIter m Parity.blank x)).2

/-- **The witness.** The top-right cell of the half-open footprint of [t u, t v), kept by name, has one departure. -/
private theorem topRight_footprint_witness (u v : Nat) (huv : u < v) (h : BlankReturnDataEq u v) :
    ∃ c : Cell,
      (c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) ∧
      departureCount Parity.blank
          (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
          (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
            returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) c = 1 := by
  have hab : returnTime Parity.blank blank_blockAligned.finiteRotorSupport u <
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport v :=
    returnTime_lt_of_lt Parity.blank blank_blockAligned.finiteRotorSupport huv
  have hcell : (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).cell =
      (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).cell :=
    (atOrigin_W_returnTime Parity.blank blank_blockAligned u).1.trans
      (atOrigin_W_returnTime Parity.blank blank_blockAligned v).1.symm
  have hhead : (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).heading =
      (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).heading :=
    (atOrigin_W_returnTime Parity.blank blank_blockAligned u).2.trans
      (atOrigin_W_returnTime Parity.blank blank_blockAligned v).2.symm
  have hrotW : ∀ x,
      rotorOf ((W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).symbols x) =
        rotorOf ((W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).symbols x) := by
    rw [W_returnTime_symbols Parity.blank blank_blockAligned v, W_returnTime_symbols Parity.blank blank_blockAligned u]
    exact h.2.1
  obtain ⟨c, hcmem, hmax2, hmax1, hN, hE⟩ :=
    exists_topRight (walkFootprint Parity.blank
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v))
      (walkFootprint_ne_nil Parity.blank _ _ hab)
  refine ⟨c, ⟨hcmem, hmax2, hmax1⟩, ?_⟩
  rcases corner_visit_count Parity.blank _ _ hcell hhead c Side.north Side.east (by decide) (by decide)
      hcmem hN hE with h1 | h2
  · exact h1
  · exfalso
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
    rw [h2, Nat.add_sub_of_le (Nat.le_of_lt hab)] at hs
    have hr := hrotW c
    rw [hs, rotorOf_add_two] at hr
    exact switchRotor_ne _ hr

/-- A first-contact cell has a positive visit count on the lap of some `j` with u + ρ < j < v. -/
private theorem singlePass_later_lap (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (y : Cell) (hy : SinglePass u v ρ y) :
    ∃ j, u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y := by
  have hne : labelDifference u v ⟨y, (entryPair (oddColour y)).1⟩ ≠
      labelDifference u v ⟨y, (entryPair (oddColour y)).2⟩ := hy.1
  obtain ⟨s, hs⟩ : ∃ s : Side, labelDifference u v ⟨y, s⟩ = 1 := by
    rcases parity_eq_one_of_ne _ _ hne with e | e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  have hlap : ∃ m, m < v - u ∧ OnGamma (lapIter (u + m) Parity.blank) ⟨y, s⟩ := by
    apply Classical.byContradiction
    intro hno
    have hoff : ∀ m, m < v - u → ¬ OnGamma (lapIter (u + m) Parity.blank) ⟨y, s⟩ :=
      fun m hm hg => hno ⟨m, hm, hg⟩
    have hc := historyParity_blank_const_off_gamma u (v - u) ⟨y, s⟩ hoff
    rw [Nat.add_sub_of_le (Nat.le_of_lt huv)] at hc
    have hz : labelDifference u v ⟨y, s⟩ = 0 := by
      show historyParity Parity.blank blank_blockAligned u ⟨y, s⟩ +
        historyParity Parity.blank blank_blockAligned v ⟨y, s⟩ = 0
      rw [hc]
      exact parity_double _
    rw [hs] at hz
    exact parity_one_ne_zero hz
  obtain ⟨m, hm, hg⟩ := hlap
  rcases Nat.lt_or_ge ρ m with hlt | hge
  · exact ⟨u + m, by omega, by omega, (gammaCell_iff (lapIter (u + m) Parity.blank) y).mp ⟨s, hg⟩⟩
  · exfalso
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m hge ⟨y, s⟩ hg
    rw [hs] at hz
    exact parity_one_ne_zero hz

/-- A first-contact cell is departed from at least twice in [t u, t v): on the lap `u + ρ` and on a later lap. -/
private theorem singlePass_two_departures (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (y : Cell) (hy : SinglePass u v ρ y) :
    2 ≤ departureCount Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) y := by
  obtain ⟨j, hρj, hjv, hvis⟩ := singlePass_later_lap u v ρ hu hv huv h hρ y hy
  have hfirst : 0 < visitCount (lapIter (u + ρ) Parity.blank) y := Nat.lt_of_lt_of_eq Nat.zero_lt_one hy.2.symm
  have d1 := lap_visit_departure_pos (u + ρ) y hfirst
  have d2 := lap_visit_departure_pos j y hvis
  have s1 := departureCount_split_returns u (u + ρ) v y (by omega) (by omega)
  have s2 := departureCount_split_returns (u + ρ) (u + ρ + 1) v y (by omega) (by omega)
  have s3 := departureCount_split_returns (u + ρ + 1) j v y (by omega) (by omega)
  have s4 := departureCount_split_returns j (j + 1) v y (by omega) (by omega)
  omega

/-- **The one-departure helper.** A cell departed from exactly once in [t u, t v) is no first-contact cell. -/
private theorem one_departure_ne_singlePass (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (c : Cell)
    (hc : departureCount Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) c = 1) :
    ∀ y : Cell, SinglePass u v ρ y → c ≠ y := by
  intro y hy hcy
  have h2 := singlePass_two_departures u v ρ hu hv huv h hρ y hy
  rw [← hcy, hc] at h2
  omega

/-- **The top-right footprint cell differs from every first-contact cell.** For odd return indices `u < v` of the
blank start with equal return data and least single-pass offset `ρ`, there is a cell `c` that is the top-right cell
of the walk footprint of the times `t u, …, t v − 1`, that the walk departs from exactly once at those times, and that
is different from every cell `y` of the return mask passed exactly once by the lap at `u + ρ`. -/
theorem topRight_cell_ne_first_contact (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) :
    ∃ c : Cell,
      (c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) ∧
      departureCount Parity.blank
          (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
          (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
            returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) c = 1 ∧
      (∀ y : Cell, SinglePass u v ρ y → c ≠ y) := by
  obtain ⟨c, htop, hone⟩ := topRight_footprint_witness u v huv h
  exact ⟨c, htop, hone, one_departure_ne_singlePass u v ρ hu hv huv h hρ c hone⟩

#print axioms topRight_cell_ne_first_contact

end TurmiteLean.Highways.PlateauTopRightCell
