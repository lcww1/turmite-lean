import TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell

/-!
# The later visits of a first-contact cell: the count law and two short-gap consequences (new module)

New in the M2 milestone of 2026-12-09. It formalises the count law of section 6 of
`docs/m2_larger_gap_first_contact_shared_curve_audit.md` (a paper deduction there) and proves two short-gap
consequences of it with `stageH1`. That section states neither consequence for every first-contact cell. At
v = u + ρ + 3 it applies the count only to a cell, passed by the lap u + ρ, of the T_u curve of the south side of
the top-right footprint cell, in its triple (r, r + 1, r + 2), r = u + ρ, of the laps that first pass a cell of that
curve, first exchange one and first carry that south side, and it bounds that cell's first later count by its (L3).
At v = u + ρ + 4 its line 92 lists, for such a cell in the same triple, the count triples (0, 2, 2), (1, 1, 2) and
(1, 2, 1), of which the theorem here leaves only (1, 2, 1) for a first-contact cell that the lap u + ρ does not
exchange. It changes no existing module, definition or theorem statement. It imports
`TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` only; every other declaration it uses is reached
through that import.

**Setting.** For return indices `u` and `v` of the blank start and an offset ρ write r = u + ρ; σ_m for
`lapIter m Parity.blank`, the stage field at m; T_m for `tiling (lapIter m Parity.blank)`, its tiling, and Γ_m for
its origin curve (`OnGamma (lapIter m Parity.blank)`); c_m(y) for `visitCount (lapIter m Parity.blank) y`, the
number of arcs of the cell y on Γ_m; δ for `labelDifference u v`, the sum of the actual history labels
`historyParity Parity.blank blank_blockAligned u` and `historyParity Parity.blank blank_blockAligned v` (each the
parity of the actual crossing counter at the return time `returnTime Parity.blank
blank_blockAligned.finiteRotorSupport` of its index); and M for `returnMask u v`, the toggle mask of δ. A
first-contact cell is a cell `y` with `SinglePass u v ρ y`: `y` lies in M and c_r(y) = 1. The later visit count of
`y` is the sum

  `((List.range (v - (u + ρ + 1))).map (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum`,

the sum of c_m(y) over the laps m = u + ρ + 1 + k with k < v − (u + ρ + 1), that is over r < m < v, both endpoints
excluded. Write S(y) for it in this text only: the sum has no definition of its own, and every statement below
writes it out.

**What is proved.** Every theorem assumes `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v` and
`FirstSinglePass u v ρ`, then (in the two gap theorems) the gap equality, then a PRESCRIBED cell `y`, bound before
its hypothesis `SinglePass u v ρ y`; every conclusion is about that cell.
* `firstContact_later_visits_pos`: 0 < S(y).
* `firstContact_later_visits_mod_four`: S(y) % 4 = 2 if `Exchanged (lapIter (u + ρ) Parity.blank) y`, and
  S(y) % 4 = 0 if not.
* `firstContact_four_le_later_visits_of_not_exchanged`: if the lap r does not exchange y, then 4 ≤ S(y): an
  unexchanged contact needs at least four further visits counted with multiplicity.
* `firstContact_exchanged_of_gap_three`: if `v = u + ρ + 3`, the lap r exchanges y.
* `firstContact_later_counts_of_gap_four_of_not_exchanged`: if `v = u + ρ + 4` and the lap r does not exchange y,
  then c_{r+1}(y) = 1, c_{r+2}(y) = 2 and c_{r+3}(y) = 1. This is a necessary local condition on the counts of the
  three later laps, not a statement that such a cell exists.

**Hypotheses.** Exactly the ones listed, in that order, with `¬ Exchanged (lapIter (u + ρ) Parity.blank) y` after
the cell's hypothesis in the third and fifth theorems. There is no lower bound and no parity hypothesis on ρ, no
hypothesis on the two-step slide in either direction (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation),
and none on a history label, on an exchange on a curve or on a lap after r. `u < v` is kept in the two gap theorems
although the gap equality implies it.

**How (the commission's route, in its order).**
(c1) The total increment. `symbol_succ`: by `lapIter_succ'` and the definition of `lapSymbols`, the lap m adds
`increment` of c_m(x) to the symbol, in `Fin 4`. `symbol_after_laps`: by induction on the number n of laps (with
`sum_range_succ` and `increment_add`), σ_{i+n}(x) is σ_i(x) plus the increment of the summed counts of the laps
i, …, i + n − 1. `mask_total_increment`: at a cell of M, `field_eq_toggle` and `toggleOn_of` give
σ_v(x) = `flip0` σ_u(x), and a table of the sixteen pairs of symbols reads the total increment from u to v off
`flip0`: 1 modulo 4 for an even σ_u(x) and 3 modulo 4 for an odd one.
(c2) Removing the laps up to r. `symbol_at_contact`: `zero_below` gives c_{u+k}(y) = 0 for every k < ρ, so
σ_r(y) = σ_u(y). `later_visits_mod_four_of_parity`: the total sum over `List.range (v - u)` is split by
`sum_range_split`, first after the ρ laps u, …, r − 1 and then after the lap r, into 0 (`zero_below`,
`sum_range_eq_zero`), the single visit c_r(y) = 1 on r (`sum_range_one`) and S(y); so S(y) % 4 is 0 for an even
σ_u(y) and 2 for an odd one. `exchanged_single_iff` reads the exchange by the lap r off the parity of
σ_r(y) = σ_u(y): `firstContact_later_visits_mod_four`.
(c3) Strict positivity. A residue of zero alone allows an empty tail, so the proof uses a support side:
`singlePass_support_side` gives a side b with δ⟨y, b⟩ = 1. `support_side_later_lap`: some lap u + m with m < v − u
has ⟨y, b⟩ on Γ_{u+m} (otherwise `historyParity_blank_const_off_gamma` makes the history label of ⟨y, b⟩ the same
at v as at u, and δ⟨y, b⟩ = 0 by `parity_double`), and none with m ≤ ρ has (`labelDifference_zero_on_gamma`
through r). So m = ρ + 1 + k with k < v − (u + ρ + 1), c_{u+m}(y) > 0 (`visitCount_zero_iff`), and a term is at
most the sum (`term_le_sum_range`): `firstContact_later_visits_pos`.
(c4) `firstContact_four_le_later_visits_of_not_exchanged`: a positive multiple of 4 is at least 4.
(g) The actual symbol update and `H1`. `odd_after_unexchanged_single`: an unexchanged singly passed cell has an even
symbol at r (`exchanged_single_iff`) and an odd one at r + 1 (`symbol_succ`, `parity_add`,
`parity_increment_one`). `visitCount_le_one_of_odd`: by `stageH1` (H1 at every stage of the blank start) and the
definition of `H1` (a doubly passed cell has an even symbol), a lap entering a cell with an odd symbol passes it at
most once. At v = r + 3 the two remaining laps give S(y) = c_{r+1}(y) + c_{r+2}(y) ≤ 1 + 2 (`sum_range_two`),
against (c4): `firstContact_exchanged_of_gap_three`. At v = r + 4 the three remaining laps give
S(y) = c_{r+1}(y) + c_{r+2}(y) + c_{r+3}(y) (`sum_range_three`), with S(y) % 4 = 0 and 4 ≤ S(y), each count at
most 2 (`visitCount_le_two`) and c_{r+1}(y) ≤ 1. If c_{r+1}(y) were 0, the lap r + 2 would still enter odd
(`symbol_succ`, `add_increment_zero`), so S(y) ≤ 0 + 1 + 2. If the first two counts were 1 each, the lap r + 3
would enter odd (the odd symbol at r + 1 plus two increments of 1: `symbol_succ`, `parity_add`,
`parity_increment_one`, `parity_double`), so S(y) ≤ 3. A count c_{r+2}(y) = 0 gives S(y) ≤ 3. So c_{r+1}(y) = 1,
c_{r+2}(y) = 2, and S(y) % 4 = 0 leaves c_{r+3}(y) = 1 (a case analysis by `visitCount_cases`):
`firstContact_later_counts_of_gap_four_of_not_exchanged`.
Every index of a stage field written in the code is an expression in the variables i, k, m, n, r, u and ρ, never a
numeral alone; the only numerals in these indices are 1, 2 and 3, and the history labels are read at u and v. No
lap, field, visit count, label or curve is evaluated at a concrete index. The one table decided by `decide` (in
`mask_total_increment`) ranges over the sixteen pairs (a, s) of symbols of `Fin 4`; the parity steps use lemmas,
not tables.

**Inherited, not reproved.** `zero_below` (`StoppedShadow`); `SinglePass`, `FirstSinglePass` and
`firstSinglePass_lt` (`Contact`); `historyParity_blank_const_off_gamma`, `labelDifference_zero_on_gamma` and
`parity_one_ne_zero` (`Bounds`); `singlePass_support_side` (`PlateauLowerRowSeparation.TopRightCell`);
`field_eq_toggle`, `labelDifference` and `returnMask` (plateau-separation shadow module); `toggleOn_of` and `flip0`
(`ComponentToggle`); `stageH1`, `lapIter_succ'`, `blank` and `blank_blockAligned` (`Returns`); `H1` and
`symbol_add_assoc` (`Realisation`); `historyParity` (`DecisionDomains`); `BlankReturnDataEq` (`ReturnDataBridge`);
`lapIter` (`Transport`); `OnGamma`, `visitCount`, `visitCount_le_two`, `visitCount_cases`, `visitCount_zero_iff`,
`lapSymbols`, `Exchanged` and `exchanged_single_iff` (`Lap`); `increment`, `parity`, `parity_add`,
`add_increment_zero`, `parity_increment_one` and `parity_cases` (`Symbols`); `parity_double` (`Propagation`);
`parity_zero_add` (`Decision`); and the core lemmas `List.range_succ`, `List.range_zero`, `List.map_append`,
`List.map_cons`, `List.map_nil`, `List.sum_append`, `List.sum_cons`, `List.sum_nil`, `Fin.ext` and `Fin.val_add`.
None of the private helpers of this module is modelled on a private helper of a frozen module, with one exception:
`support_side_later_lap` follows the proof of the private `onGamma_next_lap` of
`PlateauSouthSupportSide.SharedBaseCurve` (its lines 129 to 150) except for the gap step (its lines 144 to 146, where
that proof uses its gap equality): in their place it returns the lap with its bound ρ < m, it keeps that bound in
its conclusion, and it takes no gap equality.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists. Every helper is private.

**Still open, and outside this module.** The existence of an actual pair with these hypotheses; whether a
first-contact cell shares the base curve of the top-right footprint cell at a strict gap in general (the full
strict-gap question stays open); which later laps carry which half-edges; any gap other than the ones in the
hypotheses; base anchors, terminal pairs and reachability.
-/

namespace TurmiteLean.Highways.PlateauFirstContactVisitCount
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- List arithmetic: the sum over `List.range (n + 1)` is the sum over `List.range n` plus the last term. -/
private theorem sum_range_succ (f : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]

/-- List arithmetic: a sum over `List.range 1` is its term at offset 0. -/
private theorem sum_range_one (f : Nat → Nat) : ((List.range 1).map f).sum = f 0 := by
  have e := sum_range_succ f 0
  rw [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add (f 0)] at e
  exact e

/-- List arithmetic: a sum over `List.range 2` is its terms at the offsets 0 and 1. -/
private theorem sum_range_two (f : Nat → Nat) : ((List.range 2).map f).sum = f 0 + f 1 := by
  have e := sum_range_succ f 1
  rw [sum_range_one] at e
  exact e

/-- List arithmetic: a sum over `List.range 3` is its terms at the offsets 0, 1 and 2. -/
private theorem sum_range_three (f : Nat → Nat) : ((List.range 3).map f).sum = f 0 + f 1 + f 2 := by
  have e := sum_range_succ f 2
  rw [sum_range_two] at e
  exact e

/-- List arithmetic: every term of a sum over `List.range n` is at most the sum. -/
private theorem term_le_sum_range (f : Nat → Nat) : ∀ n k, k < n → f k ≤ ((List.range n).map f).sum := by
  intro n
  induction n with
  | zero =>
    intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro k hk
    rw [sum_range_succ]
    rcases Nat.lt_or_ge k n with hlt | hge
    · have hle := ih k hlt
      omega
    · have e : k = n := by omega
      rw [e]
      omega

/-- List arithmetic: a sum over `List.range n` whose terms all vanish is zero. -/
private theorem sum_range_eq_zero (f : Nat → Nat) :
    ∀ n, (∀ k, k < n → f k = 0) → ((List.range n).map f).sum = 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [List.range_zero, List.map_nil, List.sum_nil]
  | succ n ih =>
    intro hz
    rw [sum_range_succ, ih (fun k hk => hz k (Nat.lt_succ_of_lt hk)), hz n (Nat.lt_succ_self n)]

/-- List arithmetic: a sum of the terms `g (i + k)` over `List.range (a + b)`, split after its first `a` terms. -/
private theorem sum_range_split (g : Nat → Nat) (i a : Nat) : ∀ b,
    ((List.range (a + b)).map (fun k => g (i + k))).sum =
      ((List.range a).map (fun k => g (i + k))).sum + ((List.range b).map (fun k => g (i + a + k))).sum := by
  intro b
  induction b with
  | zero =>
    rw [Nat.add_zero, List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc a b 1, sum_range_succ, ih, sum_range_succ, Nat.add_assoc i a b, Nat.add_assoc]

/-- Symbol arithmetic: the increment of a sum is the sum of the increments, in `Fin 4`. -/
private theorem increment_add (a b : Nat) : increment (a + b) = increment a + increment b := by
  apply Fin.ext
  (try simp [increment, Fin.val_add]) <;> omega

/-- Step (c1): the lap m adds the increment of the visit count to the symbol (`lapIter_succ'`, `lapSymbols`). -/
private theorem symbol_succ (m : Nat) (x : Cell) :
    lapIter (m + 1) Parity.blank x =
      lapIter m Parity.blank x + increment (visitCount (lapIter m Parity.blank) x) := by
  rw [lapIter_succ']
  rfl

/-- Step (c1): after the laps i, …, i + n − 1 the symbol has gained the increment of the summed visit counts. -/
private theorem symbol_after_laps (i : Nat) (x : Cell) : ∀ n,
    lapIter (i + n) Parity.blank x =
      lapIter i Parity.blank x +
        increment (((List.range n).map (fun k => visitCount (lapIter (i + k) Parity.blank) x)).sum) := by
  intro n
  induction n with
  | zero =>
    rw [Nat.add_zero, List.range_zero, List.map_nil, List.sum_nil, add_increment_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, symbol_succ, ih, sum_range_succ, increment_add, symbol_add_assoc]

/-- Step (c1): at a mask cell the total increment from u to v is 1 mod 4 for an even symbol at u, 3 for an odd one. -/
private theorem mask_total_increment (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u ≤ v)
    (h : BlankReturnDataEq u v) (x : Cell) (hx : returnMask u v x) :
    (parity (lapIter u Parity.blank x) = 0 →
      ((List.range (v - u)).map (fun k => visitCount (lapIter (u + k) Parity.blank) x)).sum % 4 = 1) ∧
    (parity (lapIter u Parity.blank x) = 1 →
      ((List.range (v - u)).map (fun k => visitCount (lapIter (u + k) Parity.blank) x)).sum % 4 = 3) := by
  have hsum := symbol_after_laps u x (v - u)
  rw [Nat.add_sub_of_le huv, field_eq_toggle u v hu hv h, toggleOn_of _ hx] at hsum
  have table : ∀ a s : Symbol, flip0 a = a + s → (parity a = 0 → s.val = 1) ∧ (parity a = 1 → s.val = 3) := by
    decide
  exact table _ _ hsum

/-- Step (c2): a first-contact cell has the same symbol at u + ρ as at u (`zero_below`). -/
private theorem symbol_at_contact (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v ρ) (y : Cell) (hy : SinglePass u v ρ y) :
    lapIter (u + ρ) Parity.blank y = lapIter u Parity.blank y := by
  rw [symbol_after_laps u y ρ,
    sum_range_eq_zero (fun k => visitCount (lapIter (u + k) Parity.blank) y) ρ
      (fun k hk => zero_below u v ρ hu hv h hρ k hk y hy.1),
    add_increment_zero]

/-- Step (c2): the residue of the later visits, read off the parity at u, with the laps u, …, u + ρ removed. -/
private theorem later_visits_mod_four_of_parity (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (y : Cell) (hy : SinglePass u v ρ y) :
    (parity (lapIter u Parity.blank y) = 0 →
      ((List.range (v - (u + ρ + 1))).map
          (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum % 4 = 0) ∧
    (parity (lapIter u Parity.blank y) = 1 →
      ((List.range (v - (u + ρ + 1))).map
          (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum % 4 = 2) := by
  have hlt : u + ρ < v := firstSinglePass_lt u v ρ hu hv huv h hρ
  have htot := mask_total_increment u v hu hv (Nat.le_of_lt huv) h y hy.1
  have e : v - u = ρ + (1 + (v - (u + ρ + 1))) := by omega
  have s1 := sum_range_split (fun m => visitCount (lapIter m Parity.blank) y) u ρ (1 + (v - (u + ρ + 1)))
  have s2 := sum_range_split (fun m => visitCount (lapIter m Parity.blank) y) (u + ρ) 1 (v - (u + ρ + 1))
  have z := sum_range_eq_zero (fun k => visitCount (lapIter (u + k) Parity.blank) y) ρ
    (fun k hk => zero_below u v ρ hu hv h hρ k hk y hy.1)
  have one : ((List.range 1).map (fun k => visitCount (lapIter (u + ρ + k) Parity.blank) y)).sum = 1 := by
    rw [sum_range_one, Nat.add_zero]
    exact hy.2
  rw [e, s1, s2, z, one] at htot
  constructor
  · intro hp
    have t := htot.1 hp
    omega
  · intro hp
    have t := htot.2 hp
    omega

/-- Step (c3): a half-edge with δ = 1 lies on the origin curve of some lap strictly between u + ρ and v. -/
private theorem support_side_later_lap (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    ∃ m, ρ < m ∧ m < v - u ∧ OnGamma (lapIter (u + m) Parity.blank) q := by
  have hlap : ∃ m, m < v - u ∧ OnGamma (lapIter (u + m) Parity.blank) q := by
    apply Classical.byContradiction
    intro hno
    have hoff : ∀ m, m < v - u → ¬ OnGamma (lapIter (u + m) Parity.blank) q :=
      fun m hm hg => hno ⟨m, hm, hg⟩
    have hc := historyParity_blank_const_off_gamma u (v - u) q hoff
    rw [Nat.add_sub_of_le (Nat.le_of_lt huv)] at hc
    have hz : labelDifference u v q = 0 := by
      show historyParity Parity.blank blank_blockAligned u q + historyParity Parity.blank blank_blockAligned v q = 0
      rw [hc]
      exact parity_double _
    rw [hq] at hz
    exact parity_one_ne_zero hz
  obtain ⟨m, hm, hg⟩ := hlap
  rcases Nat.lt_or_ge ρ m with hlt | hge
  · exact ⟨m, hlt, hm, hg⟩
  · exfalso
    have hz := labelDifference_zero_on_gamma u v ρ hu hv h hρ m hge q hg
    rw [hq] at hz
    exact parity_one_ne_zero hz

/-- Step (g): a lap entering a cell with an odd symbol passes it at most once (`stageH1`, the definition of `H1`). -/
private theorem visitCount_le_one_of_odd (m : Nat) (x : Cell) (hodd : parity (lapIter m Parity.blank x) = 1) :
    visitCount (lapIter m Parity.blank) x ≤ 1 := by
  have h2 := visitCount_le_two (lapIter m Parity.blank) x
  have hne : visitCount (lapIter m Parity.blank) x ≠ 2 := by
    intro e
    have hev : parity (lapIter m Parity.blank x) = 0 := stageH1 Parity.blank blank_blockAligned m x e
    rw [hodd] at hev
    exact parity_one_ne_zero hev
  omega

/-- Step (g): a singly passed cell left unexchanged by the lap r has an even symbol at r and an odd one at r + 1. -/
private theorem odd_after_unexchanged_single (r : Nat) (y : Cell) (hc : visitCount (lapIter r Parity.blank) y = 1)
    (hne : ¬ Exchanged (lapIter r Parity.blank) y) : parity (lapIter (r + 1) Parity.blank y) = 1 := by
  have he : parity (lapIter r Parity.blank y) = 0 := by
    rcases parity_cases (parity (lapIter r Parity.blank y)) with e | e
    · exact e
    · exact absurd ((exchanged_single_iff _ y hc).mpr e) hne
  rw [symbol_succ, parity_add, he, hc, parity_increment_one, parity_zero_add]

/-- **A first-contact cell is visited again strictly between u + ρ and v.** For odd return indices `u < v` of the
blank start with equal return data and least single-pass offset ρ, every prescribed cell `y` of the return mask passed
exactly once by the lap at u + ρ is passed at least once more by the laps u + ρ + 1, …, v − 1: the sum of its visit
counts over those laps is positive. -/
theorem firstContact_later_visits_pos (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (y : Cell) (hy : SinglePass u v ρ y) :
    0 < ((List.range (v - (u + ρ + 1))).map
          (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum := by
  -- (c3) a support side of this y, and a later lap whose origin curve carries it
  obtain ⟨b, hb⟩ := PlateauLowerRowSeparation.singlePass_support_side u v ρ y hy
  obtain ⟨m, hρm, hm, hg⟩ := support_side_later_lap u v ρ hu hv huv h hρ ⟨y, b⟩ hb
  -- that lap passes y, at the offset m − (ρ + 1) of the sum
  have hpos : 0 < visitCount (lapIter (u + ρ + 1 + (m - (ρ + 1))) Parity.blank) y := by
    have e : u + ρ + 1 + (m - (ρ + 1)) = u + m := by omega
    rw [e]
    apply Nat.pos_of_ne_zero
    intro hz
    exact (visitCount_zero_iff (lapIter (u + m) Parity.blank) y).mp hz b hg
  have hle := term_le_sum_range (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)
    (v - (u + ρ + 1)) (m - (ρ + 1)) (by omega)
  exact Nat.lt_of_lt_of_le hpos hle

/-- **The later visits of a first-contact cell modulo 4.** For odd return indices `u < v` of the blank start with
equal return data and least single-pass offset ρ, and every prescribed cell `y` of the return mask passed exactly once
by the lap at u + ρ, the sum of its visit counts over the laps u + ρ + 1, …, v − 1 is 2 modulo 4 if that lap at u + ρ
exchanges `y`, and 0 modulo 4 if it does not. -/
theorem firstContact_later_visits_mod_four (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (y : Cell) (hy : SinglePass u v ρ y) :
    (Exchanged (lapIter (u + ρ) Parity.blank) y →
      ((List.range (v - (u + ρ + 1))).map
          (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum % 4 = 2) ∧
    (¬ Exchanged (lapIter (u + ρ) Parity.blank) y →
      ((List.range (v - (u + ρ + 1))).map
          (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum % 4 = 0) := by
  -- (c2) the symbol at u + ρ is the symbol at u, and the residue read off its parity
  have hsame := symbol_at_contact u v ρ hu hv h hρ y hy
  have hres := later_visits_mod_four_of_parity u v ρ hu hv huv h hρ y hy
  -- the exchange by the lap u + ρ, read off the parity of the symbol (`exchanged_single_iff`)
  have hex := exchanged_single_iff (lapIter (u + ρ) Parity.blank) y hy.2
  rw [hsame] at hex
  constructor
  · intro hx
    exact hres.2 (hex.mp hx)
  · intro hnx
    apply hres.1
    rcases parity_cases (parity (lapIter u Parity.blank y)) with e | e
    · exact e
    · exact absurd (hex.mpr e) hnx

/-- **An unexchanged first-contact cell needs at least four further visits.** Under the hypotheses of the two previous
theorems, if the lap at u + ρ does not exchange the prescribed cell `y`, the sum of its visit counts over the laps
u + ρ + 1, …, v − 1, counted with multiplicity, is at least 4. -/
theorem firstContact_four_le_later_visits_of_not_exchanged (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (y : Cell) (hy : SinglePass u v ρ y)
    (hne : ¬ Exchanged (lapIter (u + ρ) Parity.blank) y) :
    4 ≤ ((List.range (v - (u + ρ + 1))).map
          (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum := by
  -- (c4) positive and 0 modulo 4
  have hpos := firstContact_later_visits_pos u v ρ hu hv huv h hρ y hy
  have hmod := (firstContact_later_visits_mod_four u v ρ hu hv huv h hρ y hy).2 hne
  omega

/-- **At v = u + ρ + 3 every first-contact cell is exchanged by the lap u + ρ.** For odd return indices `u < v` of the
blank start with equal return data, least single-pass offset ρ and `v = u + ρ + 3`, the lap at u + ρ exchanges every
prescribed cell `y` of the return mask that it passes exactly once: otherwise the two remaining laps would have to
pass `y` at least four times, while the first of them enters `y` with an odd symbol and passes it at most once. -/
theorem firstContact_exchanged_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (y : Cell)
    (hy : SinglePass u v ρ y) : Exchanged (lapIter (u + ρ) Parity.blank) y := by
  apply Classical.byContradiction
  intro hne
  -- (c4) at least four later visits
  have h4 := firstContact_four_le_later_visits_of_not_exchanged u v ρ hu hv huv h hρ y hy hne
  -- (g) two remaining laps: the first enters with an odd symbol and passes y at most once
  have e : v - (u + ρ + 1) = 2 := by omega
  rw [e, sum_range_two, Nat.add_zero] at h4
  have p1 := odd_after_unexchanged_single (u + ρ) y hy.2 hne
  have b1 := visitCount_le_one_of_odd (u + ρ + 1) y p1
  have b2 := visitCount_le_two (lapIter (u + ρ + 1 + 1) Parity.blank) y
  omega

/-- **At v = u + ρ + 4 an unexchanged first-contact cell has the later counts 1, 2, 1.** For odd return indices
`u < v` of the blank start with equal return data, least single-pass offset ρ and `v = u + ρ + 4`, if the lap at
u + ρ does not exchange the prescribed cell `y` of the return mask that it passes exactly once, then the laps at
u + ρ + 1, u + ρ + 2 and u + ρ + 3 pass `y` exactly 1, 2 and 1 times. This is a necessary local condition; it does not
say that such a cell exists. -/
theorem firstContact_later_counts_of_gap_four_of_not_exchanged (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 4) (y : Cell)
    (hy : SinglePass u v ρ y) (hne : ¬ Exchanged (lapIter (u + ρ) Parity.blank) y) :
    visitCount (lapIter (u + ρ + 1) Parity.blank) y = 1 ∧
      visitCount (lapIter (u + ρ + 2) Parity.blank) y = 2 ∧
      visitCount (lapIter (u + ρ + 3) Parity.blank) y = 1 := by
  -- (c4) and (c2): at least four later visits, 0 modulo 4
  have h4 := firstContact_four_le_later_visits_of_not_exchanged u v ρ hu hv huv h hρ y hy hne
  have hmod := (firstContact_later_visits_mod_four u v ρ hu hv huv h hρ y hy).2 hne
  -- three remaining laps
  have e : v - (u + ρ + 1) = 3 := by omega
  rw [e, sum_range_three, Nat.add_zero] at h4 hmod
  -- (g) the lap u + ρ + 1 enters with an odd symbol
  have p1 := odd_after_unexchanged_single (u + ρ) y hy.2 hne
  have b1 := visitCount_le_one_of_odd (u + ρ + 1) y p1
  have b3 := visitCount_le_two (lapIter (u + ρ + 1 + 2) Parity.blank) y
  -- if the first count were zero, the second lap would still enter odd
  have f0 : visitCount (lapIter (u + ρ + 1) Parity.blank) y = 0 →
      visitCount (lapIter (u + ρ + 1 + 1) Parity.blank) y ≤ 1 := by
    intro z
    apply visitCount_le_one_of_odd
    rw [symbol_succ, z, add_increment_zero]
    exact p1
  -- if the first two counts were one each, the third lap would enter odd
  have f1 : visitCount (lapIter (u + ρ + 1) Parity.blank) y = 1 →
      visitCount (lapIter (u + ρ + 1 + 1) Parity.blank) y = 1 →
      visitCount (lapIter (u + ρ + 1 + 2) Parity.blank) y ≤ 1 := by
    intro z1 z2
    apply visitCount_le_one_of_odd
    have e2 : u + ρ + 1 + 2 = u + ρ + 1 + 1 + 1 := by omega
    rw [e2, symbol_succ, z2, parity_add, symbol_succ, z1, parity_add, p1, parity_increment_one, parity_double,
      parity_zero_add]
  have e2 : u + ρ + 2 = u + ρ + 1 + 1 := by omega
  have e3 : u + ρ + 3 = u + ρ + 1 + 2 := by omega
  rw [e2, e3]
  rcases visitCount_cases (lapIter (u + ρ + 1) Parity.blank) y with z1 | z1 | z1
  · have t := f0 z1
    omega
  · rcases visitCount_cases (lapIter (u + ρ + 1 + 1) Parity.blank) y with z2 | z2 | z2
    · omega
    · have t := f1 z1 z2
      omega
    · refine ⟨z1, z2, ?_⟩
      omega
  · omega

#print axioms firstContact_later_visits_pos
#print axioms firstContact_later_visits_mod_four
#print axioms firstContact_four_le_later_visits_of_not_exchanged
#print axioms firstContact_exchanged_of_gap_three
#print axioms firstContact_later_counts_of_gap_four_of_not_exchanged

end TurmiteLean.Highways.PlateauFirstContactVisitCount
