import TurmiteLean.Highways.PlateauMaskVisitClassification.SupportSide

/-!
# The visit counts of every mask cell on the last three laps at the shortest strict gap: four rows read off the symbol parity and one history bit at the return `u`, the exact total over [u, v), and first contact (new module)

New in the M2 milestone of 2026-12-13 on the complete shortest-gap visit-count classification for every mask cell. It
formalises targets B, C and D of the commission of this milestone, a classification that the commission calls "a
proposed deduction" and asks to check step by step; it follows the commission's suggested route with one change of order
(the exclusion of the carriages (r, r + 2) of q′ is part of step (6), before the totals of steps (7) and (8)), and until
this module the classification was not kernel-checked (the inherited theorems named below were). This module changes no
existing module, definition or theorem statement. It imports
`TurmiteLean.Highways.PlateauMaskVisitClassification.SupportSide` only; every other declaration it uses is reached
through that import.

**Setting.** As in the sibling module `SupportSide`: t(i) is
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`, the time of the return `i` of the actual walk
`W Parity.blank`; σ_m is `lapIter m Parity.blank`, the stage field at `m`; T_m is `tiling (lapIter m Parity.blank)`;
Γ_m is the origin curve of σ_m, the curve component of the axis edge in T_m (`OnGamma (lapIter m Parity.blank)`);
h_m(p) is `historyParity Parity.blank blank_blockAligned m p`, by its definition the `Fin 2` value of
`(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport m)).counters p % 2`, the parity of the
actual crossing counter of the half-edge `p` at the return time t(m); δ is `labelDifference u v` (δ p = h_u(p) +
h_v(p) in `Fin 2`) and M is `returnMask u v`. The lap `m` CARRIES the half-edge `p` when
`OnGamma (lapIter m Parity.blank) p`; ind_m(p) is `gammaIndicator (lapIter m Parity.blank) p` (1 or 0, in `Nat`) and
g_m(p) is `gammaParity (lapIter m Parity.blank) p` (1 or 0, in `Fin 2`). n_m(x) is
`visitCount (lapIter m Parity.blank) x`, by its definition ind_m of the entry half-edge
⟨x, (entryPair (oddColour x)).1⟩ plus ind_m of the entry half-edge ⟨x, (entryPair (oddColour x)).2⟩, a natural
number 0, 1 or 2. The entry sides depend on the colour of `x` only, so this sum is the visit count at every lap, also
where the tile of `x` switches; the half-edges followed from lap to lap below are these two FIXED lattice half-edges,
never their mates in a later tiling, and "mate" means the mate in T_u. r is u + ρ, written out and never defined; the
last three laps of [u, v) are r, r + 1 and r + 2. p is `parity (lapIter u Parity.blank x)` and b is h_u(⟨x, s⟩) at a
supporting side `s` (δ ⟨x, s⟩ = 1), both in `Fin 2`; the history bit b is an absolute label and need not equal δ.

**What is proved.** Under the common hypotheses `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`,
`FirstSinglePass u v ρ` and `v = u + ρ + 3`:
* `returnMask_visit_classification_of_gap_three` (B): for every cell `x` with `returnMask u v x`, n_{u+k}(x) = 0 for
  every k < ρ, and for EVERY side `s` of `x` with δ ⟨x, s⟩ = 1 the four equivalences
  (p = 0 ∧ b = 0) ↔ (n_r(x), n_{r+1}(x), n_{r+2}(x)) = (0, 0, 1), (p = 0 ∧ b = 1) ↔ (0, 1, 0),
  (p = 1 ∧ b = 0) ↔ (0, 1, 2) and (p = 1 ∧ b = 1) ↔ (1, 2, 0) hold together, each triple written as a conjunction
  of three `Nat` equalities.
* `returnMask_visit_total_of_gap_three` (C): for every cell `x` with `returnMask u v x`, the sum of n_{u+k}(x) over
  `List.range (v - u)` is 1 + 2 · p.val.
* `singlePass_iff_odd_symbol_and_support_history_one_of_gap_three` (D): for every cell `x`, `SinglePass u v ρ x`
  (`x` in M and n_r(x) = 1) holds exactly when p = 1 and some side `s` of `x` has δ ⟨x, s⟩ = 1 and h_u(⟨x, s⟩) = 1.

**Hypotheses.** B and C: the common ones in that order, the cell `x` and `returnMask u v x`; D: the common ones and
the cell `x`, with no mask premise (its reverse direction recovers mask membership from the supporting side by A1).
There is no top-right, first-contact-at-x, exchange, last-visit, carrying-lap, terminality, reachability or
slide-outcome hypothesis (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation) and no bound or parity of ρ
beyond `FirstSinglePass u v ρ`: that r is even is DERIVED. The supporting side of B is bound universally in its
conclusion, with the support hypothesis as the condition for reading its bit; A1 supplies such a side at every mask
cell, so together they give an exhaustive and mutually exclusive classification without the caller choosing a side, a
parity or a contact. Every fixed hypothesis is used.

**How (the commission's route, step by step).**
(1) r is even: `lap_r_even` (u and v = u + ρ + 3 are odd); so `natParity` is 0 at r, 1 at r + 1 and 0 at r + 2
(`natParity_eq_zero_of_even_index`, `natParity_eq_one_of_odd_index`).
(2) The two fixed entry half-edges: `entry_sides_split` (`entry_sides_of_changeMask`) names q, the entry side of `x`
with δ = 1, and q′, the other entry side, with δ = 0, in either order of the entry pair; `entry_counts`:
n_m(x) = ind_m(⟨x, q⟩) + ind_m(⟨x, q′⟩) at every lap m (the definition of `visitCount`), so a lap that carries both
entry half-edges counts 2.
(3) The zero prefix: `zero_below` gives n_{u+k}(x) = 0 for every k < ρ (the first conjunct of B), so no lap
u, …, r − 1 carries a side of `x` (`visitCount_zero_iff`).
(4) The label of a fixed half-edge: `history_label_succ`, h_{m+1}(p) = h_m(p) + g_m(p) (`stageCertificate_succ_τ`
and `stageCertificate_eq_history`); off Γ the label is constant (`historyParity_blank_const_off_gamma`); and
`history_label_on_gamma`: a half-edge carried by the lap m has the label `natParity m` at the return m
(`Certificate.gamma_label` of the stage certificate at m, whose origin label is `originIter m 0`, and
`originIter_eq`).
(5) q: `support_profile`. `labelDifference_zero_on_gamma` at the offsets m ≤ ρ excludes the laps u, …, r;
`onGamma_succ_xor_succ_succ` (δ q = 1) leaves exactly one of r + 1 and r + 2; by (4) the label of q at the return
r + 1 is h_u(q), so a carriage by r + 1 forces h_u(q) = `natParity (u + ρ + 1)` = 1, and a carriage by r + 2 alone
forces h_u(q) = `natParity (u + ρ + 2)` = 0. The indicators of q on r, r + 1, r + 2 are (0, 1, 0) for h_u(q) = 1
and (0, 0, 1) for h_u(q) = 0.
(6) q′: `other_side_profile`. By (3) and (4) the label of q′ is h_u(q′) at the return r, and three one-lap updates
give δ q′ = g_r + g_{r+1} + g_{r+2} (of q′, in `Fin 2`), which is 0; a carriage by r, r + 1 or r + 2 reads the label
`natParity` 0, 1 or 0 there (4); the table `other_side_table` leaves no carriage, the carriages (r, r + 1) with
h_u(q′) = 0, or the carriages (r + 1, r + 2) with h_u(q′) = 1, and excludes (r, r + 2): the first carriage flips the
label, the lap between preserves it, and the second carriage would read it at an index of the same parity.
(7) The one-or-three total: `mask_visit_total_eq_last_three` (the zero prefix and v − u = ρ + 3, with the list sums
`sum_range_succ` and `sum_range_eq_zero`) and `visit_total_one_or_three`: the sum over [u, v) is
n_r(x) + n_{r+1}(x) + n_{r+2}(x) = 1 + (0 or 2).
(8) The residue and the exact total: `mask_total_increment` (`symbol_after_laps`, `field_eq_toggle`, `toggleOn_of`
and a table of `flip0` over the sixteen pairs of symbols): the summed counts are 1 modulo 4 for p = 0 and 3 modulo 4
for p = 1. `mask_visit_total_exact`: with (7), the sum is 1 + 2 · p.val. This is C.
(9) The value of h_u(q′): `cell_equation_entry`, the cell equation of the stage certificate at u read as actual
labels: p = h_u(q) + h_u(q′) in `Fin 2`, in either order of the entry pair.
(10) The rows at q: `rows_of_entry_sides` combines (2), (5), (6), (8) and (9). For p = 0 the total 1 leaves q′
uncarried, and q gives (0, 0, 1) or (0, 1, 0) by h_u(q). For p = 1 the total 3 forces two carriages of q′, and
h_u(q′) = 1 + h_u(q) chooses (r + 1, r + 2), the row (0, 1, 2), when h_u(q) = 0, and (r, r + 1), the row (1, 2, 0),
when h_u(q) = 1; the other combinations contradict (9). `rows_iff` turns the four implications into the four
equivalences (the four count triples are pairwise different).
(11) Any supporting side: B reads b at an arbitrary supporting side `s`; `support_sides_history_eq_of_gap_three`
(A3) gives h_u(⟨x, s⟩) = h_u(⟨x, q⟩), so the four rows hold at every supporting side, the mate of q in T_u included.
(12) D. (→) A1 gives a supporting side `s`, and the three rows of B at `s` other than (p, b) = (1, 1) give
n_r(x) = 0, against n_r(x) = 1. (←) A1 gives `returnMask u v x` from the supporting side, and the row (1, 1) of B
gives n_r(x) = 1.
Where things are read: the symbol of x in the stage field at u, and in step (8) also in the stage fields at the later
laps up to v (the one-lap update `symbol_succ` inside `symbol_after_laps`, and the field at v through
`field_eq_toggle`); the visit counts at the laps u + k (k < ρ), r, r + 1 and r + 2, and over the laps u, …, v − 1 in the
total; the indicators at the laps u + m (m ≤ ρ), r, r + 1 and r + 2; the history labels at the returns u, r, r + 1,
r + 2 and v = r + 3. No lap, field, symbol, visit count, counter, label, walk, footprint, tiling, curve or return time
is evaluated at a concrete index: the indices are the variables u, v, ρ, i, m, k and n and offsets added to them, and
the tables range over `Fin 2`, `Fin 4` and the count values 0, 1 and 2.

**Inherited, not reproved.** `returnMask_iff_exists_support_side_of_gap_three` and
`support_sides_history_eq_of_gap_three` (the sibling module `SupportSide`); `zero_below`
(`PlateauFirstContact.StoppedShadow`); `SinglePass` and `FirstSinglePass` (`PlateauFirstContact.Contact`);
`labelDifference_zero_on_gamma`, `historyParity_blank_const_off_gamma` and `parity_one_ne_zero`
(`PlateauFirstContact.Bounds`); `labelDifference`, `returnMask` and `field_eq_toggle` (`PlateauSeparation.Shadow`);
`entry_sides_of_changeMask` (`Parity.PairChangeConstraints`); `changeMask` (`Parity.AdmissibleChange`); `toggleOn`,
`toggleOn_of` and `flip0` (`Parity.ComponentToggle`); `Certificate` with its field `cell_equation`
(`Parity.Certificate`); `Certificate.gamma_label` and `parity_add_zero` (`Parity.Propagation`);
`stageCertificate_succ_τ` (`Parity.ContactParity`); `stageCertificate_eq_history` (`Parity.History`);
`historyParity` (`Parity.DecisionDomains`); `blank`, `blank_blockAligned`, `stageCertificate` and `lapIter_succ'`
(`Parity.Returns`); `BlankReturnDataEq` (`Parity.ReturnDataBridge`); `lapIter`, `originIter`, `originIter_eq` and
`natParity` (`Parity.Transport`); `OnGamma`, `gammaIndicator`, `gammaParity`, `visitCount`, `lapSymbols`,
`gammaIndicator_of`, `gammaIndicator_of_not`, `gammaParity_of`, `gammaParity_of_not` and `visitCount_zero_iff`
(`Parity.Lap`); `Symbol`, `Parity`, `parity`, `increment`, `entryPair`, `add_increment_zero`, `parity_cases` and
`parity_add_comm` (`Parity.Symbols`); `oddColour` (`TruchetTiles`); `Cell` and `LatticeHalfEdge` (`Lattice`); `Side`
(`Matching`); and, from Lean's core library, among others `List.range_succ`, `List.range_zero`, `List.map_append`,
`List.map_cons`, `List.map_nil`, `List.sum_append`, `List.sum_cons`, `List.sum_nil`, `Fin.ext`, `Fin.val_add`,
`congrFun`, `congrArg`, `Nat.add_assoc`, `Nat.add_comm`, `Nat.add_zero`, `Nat.zero_add`, `Nat.add_sub_of_le` and
`Classical.byContradiction`, with the tactics `omega` for the arithmetic on indices and counts and `decide` for the
tables and for closed equalities of parities and of the counts 0, 1 and 2.

**Proved again, privately.** From `TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs` (frozen; its
helpers are private and cannot be reached from another module): `history_label_succ` (its line 102),
`onGamma_succ_xor_succ_succ` (its lines 115 to 151), `symbol_succ` (line 200), `symbol_add_assoc_table` (line 217)
and `increment_add_increment` (line 222), each with statement and proof unchanged. From
`TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount` (frozen, not imported here): `sum_range_succ` (its
line 122), `sum_range_eq_zero` (line 163) and `mask_total_increment` (line 210), each with statement and proof
unchanged, and `symbol_after_laps` (line 198) with its statement unchanged and, in its proof, its helpers
`increment_add` and `symbol_add_assoc` replaced by `increment_add_increment` and `symbol_add_assoc_table` above. The
other eighteen private helpers of this module are new.

**Generated constants.** The bodies of the three public theorems call no `omega`, so that no generated
auxiliary theorem is public: D closes its three excluded rows with `Nat.zero_ne_one`. The `omega` calls of the private
helpers add private auxiliary theorems (last name component `_proof_i_j`), which an inventory by defining module lists.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists, nor that a mask cell exists; it does not assert that any of the four rows
occurs at some cell, or that all four occur.

**Still open, and outside this module.** Whether the hypotheses force the index of the last visiting lap of the
top-right cell to be even (P3) is not addressed. A fresh forcing or existence audit, longer gaps, base anchors and
terminal reachability are deferred.
-/

namespace TurmiteLean.Highways.PlateauMaskVisitClassification
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Proved again (`SupportArcs.lean` line 102, unchanged): the one-lap update of the actual label. -/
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

/-- Proved again (`SupportArcs.lean` lines 115 to 151, unchanged): δ q = 1 puts q on exactly one of Γ_{r+1}, Γ_{r+2}. -/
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

/-- Index arithmetic: r = u + ρ is even, since u and v = u + ρ + 3 are odd. -/
private theorem lap_r_even (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (hgap : v = u + ρ + 3) :
    (u + ρ) % 2 = 0 := by
  omega

/-- A parity table: 0 + a = a. -/
private theorem zero_add_parity_table (a : Parity) : 0 + a = a := by
  revert a
  decide

/-- Index arithmetic: the parity of an odd lap index is 1. -/
private theorem natParity_eq_one_of_odd_index (n : Nat) (hn : n % 2 = 1) : natParity n = 1 :=
  Fin.ext hn

/-- Index arithmetic: the parity of an even lap index is 0. -/
private theorem natParity_eq_zero_of_even_index (n : Nat) (hn : n % 2 = 0) : natParity n = 0 :=
  Fin.ext hn

/-- A half-edge on Γ_m carries the label `natParity m` at the return m (`gamma_label`, `originIter_eq`). -/
private theorem history_label_on_gamma (m : Nat) (p : LatticeHalfEdge)
    (hg : OnGamma (lapIter m Parity.blank) p) :
    historyParity Parity.blank blank_blockAligned m p = natParity m := by
  have h0 : (stageCertificate Parity.blank blank_blockAligned m).τ p =
      historyParity Parity.blank blank_blockAligned m p :=
    stageCertificate_eq_history Parity.blank blank_blockAligned m p
  rw [← h0, (stageCertificate Parity.blank blank_blockAligned m).gamma_label hg, originIter_eq]
  exact zero_add_parity_table (natParity m)

/-- The half-edge q with δ q = 1: no lap u, …, r carries it; r + 1 carries it iff h_u(q) = 1, r + 2 iff h_u(q) = 0. -/
private theorem support_profile (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    (∀ m, m ≤ ρ → gammaIndicator (lapIter (u + m) Parity.blank) q = 0) ∧
      (historyParity Parity.blank blank_blockAligned u q = 1 →
        gammaIndicator (lapIter (u + ρ + 1) Parity.blank) q = 1 ∧
          gammaIndicator (lapIter (u + ρ + 2) Parity.blank) q = 0) ∧
      (historyParity Parity.blank blank_blockAligned u q = 0 →
        gammaIndicator (lapIter (u + ρ + 1) Parity.blank) q = 0 ∧
          gammaIndicator (lapIter (u + ρ + 2) Parity.blank) q = 1) := by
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
  refine ⟨fun m hm => gammaIndicator_of_not _ _ (hoff m (Nat.lt_succ_of_le hm)), ?_⟩
  rcases onGamma_succ_xor_succ_succ u v ρ hu hv h hρ hgap q hq with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
  · -- carried by the lap u + ρ + 1: its label at that return is natParity (u + ρ + 1) = 1
    have l₁ := history_label_on_gamma (u + ρ + 1) q g₁
    rw [hc, natParity_eq_one_of_odd_index (u + ρ + 1) (by omega)] at l₁
    exact ⟨fun _ => ⟨gammaIndicator_of _ _ g₁, gammaIndicator_of_not _ _ g₂⟩,
      fun h0 => absurd (l₁.symm.trans h0) parity_one_ne_zero⟩
  · -- carried by the lap u + ρ + 2 only: its label at that return is natParity (u + ρ + 2) = 0
    have l₂ := history_label_on_gamma (u + ρ + 2) q g₂
    have s₁ := history_label_succ (u + ρ + 1) q
    have e₂ : u + ρ + 1 + 1 = u + ρ + 2 := by omega
    rw [e₂, gammaParity_of_not _ _ g₁, parity_add_zero, hc] at s₁
    rw [s₁, natParity_eq_zero_of_even_index (u + ρ + 2) (by omega)] at l₂
    exact ⟨fun h1 => absurd (h1.symm.trans l₂) parity_one_ne_zero,
      fun _ => ⟨gammaIndicator_of_not _ _ g₁, gammaIndicator_of _ _ g₂⟩⟩

/-- A Γ-indicator read off the parity indicator (`gammaIndicator_of`, `gammaParity_of` and their negations). -/
private theorem gammaIndicator_of_gammaParity (σ : SymbolField) (p : LatticeHalfEdge) :
    (gammaParity σ p = 0 → gammaIndicator σ p = 0) ∧ (gammaParity σ p = 1 → gammaIndicator σ p = 1) := by
  by_cases hg : OnGamma σ p
  · rw [gammaParity_of σ p hg, gammaIndicator_of σ p hg]
    exact ⟨fun e => absurd e parity_one_ne_zero, fun _ => rfl⟩
  · rw [gammaParity_of_not σ p hg, gammaIndicator_of_not σ p hg]
    exact ⟨fun _ => rfl, fun e => absurd e.symm parity_one_ne_zero⟩

/-- Γ-membership read off a parity indicator equal to 1. -/
private theorem onGamma_of_gammaParity_eq_one (σ : SymbolField) (p : LatticeHalfEdge)
    (h : gammaParity σ p = 1) : OnGamma σ p := by
  apply Classical.byContradiction
  intro hg
  rw [gammaParity_of_not σ p hg] at h
  exact parity_one_ne_zero h.symm

/-- Step (6), a table over four parities: no carriage, (r, r + 1) with label 0, or (r + 1, r + 2) with label 1. -/
private theorem other_side_table (b g₀ g₁ g₂ : Parity) (hδ : b + (b + g₀ + g₁ + g₂) = 0)
    (h₀ : g₀ = 1 → b = 0) (h₁ : g₁ = 1 → b + g₀ = 1) (h₂ : g₂ = 1 → b + g₀ + g₁ = 0) :
    (g₀ = 0 ∧ g₁ = 0 ∧ g₂ = 0) ∨ (g₀ = 1 ∧ g₁ = 1 ∧ g₂ = 0 ∧ b = 0) ∨
      (g₀ = 0 ∧ g₁ = 1 ∧ g₂ = 1 ∧ b = 1) := by
  revert hδ h₀ h₁ h₂
  rcases parity_cases b with e | e <;> subst e <;>
    rcases parity_cases g₀ with e | e <;> subst e <;>
    rcases parity_cases g₁ with e | e <;> subst e <;>
    rcases parity_cases g₂ with e | e <;> subst e <;>
    decide

/-- Step (6): q′ (δ = 0) is carried by no last lap, by r and r + 1 (h_u = 0), or by r + 1 and r + 2 (h_u = 1). -/
private theorem other_side_profile (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell)
    (hx : returnMask u v x) (q' : Side) (hq' : labelDifference u v ⟨x, q'⟩ = 0) :
    (gammaIndicator (lapIter (u + ρ) Parity.blank) ⟨x, q'⟩ = 0 ∧
        gammaIndicator (lapIter (u + ρ + 1) Parity.blank) ⟨x, q'⟩ = 0 ∧
        gammaIndicator (lapIter (u + ρ + 2) Parity.blank) ⟨x, q'⟩ = 0) ∨
      (gammaIndicator (lapIter (u + ρ) Parity.blank) ⟨x, q'⟩ = 1 ∧
        gammaIndicator (lapIter (u + ρ + 1) Parity.blank) ⟨x, q'⟩ = 1 ∧
        gammaIndicator (lapIter (u + ρ + 2) Parity.blank) ⟨x, q'⟩ = 0 ∧
        historyParity Parity.blank blank_blockAligned u ⟨x, q'⟩ = 0) ∨
      (gammaIndicator (lapIter (u + ρ) Parity.blank) ⟨x, q'⟩ = 0 ∧
        gammaIndicator (lapIter (u + ρ + 1) Parity.blank) ⟨x, q'⟩ = 1 ∧
        gammaIndicator (lapIter (u + ρ + 2) Parity.blank) ⟨x, q'⟩ = 1 ∧
        historyParity Parity.blank blank_blockAligned u ⟨x, q'⟩ = 1) := by
  -- the zero prefix (`zero_below`): the laps u, …, u + ρ − 1 do not carry ⟨x, q'⟩
  have hoff : ∀ m, m < ρ → ¬ OnGamma (lapIter (u + m) Parity.blank) ⟨x, q'⟩ :=
    fun m hm => (visitCount_zero_iff (lapIter (u + m) Parity.blank) x).mp
      (zero_below u v ρ hu hv h hρ m hm x hx) q'
  have hr := lap_r_even u v ρ hu hv hgap
  -- the label of q′: constant up to the return u + ρ, then three one-lap updates
  have c₀ := historyParity_blank_const_off_gamma u ρ ⟨x, q'⟩ hoff
  have s₀ := history_label_succ (u + ρ) ⟨x, q'⟩
  have s₁ := history_label_succ (u + ρ + 1) ⟨x, q'⟩
  have s₂ := history_label_succ (u + ρ + 1 + 1) ⟨x, q'⟩
  have ev : v = u + ρ + 1 + 1 + 1 := by omega
  have e₂ : u + ρ + 2 = u + ρ + 1 + 1 := by omega
  -- δ q′ = 0
  have hδ : historyParity Parity.blank blank_blockAligned u ⟨x, q'⟩ +
      (historyParity Parity.blank blank_blockAligned u ⟨x, q'⟩ +
        gammaParity (lapIter (u + ρ) Parity.blank) ⟨x, q'⟩ +
        gammaParity (lapIter (u + ρ + 1) Parity.blank) ⟨x, q'⟩ +
        gammaParity (lapIter (u + ρ + 1 + 1) Parity.blank) ⟨x, q'⟩) = 0 := by
    have d : historyParity Parity.blank blank_blockAligned u ⟨x, q'⟩ +
        historyParity Parity.blank blank_blockAligned v ⟨x, q'⟩ = 0 := hq'
    rw [ev, s₂, s₁, s₀, c₀] at d
    exact d
  -- a carrying lap m reads the label natParity m
  have k₀ : gammaParity (lapIter (u + ρ) Parity.blank) ⟨x, q'⟩ = 1 →
      historyParity Parity.blank blank_blockAligned u ⟨x, q'⟩ = 0 := by
    intro g
    have l := history_label_on_gamma (u + ρ) ⟨x, q'⟩ (onGamma_of_gammaParity_eq_one _ _ g)
    rw [c₀, natParity_eq_zero_of_even_index (u + ρ) hr] at l
    exact l
  have k₁ : gammaParity (lapIter (u + ρ + 1) Parity.blank) ⟨x, q'⟩ = 1 →
      historyParity Parity.blank blank_blockAligned u ⟨x, q'⟩ +
        gammaParity (lapIter (u + ρ) Parity.blank) ⟨x, q'⟩ = 1 := by
    intro g
    have l := history_label_on_gamma (u + ρ + 1) ⟨x, q'⟩ (onGamma_of_gammaParity_eq_one _ _ g)
    rw [s₀, c₀, natParity_eq_one_of_odd_index (u + ρ + 1) (by omega)] at l
    exact l
  have k₂ : gammaParity (lapIter (u + ρ + 1 + 1) Parity.blank) ⟨x, q'⟩ = 1 →
      historyParity Parity.blank blank_blockAligned u ⟨x, q'⟩ +
        gammaParity (lapIter (u + ρ) Parity.blank) ⟨x, q'⟩ +
        gammaParity (lapIter (u + ρ + 1) Parity.blank) ⟨x, q'⟩ = 0 := by
    intro g
    have l := history_label_on_gamma (u + ρ + 1 + 1) ⟨x, q'⟩ (onGamma_of_gammaParity_eq_one _ _ g)
    rw [s₁, s₀, c₀, natParity_eq_zero_of_even_index (u + ρ + 1 + 1) (by omega)] at l
    exact l
  -- the table: (r, r + 2) is excluded
  have t := other_side_table _ _ _ _ hδ k₀ k₁ k₂
  rw [e₂]
  rcases t with ⟨g₀, g₁, g₂⟩ | ⟨g₀, g₁, g₂, hb⟩ | ⟨g₀, g₁, g₂, hb⟩
  · exact Or.inl ⟨(gammaIndicator_of_gammaParity _ _).1 g₀, (gammaIndicator_of_gammaParity _ _).1 g₁,
      (gammaIndicator_of_gammaParity _ _).1 g₂⟩
  · exact Or.inr (Or.inl ⟨(gammaIndicator_of_gammaParity _ _).2 g₀, (gammaIndicator_of_gammaParity _ _).2 g₁,
      (gammaIndicator_of_gammaParity _ _).1 g₂, hb⟩)
  · exact Or.inr (Or.inr ⟨(gammaIndicator_of_gammaParity _ _).1 g₀, (gammaIndicator_of_gammaParity _ _).2 g₁,
      (gammaIndicator_of_gammaParity _ _).2 g₂, hb⟩)

/-- Step (2): the entry side q with δ = 1 and the other entry side q′ with δ = 0, in either order. -/
private theorem entry_sides_split (u v : Nat) (x : Cell) (hx : returnMask u v x) :
    ∃ q q' : Side,
      ((q = (entryPair (oddColour x)).1 ∧ q' = (entryPair (oddColour x)).2) ∨
        (q = (entryPair (oddColour x)).2 ∧ q' = (entryPair (oddColour x)).1)) ∧
      labelDifference u v ⟨x, q⟩ = 1 ∧ labelDifference u v ⟨x, q'⟩ = 0 := by
  rcases entry_sides_of_changeMask (labelDifference u v) x hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨(entryPair (oddColour x)).1, (entryPair (oddColour x)).2, Or.inl ⟨rfl, rfl⟩, h₁, h₂⟩
  · exact ⟨(entryPair (oddColour x)).2, (entryPair (oddColour x)).1, Or.inr ⟨rfl, rfl⟩, h₂, h₁⟩

/-- At every lap m the visit count of x is the sum of the Γ_m-indicators of its two fixed entry half-edges. -/
private theorem entry_counts (x : Cell) (q q' : Side)
    (hord : (q = (entryPair (oddColour x)).1 ∧ q' = (entryPair (oddColour x)).2) ∨
      (q = (entryPair (oddColour x)).2 ∧ q' = (entryPair (oddColour x)).1)) (m : Nat) :
    visitCount (lapIter m Parity.blank) x =
      gammaIndicator (lapIter m Parity.blank) ⟨x, q⟩ + gammaIndicator (lapIter m Parity.blank) ⟨x, q'⟩ := by
  unfold visitCount
  rcases hord with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁, e₂]
  · rw [e₁, e₂]
    exact Nat.add_comm _ _

/-- The cell equation of the stage certificate at u: p = h_u(q) + h_u(q′), in either order of the entry sides. -/
private theorem cell_equation_entry (u : Nat) (x : Cell) (q q' : Side)
    (hord : (q = (entryPair (oddColour x)).1 ∧ q' = (entryPair (oddColour x)).2) ∨
      (q = (entryPair (oddColour x)).2 ∧ q' = (entryPair (oddColour x)).1)) :
    parity (lapIter u Parity.blank x) =
      historyParity Parity.blank blank_blockAligned u ⟨x, q⟩ +
        historyParity Parity.blank blank_blockAligned u ⟨x, q'⟩ := by
  have h₁ : (stageCertificate Parity.blank blank_blockAligned u).τ ⟨x, (entryPair (oddColour x)).1⟩ =
      historyParity Parity.blank blank_blockAligned u ⟨x, (entryPair (oddColour x)).1⟩ :=
    stageCertificate_eq_history Parity.blank blank_blockAligned u _
  have h₂ : (stageCertificate Parity.blank blank_blockAligned u).τ ⟨x, (entryPair (oddColour x)).2⟩ =
      historyParity Parity.blank blank_blockAligned u ⟨x, (entryPair (oddColour x)).2⟩ :=
    stageCertificate_eq_history Parity.blank blank_blockAligned u _
  have ce := (stageCertificate Parity.blank blank_blockAligned u).cell_equation x
  rw [h₁, h₂] at ce
  rcases hord with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁, e₂]
    exact ce
  · rw [e₁, e₂]
    exact ce.trans (parity_add_comm _ _)

/-- Proved again (`VisitCount.lean` line 122, unchanged): a sum over `List.range (n + 1)` splits off its last term. -/
private theorem sum_range_succ (f : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]

/-- Proved again (`VisitCount.lean` line 163, unchanged): a sum over `List.range n` whose terms all vanish is zero. -/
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

/-- Proved again (`SupportArcs.lean` line 200, unchanged): one lap adds the increment of the visit count. -/
private theorem symbol_succ (m : Nat) (x : Cell) :
    lapIter (m + 1) Parity.blank x =
      lapIter m Parity.blank x + increment (visitCount (lapIter m Parity.blank) x) :=
  congrFun (lapIter_succ' m Parity.blank) x

/-- Proved again (`SupportArcs.lean` line 217, unchanged): a symbol table, addition of symbols is associative. -/
private theorem symbol_add_assoc_table (a b c : Symbol) : a + b + c = a + (b + c) := by
  revert a b c
  decide

/-- Proved again (`SupportArcs.lean` line 222, unchanged): the increments of two counts add up. -/
private theorem increment_add_increment (a b : Nat) : increment a + increment b = increment (a + b) := by
  apply Fin.ext
  rw [Fin.val_add]
  show (a % 4 + b % 4) % 4 = (a + b) % 4
  omega

/-- Proved again (`VisitCount.lean` line 198, adapted): the laps i, …, i + n − 1 add the summed increments. -/
private theorem symbol_after_laps (i : Nat) (x : Cell) : ∀ n,
    lapIter (i + n) Parity.blank x =
      lapIter i Parity.blank x +
        increment (((List.range n).map (fun k => visitCount (lapIter (i + k) Parity.blank) x)).sum) := by
  intro n
  induction n with
  | zero =>
    rw [Nat.add_zero, List.range_zero, List.map_nil, List.sum_nil, add_increment_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, symbol_succ, ih, sum_range_succ, ← increment_add_increment, symbol_add_assoc_table]

/-- Proved again (`VisitCount.lean` line 210, unchanged): the summed counts are 1 or 3 mod 4 by the parity p. -/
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

/-- Step (7): by the zero prefix and the gap, the total over [u, v) is n_r(x) + n_{r+1}(x) + n_{r+2}(x). -/
private theorem mask_visit_total_eq_last_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell)
    (hx : returnMask u v x) :
    ((List.range (v - u)).map (fun k => visitCount (lapIter (u + k) Parity.blank) x)).sum =
      visitCount (lapIter (u + ρ) Parity.blank) x + visitCount (lapIter (u + ρ + 1) Parity.blank) x +
        visitCount (lapIter (u + ρ + 2) Parity.blank) x := by
  have e : v - u = ρ + 1 + 1 + 1 := by omega
  have e₁ : u + (ρ + 1) = u + ρ + 1 := (Nat.add_assoc u ρ 1).symm
  have e₂ : u + (ρ + 1 + 1) = u + ρ + 2 := by omega
  rw [e, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_eq_zero (fun k => visitCount (lapIter (u + k) Parity.blank) x) ρ
      (fun k hk => zero_below u v ρ hu hv h hρ k hk x hx), Nat.zero_add, e₁, e₂]

/-- The one-or-three bound: q is carried once and q′ zero or two times by the laps r, r + 1, r + 2. -/
private theorem visit_total_one_or_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell)
    (hx : returnMask u v x) :
    ((List.range (v - u)).map (fun k => visitCount (lapIter (u + k) Parity.blank) x)).sum = 1 ∨
      ((List.range (v - u)).map (fun k => visitCount (lapIter (u + k) Parity.blank) x)).sum = 3 := by
  rw [mask_visit_total_eq_last_three u v ρ hu hv h hρ hgap x hx]
  obtain ⟨q, q', hord, hq, hq'⟩ := entry_sides_split u v x hx
  have n₀ := entry_counts x q q' hord (u + ρ)
  have n₁ := entry_counts x q q' hord (u + ρ + 1)
  have n₂ := entry_counts x q q' hord (u + ρ + 2)
  obtain ⟨z, b₁, b₀⟩ := support_profile u v ρ hu hv h hρ hgap ⟨x, q⟩ hq
  have z₀ := z ρ (Nat.le_refl ρ)
  rcases parity_cases (historyParity Parity.blank blank_blockAligned u ⟨x, q⟩) with hb | hb
  · obtain ⟨i₁, i₂⟩ := b₀ hb
    rcases other_side_profile u v ρ hu hv h hρ hgap x hx q' hq' with
      ⟨a₀, a₁, a₂⟩ | ⟨a₀, a₁, a₂, -⟩ | ⟨a₀, a₁, a₂, -⟩ <;> omega
  · obtain ⟨i₁, i₂⟩ := b₁ hb
    rcases other_side_profile u v ρ hu hv h hρ hgap x hx q' hq' with
      ⟨a₀, a₁, a₂⟩ | ⟨a₀, a₁, a₂, -⟩ | ⟨a₀, a₁, a₂, -⟩ <;> omega

/-- The exact total: the one-or-three bound and the residue 1 or 3 modulo 4 give 1 + 2 p. -/
private theorem mask_visit_total_exact (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell)
    (hx : returnMask u v x) :
    ((List.range (v - u)).map (fun k => visitCount (lapIter (u + k) Parity.blank) x)).sum =
      1 + 2 * (parity (lapIter u Parity.blank x)).val := by
  have h13 := visit_total_one_or_three u v ρ hu hv h hρ hgap x hx
  have hres := mask_total_increment u v hu hv (Nat.le_of_lt huv) h x hx
  rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp
  · have hval : (parity (lapIter u Parity.blank x)).val = 0 := congrArg Fin.val hp
    have t := hres.1 hp
    omega
  · have hval : (parity (lapIter u Parity.blank x)).val = 1 := congrArg Fin.val hp
    have t := hres.2 hp
    omega

/-- The four rows at the entry side q with δ = 1 (b = h_u(q)), with q′ the other entry side, in either order. -/
private theorem rows_of_entry_sides (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell)
    (hx : returnMask u v x) (q q' : Side)
    (hord : (q = (entryPair (oddColour x)).1 ∧ q' = (entryPair (oddColour x)).2) ∨
      (q = (entryPair (oddColour x)).2 ∧ q' = (entryPair (oddColour x)).1))
    (hq : labelDifference u v ⟨x, q⟩ = 1) (hq' : labelDifference u v ⟨x, q'⟩ = 0) :
    (parity (lapIter u Parity.blank x) = 0 ∧ historyParity Parity.blank blank_blockAligned u ⟨x, q⟩ = 0 →
      visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧ visitCount (lapIter (u + ρ + 1) Parity.blank) x = 0 ∧
        visitCount (lapIter (u + ρ + 2) Parity.blank) x = 1) ∧
    (parity (lapIter u Parity.blank x) = 0 ∧ historyParity Parity.blank blank_blockAligned u ⟨x, q⟩ = 1 →
      visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧ visitCount (lapIter (u + ρ + 1) Parity.blank) x = 1 ∧
        visitCount (lapIter (u + ρ + 2) Parity.blank) x = 0) ∧
    (parity (lapIter u Parity.blank x) = 1 ∧ historyParity Parity.blank blank_blockAligned u ⟨x, q⟩ = 0 →
      visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧ visitCount (lapIter (u + ρ + 1) Parity.blank) x = 1 ∧
        visitCount (lapIter (u + ρ + 2) Parity.blank) x = 2) ∧
    (parity (lapIter u Parity.blank x) = 1 ∧ historyParity Parity.blank blank_blockAligned u ⟨x, q⟩ = 1 →
      visitCount (lapIter (u + ρ) Parity.blank) x = 1 ∧ visitCount (lapIter (u + ρ + 1) Parity.blank) x = 2 ∧
        visitCount (lapIter (u + ρ + 2) Parity.blank) x = 0) := by
  have htot := mask_visit_total_exact u v ρ hu hv huv h hρ hgap x hx
  rw [mask_visit_total_eq_last_three u v ρ hu hv h hρ hgap x hx] at htot
  have n₀ := entry_counts x q q' hord (u + ρ)
  have n₁ := entry_counts x q q' hord (u + ρ + 1)
  have n₂ := entry_counts x q q' hord (u + ρ + 2)
  have hp := cell_equation_entry u x q q' hord
  obtain ⟨z, b₁, b₀⟩ := support_profile u v ρ hu hv h hρ hgap ⟨x, q⟩ hq
  have z₀ := z ρ (Nat.le_refl ρ)
  have prof := other_side_profile u v ρ hu hv h hρ hgap x hx q' hq'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hpb <;> obtain ⟨hp', hb⟩ := hpb
  · -- p = 0 and b = 0
    have hval : (parity (lapIter u Parity.blank x)).val = 0 := congrArg Fin.val hp'
    obtain ⟨i₁, i₂⟩ := b₀ hb
    rcases prof with ⟨a₀, a₁, a₂⟩ | ⟨a₀, a₁, a₂, -⟩ | ⟨a₀, a₁, a₂, -⟩ <;> omega
  · -- p = 0 and b = 1
    have hval : (parity (lapIter u Parity.blank x)).val = 0 := congrArg Fin.val hp'
    obtain ⟨i₁, i₂⟩ := b₁ hb
    rcases prof with ⟨a₀, a₁, a₂⟩ | ⟨a₀, a₁, a₂, -⟩ | ⟨a₀, a₁, a₂, -⟩ <;> omega
  · -- p = 1 and b = 0
    have hval : (parity (lapIter u Parity.blank x)).val = 1 := congrArg Fin.val hp'
    obtain ⟨i₁, i₂⟩ := b₀ hb
    rcases prof with ⟨a₀, a₁, a₂⟩ | ⟨a₀, a₁, a₂, hb'⟩ | ⟨a₀, a₁, a₂, hb'⟩
    · omega
    · rw [hp', hb, hb'] at hp
      exact absurd hp (by decide)
    · omega
  · -- p = 1 and b = 1
    have hval : (parity (lapIter u Parity.blank x)).val = 1 := congrArg Fin.val hp'
    obtain ⟨i₁, i₂⟩ := b₁ hb
    rcases prof with ⟨a₀, a₁, a₂⟩ | ⟨a₀, a₁, a₂, hb'⟩ | ⟨a₀, a₁, a₂, hb'⟩
    · omega
    · omega
    · rw [hp', hb, hb'] at hp
      exact absurd hp (by decide)

/-- Four implications onto four pairwise different count triples give four equivalences (a case table over p and b). -/
private theorem rows_iff (p b : Parity) (c₀ c₁ c₂ : Nat)
    (h₁ : p = 0 ∧ b = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 1) (h₂ : p = 0 ∧ b = 1 → c₀ = 0 ∧ c₁ = 1 ∧ c₂ = 0)
    (h₃ : p = 1 ∧ b = 0 → c₀ = 0 ∧ c₁ = 1 ∧ c₂ = 2) (h₄ : p = 1 ∧ b = 1 → c₀ = 1 ∧ c₁ = 2 ∧ c₂ = 0) :
    ((p = 0 ∧ b = 0) ↔ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 1)) ∧ ((p = 0 ∧ b = 1) ↔ (c₀ = 0 ∧ c₁ = 1 ∧ c₂ = 0)) ∧
      ((p = 1 ∧ b = 0) ↔ (c₀ = 0 ∧ c₁ = 1 ∧ c₂ = 2)) ∧ ((p = 1 ∧ b = 1) ↔ (c₀ = 1 ∧ c₁ = 2 ∧ c₂ = 0)) := by
  rcases parity_cases p with hp | hp <;> rcases parity_cases b with hb | hb
  · obtain ⟨d₀, d₁, d₂⟩ := h₁ ⟨hp, hb⟩
    subst hp hb d₀ d₁ d₂
    decide
  · obtain ⟨d₀, d₁, d₂⟩ := h₂ ⟨hp, hb⟩
    subst hp hb d₀ d₁ d₂
    decide
  · obtain ⟨d₀, d₁, d₂⟩ := h₃ ⟨hp, hb⟩
    subst hp hb d₀ d₁ d₂
    decide
  · obtain ⟨d₀, d₁, d₂⟩ := h₄ ⟨hp, hb⟩
    subst hp hb d₀ d₁ d₂
    decide

/-- **The complete visit-count classification of a mask cell at the shortest strict gap.** For odd return indices
`u < v` of the blank start with equal return data, least single-pass offset ρ and `v = u + ρ + 3`, and every cell `x`
of the return mask: the laps `u + k` with `k < ρ` do not visit `x`; and for every side `s` of `x` with label
difference 1, writing p for the parity of the symbol of `x` at the return `u` and b for the actual history label of
⟨x, s⟩ at `u` (the parity of its actual crossing counter at the time of that return), the visit counts of `x` on the
laps `u + ρ`, `u + ρ + 1` and `u + ρ + 2` are (0, 0, 1), (0, 1, 0), (0, 1, 2) or (1, 2, 0) exactly when (p, b) is
(0, 0), (0, 1), (1, 0) or (1, 1) respectively. Mask membership is the only premise on `x`; no top-right, contact,
exchange, last-visit, carrying-lap, slide or reachability hypothesis is made. -/
theorem returnMask_visit_classification_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (x : Cell) (hx : returnMask u v x) :
    (∀ k, k < ρ → visitCount (lapIter (u + k) Parity.blank) x = 0) ∧
      ∀ s : Side, labelDifference u v ⟨x, s⟩ = 1 →
        ((parity (lapIter u Parity.blank x) = 0 ∧ historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ = 0) ↔
          (visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧
            visitCount (lapIter (u + ρ + 1) Parity.blank) x = 0 ∧
            visitCount (lapIter (u + ρ + 2) Parity.blank) x = 1)) ∧
        ((parity (lapIter u Parity.blank x) = 0 ∧ historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ = 1) ↔
          (visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧
            visitCount (lapIter (u + ρ + 1) Parity.blank) x = 1 ∧
            visitCount (lapIter (u + ρ + 2) Parity.blank) x = 0)) ∧
        ((parity (lapIter u Parity.blank x) = 1 ∧ historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ = 0) ↔
          (visitCount (lapIter (u + ρ) Parity.blank) x = 0 ∧
            visitCount (lapIter (u + ρ + 1) Parity.blank) x = 1 ∧
            visitCount (lapIter (u + ρ + 2) Parity.blank) x = 2)) ∧
        ((parity (lapIter u Parity.blank x) = 1 ∧ historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ = 1) ↔
          (visitCount (lapIter (u + ρ) Parity.blank) x = 1 ∧
            visitCount (lapIter (u + ρ + 1) Parity.blank) x = 2 ∧
            visitCount (lapIter (u + ρ + 2) Parity.blank) x = 0)) := by
  refine ⟨fun k hk => zero_below u v ρ hu hv h hρ k hk x hx, ?_⟩
  intro s hs
  obtain ⟨q, q', hord, hq, hq'⟩ := entry_sides_split u v x hx
  rw [support_sides_history_eq_of_gap_three u v ρ hu hv huv h hρ hgap x s q hs hq]
  obtain ⟨r₁, r₂, r₃, r₄⟩ := rows_of_entry_sides u v ρ hu hv huv h hρ hgap x hx q q' hord hq hq'
  exact rows_iff _ _ _ _ _ r₁ r₂ r₃ r₄

/-- **The exact number of visits of a mask cell over the interval.** Under the hypotheses of
`returnMask_visit_classification_of_gap_three`, for every cell `x` of the return mask the sum of the visit counts of
`x` on the laps `u, …, v − 1` is 1 when the symbol of `x` at the return `u` is even and 3 when it is odd. No side is
given as a parameter. -/
theorem returnMask_visit_total_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (x : Cell) (hx : returnMask u v x) :
    ((List.range (v - u)).map (fun k => visitCount (lapIter (u + k) Parity.blank) x)).sum
      = 1 + 2 * (parity (lapIter u Parity.blank x)).val :=
  mask_visit_total_exact u v ρ hu hv huv h hρ hgap x hx

/-- **First contact at an arbitrary cell.** For odd return indices `u < v` of the blank start with equal return data,
least single-pass offset ρ and `v = u + ρ + 3`, a cell `x` is a mask cell passed exactly once by the lap `u + ρ`
(`SinglePass u v ρ x`) exactly when its symbol at the return `u` is odd and some side of `x` has label difference 1
and actual history label 1 at `u`. No premise is made on `x`: the reverse direction recovers mask membership from the
supporting side. -/
theorem singlePass_iff_odd_symbol_and_support_history_one_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1)
    (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ)
    (hgap : v = u + ρ + 3) (x : Cell) :
    SinglePass u v ρ x ↔
      parity (lapIter u Parity.blank x) = 1 ∧
        ∃ s : Side, labelDifference u v ⟨x, s⟩ = 1 ∧
          historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ = 1 := by
  constructor
  · intro hsp
    obtain ⟨hx, hc⟩ := hsp
    obtain ⟨s, hs⟩ := (returnMask_iff_exists_support_side_of_gap_three u v ρ hu hv huv h hρ hgap x).mp hx
    obtain ⟨i₁, i₂, i₃, -⟩ :=
      (returnMask_visit_classification_of_gap_three u v ρ hu hv huv h hρ hgap x hx).2 s hs
    rcases parity_cases (parity (lapIter u Parity.blank x)) with hp | hp <;>
      rcases parity_cases (historyParity Parity.blank blank_blockAligned u ⟨x, s⟩) with hb | hb
    · obtain ⟨c₀, -, -⟩ := i₁.mp ⟨hp, hb⟩
      exact absurd (c₀.symm.trans hc) Nat.zero_ne_one
    · obtain ⟨c₀, -, -⟩ := i₂.mp ⟨hp, hb⟩
      exact absurd (c₀.symm.trans hc) Nat.zero_ne_one
    · obtain ⟨c₀, -, -⟩ := i₃.mp ⟨hp, hb⟩
      exact absurd (c₀.symm.trans hc) Nat.zero_ne_one
    · exact ⟨hp, s, hs, hb⟩
  · intro hps
    obtain ⟨hp, s, hs, hb⟩ := hps
    have hx := (returnMask_iff_exists_support_side_of_gap_three u v ρ hu hv huv h hρ hgap x).mpr ⟨s, hs⟩
    obtain ⟨-, -, -, i₄⟩ :=
      (returnMask_visit_classification_of_gap_three u v ρ hu hv huv h hρ hgap x hx).2 s hs
    exact ⟨hx, (i₄.mp ⟨hp, hb⟩).1⟩

#print axioms returnMask_visit_classification_of_gap_three
#print axioms returnMask_visit_total_of_gap_three
#print axioms singlePass_iff_odd_symbol_and_support_history_one_of_gap_three

end TurmiteLean.Highways.PlateauMaskVisitClassification
