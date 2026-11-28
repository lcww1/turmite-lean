import TurmiteLean.Highways.PlateauTerminalSliding.Slide

/-!
# Finite terminal sliding: every collision slides to a terminal collision (new module)

New in the M2 plateau terminal-sliding milestone of 2026-11-27; it changes no existing module, definition or theorem
statement. It imports `Slide` (and through it `Witnesses`, `ShiftedData` and the stopped shadow of the
first-single-pass milestone); no plateau geometry and no contact bound. It is the root of the four new modules.

**Setting.** As in `ShiftedData`: σ_r = `lapIter r Parity.blank`, M = `returnMask i j`, δ = `labelDifference i j`,
and τ the least single-pass offset of the odd returns `i < j` with equal data. Slid pairs are (i + 2r, j + 2r).

**What is proved.**
* `terminal_alternatives`: if the slide fails, i.e. the data at (i + 2, j + 2) differ, then either τ = 3 and some
  cell of M lies on a companion attached by the lap at i + 2 (a contact cell does: the one-lap confinement one lap
  earlier, `contact_cell_on_companion`; this alternative does not use the failed slide), or 4 ≤ τ and some cell of M
  lies on a companion attached by the lap at i + 3 (the failed slide criterion, `two_step_slide_iff`).
* `terminal_chain_of_le` (the helper carrying the induction): the chain below for every τ ≤ N, by induction on the
  bound N, that is, on the decreasing least offset — a successful slide passes to the pair (i + 2, j + 2) with least
  offset τ − 2 (`slide_package`).
* `terminal_chain_of_first`: for the given least offset τ, some n ≤ (τ − 3) / 2 (natural division; n = 0 permitted)
  such that for every r ≤ n the pair (i + 2r, j + 2r) is an ordered odd collision with the original δ and M and a
  least offset τ_r with τ_r + 2r = τ, and for r < n the slide criterion holds there, written with the original M
  (4 ≤ τ_r, and M meets no companion of the lap at i + 2r + 3); at r = n the slide fails,
  ¬ `BlankReturnDataEq (i + 2n + 2) (j + 2n + 2)`, and the terminal alternatives hold for the least offset τ_s of the
  terminal pair, τ_s + 2n = τ, with the original M and the laps at i + 2n + 2 and i + 2n + 3.
* `terminal_sliding`: the same chain, with τ and n both derived from the collision hypotheses alone
  (`firstSinglePass_exists`).

In the commission's words: "The stopping condition concerns the immediate +2 successor. It supplies no
classification of arbitrarily later pairs. This reduction is conditional and is compatible with determination on R
remaining open." That is: the chain stops at the first pair whose immediate successor (two indices later) fails to
be a collision; nothing is said about any pair beyond that successor; every statement here assumes a collision, and
nothing here decides determination on R.

**Every theorem here is CONDITIONAL on a collision**: each one assumes `i % 2 = 1`, `j % 2 = 1` and
`BlankReturnDataEq i j`; `terminal_alternatives` and `terminal_chain_of_first` also assume `FirstSinglePass i j τ`,
the helper `terminal_chain_of_le` assumes it with a bound τ ≤ N, and `terminal_sliding` assumes no least offset: it
derives one. The chain theorems (`terminal_chain_of_le`, `terminal_chain_of_first`, `terminal_sliding`) assume
`i < j`; `terminal_alternatives` uses no order between `i` and `j`.

**Inherited, not reproved.** `firstSinglePass_exists` and `firstSinglePass_three_le` (the first-single-pass
milestone); from the sibling modules `contact_cell_on_companion`, `two_step_slide_iff` and `slide_package`.

**Still open, and outside this milestone.** Whether any collision exists, and determination on R, stay open;
nothing here says that a collision exists or that none exists, and a difference of shifted data contradicts nothing
about the original pair. Not stated, not used and not claimed: persistence of components at τ + 1, persistence of
unrelated components, admissibility of the label difference at a shifted stage from mask equality alone (each slid
pair of the chain is itself a collision, by its own hypotheses), reflection, a general component classification and a
reachability proof. No proof here uses component persistence (a comparison of the curve connectivity of the tilings
at two different offsets). Offsets are added to the variable indices `i` and `j` only; no stage is evaluated at a
concrete index.
-/

namespace TurmiteLean.Highways.PlateauTerminalSliding
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- **The terminal alternatives of a failed slide.** For odd returns with equal data and the least single-pass offset
τ, if the complete data at (i + 2, j + 2) are not equal, then either `τ = 3` and some mask cell lies on a companion
attached by the lap at `i + 2`, or `4 ≤ τ` and some mask cell lies on a companion attached by the lap at `i + 3`. In
the first case a contact cell is such a cell (one lap before its single pass); in the second the failed slide
criterion gives one. -/
theorem terminal_alternatives (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ¬ BlankReturnDataEq (i + 2) (j + 2) →
      (τ = 3 ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 2) Parity.blank) x) ∨
      (4 ≤ τ ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 3) Parity.blank) x) := by
  intro hnd
  have t3 := firstSinglePass_three_le i j τ hi hj h hτ
  rcases Nat.lt_or_ge τ 4 with lt | ge
  · refine Or.inl ⟨by omega, ?_⟩
    obtain ⟨x, hs⟩ := hτ.1
    have hc := (contact_cell_on_companion i j τ hi hj h hτ x hs).1
    rw [show i + (τ - 1) = i + 2 by omega] at hc
    exact ⟨x, hs.1, hc⟩
  · refine Or.inr ⟨ge, ?_⟩
    apply Classical.byContradiction
    intro hno
    apply hnd
    exact (two_step_slide_iff i j τ hi hj h hτ).mpr ⟨ge, fun x hx hc => hno ⟨x, hx, hc⟩⟩

/-- Helper (the induction on the decreasing least offset): the conclusion of `terminal_chain_of_first` for every
collision whose least single-pass offset τ is at most a bound `N`, by induction on `N`. A failed slide stops the chain
at `n = 0` (`terminal_alternatives`); a successful slide passes to the pair (i + 2, j + 2), an ordered odd collision
with the same δ and M and least offset `τ - 2` (`slide_package`), whose chain is shifted by one link. -/
theorem terminal_chain_of_le :
    ∀ (N i j τ : Nat), τ ≤ N → i % 2 = 1 → j % 2 = 1 → i < j → BlankReturnDataEq i j →
      FirstSinglePass i j τ →
      ∃ n : Nat, n ≤ (τ - 3) / 2 ∧
        (∀ r, r ≤ n →
          (i + 2 * r) % 2 = 1 ∧ (j + 2 * r) % 2 = 1 ∧ i + 2 * r < j + 2 * r ∧
          BlankReturnDataEq (i + 2 * r) (j + 2 * r) ∧
          labelDifference (i + 2 * r) (j + 2 * r) = labelDifference i j ∧
          returnMask (i + 2 * r) (j + 2 * r) = returnMask i j ∧
          ∃ τr : Nat, FirstSinglePass (i + 2 * r) (j + 2 * r) τr ∧ τr + 2 * r = τ ∧
            (r < n → 4 ≤ τr ∧
              ∀ x, returnMask i j x → ¬ CompanionCell (lapIter (i + 2 * r + 3) Parity.blank) x)) ∧
        ¬ BlankReturnDataEq (i + 2 * n + 2) (j + 2 * n + 2) ∧
        ∃ τs : Nat, FirstSinglePass (i + 2 * n) (j + 2 * n) τs ∧ τs + 2 * n = τ ∧
          ((τs = 3 ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 2 * n + 2) Parity.blank) x) ∨
           (4 ≤ τs ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 2 * n + 3) Parity.blank) x)) := by
  intro N
  induction N with
  | zero =>
    intro i j τ hN hi hj hij h hτ
    exact absurd (firstSinglePass_three_le i j τ hi hj h hτ) (by omega)
  | succ N ih =>
    intro i j τ hN hi hj hij h hτ
    have t3 := firstSinglePass_three_le i j τ hi hj h hτ
    rcases Classical.em (BlankReturnDataEq (i + 2) (j + 2)) with hd | hd
    · -- a successful slide: the chain of (i + 2, j + 2), shifted by one link
      obtain ⟨hi2, hj2, hij2, hd2, hδ2, hM2, hτ2, five⟩ := slide_package i j τ hi hj hij h hτ hd
      obtain ⟨hge4, hav⟩ := (two_step_slide_iff i j τ hi hj h hτ).mp hd
      obtain ⟨n, hn, hchain, hterm, τs, hτs, hτs_eq, halt⟩ :=
        ih (i + 2) (j + 2) (τ - 2) (by omega) hi2 hj2 hij2 hd2 hτ2
      refine ⟨n + 1, by omega, ?_, ?_, ?_⟩
      · intro r hr
        rcases Nat.eq_zero_or_pos r with r0 | rpos
        · -- the first link: the original pair
          have ei : i + 2 * r = i := by omega
          have ej : j + 2 * r = j := by omega
          rw [ei, ej]
          exact ⟨hi, hj, hij, h, rfl, rfl, τ, hτ, by omega, fun _ => ⟨hge4, hav⟩⟩
        · -- a later link: the link r - 1 of the chain of the slid pair
          obtain ⟨a1, a2, a3, a4, a5, a6, τr, hτr, hτr_eq, hlink⟩ := hchain (r - 1) (by omega)
          have ei : i + 2 * r = i + 2 + 2 * (r - 1) := by omega
          have ej : j + 2 * r = j + 2 + 2 * (r - 1) := by omega
          rw [ei, ej]
          refine ⟨a1, a2, a3, a4, a5.trans hδ2, a6.trans hM2, τr, hτr, by omega, fun hlt => ?_⟩
          obtain ⟨g4, hv⟩ := hlink (by omega)
          exact ⟨g4, fun x hx => hv x (Eq.mpr (congrFun hM2 x) hx)⟩
      · have ei : i + 2 * (n + 1) + 2 = i + 2 + 2 * n + 2 := by omega
        have ej : j + 2 * (n + 1) + 2 = j + 2 + 2 * n + 2 := by omega
        rw [ei, ej]
        exact hterm
      · have ei : i + 2 * (n + 1) = i + 2 + 2 * n := by omega
        have ej : j + 2 * (n + 1) = j + 2 + 2 * n := by omega
        rw [ei, ej]
        refine ⟨τs, hτs, by omega, ?_⟩
        rcases halt with ⟨e3, x, hx, hc⟩ | ⟨g4, x, hx, hc⟩
        · exact Or.inl ⟨e3, x, Eq.mp (congrFun hM2 x) hx, hc⟩
        · exact Or.inr ⟨g4, x, Eq.mp (congrFun hM2 x) hx, hc⟩
    · -- a failed slide: the chain stops at n = 0
      refine ⟨0, Nat.zero_le _, ?_, ?_, ?_⟩
      · intro r hr
        have ei : i + 2 * r = i := by omega
        have ej : j + 2 * r = j := by omega
        rw [ei, ej]
        exact ⟨hi, hj, hij, h, rfl, rfl, τ, hτ, by omega, fun hlt => absurd hlt (by omega)⟩
      · have ei : i + 2 * 0 + 2 = i + 2 := by omega
        have ej : j + 2 * 0 + 2 = j + 2 := by omega
        rw [ei, ej]
        exact hd
      · have ei : i + 2 * 0 = i := by omega
        have ej : j + 2 * 0 = j := by omega
        rw [ei, ej]
        exact ⟨τ, hτ, by omega, terminal_alternatives i j τ hi hj h hτ hd⟩

/-- **The terminal chain, for the given least offset.** For odd returns `i < j` with equal data and the least
single-pass offset τ there is a number of slides `n ≤ (τ - 3) / 2` (natural division; `n = 0` permitted) such that:
every pair (i + 2r, j + 2r) with `r ≤ n` is an ordered odd collision with the original label difference and mask and
a least offset τ_r with `τ_r + 2 * r = τ`, and for `r < n` the slide criterion holds at it (with the original mask);
the slide fails at the terminal pair (i + 2n, j + 2n); and that pair's least offset τ_s (`τ_s + 2 * n = τ`) satisfies
the terminal alternatives with the original mask. -/
theorem terminal_chain_of_first (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) (hτ : FirstSinglePass i j τ) :
    ∃ n : Nat, n ≤ (τ - 3) / 2 ∧
      (∀ r, r ≤ n →
        (i + 2 * r) % 2 = 1 ∧ (j + 2 * r) % 2 = 1 ∧ i + 2 * r < j + 2 * r ∧
        BlankReturnDataEq (i + 2 * r) (j + 2 * r) ∧
        labelDifference (i + 2 * r) (j + 2 * r) = labelDifference i j ∧
        returnMask (i + 2 * r) (j + 2 * r) = returnMask i j ∧
        ∃ τr : Nat, FirstSinglePass (i + 2 * r) (j + 2 * r) τr ∧ τr + 2 * r = τ ∧
          (r < n → 4 ≤ τr ∧
            ∀ x, returnMask i j x → ¬ CompanionCell (lapIter (i + 2 * r + 3) Parity.blank) x)) ∧
      ¬ BlankReturnDataEq (i + 2 * n + 2) (j + 2 * n + 2) ∧
      ∃ τs : Nat, FirstSinglePass (i + 2 * n) (j + 2 * n) τs ∧ τs + 2 * n = τ ∧
        ((τs = 3 ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 2 * n + 2) Parity.blank) x) ∨
         (4 ≤ τs ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 2 * n + 3) Parity.blank) x)) :=
  terminal_chain_of_le τ i j τ (Nat.le_refl τ) hi hj hij h hτ

/-- **Finite terminal sliding.** For odd returns `i < j` with equal data, the least single-pass offset τ (derived here,
`firstSinglePass_exists`) and a number of slides `n ≤ (τ - 3) / 2` carry the whole chain of
`terminal_chain_of_first`: every slid pair up to the n-th is an ordered odd collision with the original label
difference and mask, the slide criterion licenses each next pair, the slide fails at the n-th pair, and the terminal
alternatives hold there with the original mask. Every witness is derived from the original collision hypotheses. -/
theorem terminal_sliding (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j) (h : BlankReturnDataEq i j) :
    ∃ τ n : Nat, FirstSinglePass i j τ ∧ n ≤ (τ - 3) / 2 ∧
      (∀ r, r ≤ n →
        (i + 2 * r) % 2 = 1 ∧ (j + 2 * r) % 2 = 1 ∧ i + 2 * r < j + 2 * r ∧
        BlankReturnDataEq (i + 2 * r) (j + 2 * r) ∧
        labelDifference (i + 2 * r) (j + 2 * r) = labelDifference i j ∧
        returnMask (i + 2 * r) (j + 2 * r) = returnMask i j ∧
        ∃ τr : Nat, FirstSinglePass (i + 2 * r) (j + 2 * r) τr ∧ τr + 2 * r = τ ∧
          (r < n → 4 ≤ τr ∧
            ∀ x, returnMask i j x → ¬ CompanionCell (lapIter (i + 2 * r + 3) Parity.blank) x)) ∧
      ¬ BlankReturnDataEq (i + 2 * n + 2) (j + 2 * n + 2) ∧
      ∃ τs : Nat, FirstSinglePass (i + 2 * n) (j + 2 * n) τs ∧ τs + 2 * n = τ ∧
        ((τs = 3 ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 2 * n + 2) Parity.blank) x) ∨
         (4 ≤ τs ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 2 * n + 3) Parity.blank) x)) := by
  obtain ⟨τ, hτ, _⟩ := firstSinglePass_exists i j hi hj hij h
  obtain ⟨n, hn, rest⟩ := terminal_chain_of_first i j τ hi hj hij h hτ
  exact ⟨τ, n, hτ, hn, rest⟩

#print axioms terminal_alternatives
#print axioms terminal_chain_of_le
#print axioms terminal_chain_of_first
#print axioms terminal_sliding

end TurmiteLean.Highways.PlateauTerminalSliding
