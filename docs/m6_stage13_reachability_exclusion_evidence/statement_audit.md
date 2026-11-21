# Statement audit — m6-stage13-reachability-exclusion (the 23 fixed statements)

Made by the implementing subagent (Claude Opus 5.5) before any Lean of the milestone was written, against the
commission (`docs/m6_stage13_reachability_exclusion_instruction_verbatim.md`, lines 7–272 = the commission's
lines 1–266; cited below as §n of the commission), the fixed statement file `statements_s13rx.md` (167 lines, sha256
`69640ad33dabc786e23b51884f09b6e5293eb3d84726dd2c40ac59bb925c8eb1`), and the printed statements of the reviewed declarations the proofs use (looked up in
the zero-forcing milestone's `theorem_statements.txt` through `statement_lookup.py`, and read at their declaring
lines). Notation: σ_k := `lapIter k blank`, V_k := `visitedIter k blank emptyVisited`, σ′ := `stage13Alternative`,
δ := `stage13Change`.

Verdict: every one of the 23 statements says what the commission asks; no hypothesis is missing; none is
silently strengthened or weakened against the commission's text; [S8]–[S14] each carry exactly the hypotheses
their (planned) proofs use. No stop reason.

## Module 1 — the general chronological obstruction (commission §4)

- **[S2] `returns_changed_even_cell`** — the commission's display of §4, with `(hb : BlockAligned σ₀)` written
  `BlockAligned σ₀ →`. In Lean a ∀-binder whose name does not occur in the body is the same non-dependent Π;
  binder names are irrelevant to definitional equality, so `example : <commission's literal text> :=
  returns_changed_even_cell` must elaborate (checked in the conformance file). Hypotheses: block-aligned σ₀,
  i < j, equal rotor fields of the two stage fields — exactly the commission's; no oddness, reflection,
  visited-set equality, admissibility or certificate hypothesis (§4 last paragraph). The fields of the
  statement are the stage fields `lapIter i σ₀`, `lapIter j σ₀`; the identification with the actual return
  states (time order, head, heading, symbols) is the proof's obligation (§4 "Derive … Do not assume them"),
  not a hypothesis. ✓
- **[S1] `returns_even_cell_raised`** — §4 "Retain the stronger 'later symbol = earlier symbol + 1'
  conclusion": the same hypotheses, the conclusion `lapIter j σ₀ x = lapIter i σ₀ x + 1 ∧ parity … = 0`. It
  drops the third clause of `extremal_single_visit` (one departure in the interval), which the commission does
  not ask for. ✓
- **[S3] `not_later_return_of_changed_odd`** — §4 "a same-rotor alternative whose changed cells are all odd at
  the base return cannot be a later return of the same history": τ with the rotor field of σ_i (∀ x, rotorOf
  (τ x) = rotorOf (lapIter i σ₀ x)), every cell where τ and σ_i differ odd in σ_i, conclusion ∀ j > i,
  lapIter j σ₀ ≠ τ. Same base hypotheses as [S2]; no others. ✓

## Module 2 — the alternative at stage 13 (commission §5, §6)

- **[S4] `stage13Alternative_changed_changeMask`** — §5 bullet 1, verbatim in content. ✓
- **[S5] `stage13Alternative_changed_odd`** — §5 bullet 2 ("every such cell is odd in σ₁₃"). ✓
- §5 bullet 3 ("the rotor fields agree") is the existing kernel-checked `stage13Alternative_rotor`
  (Stage13ZeroForcing.lean:239); it is used, not restated — correct, since restating would duplicate it.
- **[S6] `stage13Alternative_not_later`** — §5's display, verbatim (binder `s`). Needs neither equal visited
  sets nor oddness, as §3 says of the later-return exclusion. ✓
- **[S7] `stage13Alternative_not_at_thirteen`** — §5 "Exclude s = 13 separately through
  stage13Alternative_ne"; the orientation σ₁₃ ≠ σ′ is the s = 13 instance of [S6]'s form. ✓
- **[S8] `stage13Alternative_return_lt_thirteen`** — the window's first conjunct, under σ_s = σ′ alone. Its
  proof uses exactly [S6] and [S7], so oddness and the visited-set equality are rightly absent. It is not the
  forbidden strengthening "exclusion of the alternative at every return regardless of visitedness" (§3): it
  excludes only s ≥ 13, i.e. it is [S6] ∧ [S7] re-read. Independent content: the trichotomy at 13. ✓
- **[S9] `stage13Alternative_return_dataEq`** — §6 bullet 1: `BlankReturnDataEq s 13` from σ_s = σ′ and
  V_s = V₁₃ (the rotor clause from `stage13Alternative_rotor`, the record clause from
  `stage13Alternative_stageRecord`). No common package and no admissible actual-history difference is a
  hypothesis (§6). Oddness is not part of `BlankReturnDataEq` (ReturnDataBridge.lean:57, "oddness is not part of
  it") and is rightly absent. The pair is (s, 13), the order that `collision_change_data` (r, s) := (s, 13)
  consumes; the rotor clause of `BlankReturnDataEq s 13` is ∀ x, rotorOf (σ₁₃ x) = rotorOf (σ_s x). ✓
- **[S10] `stage13Alternative_return_change`** — §6 bullet 2: the actual-history change `blankReturnChange s 13`
  (= λ_s + λ₁₃, CollisionRunConstraints.lean:50) is admissible for (σ_s, V_s) and σ₁₃ = changedField σ_s (…),
  from `collision_change_data` at (s, 13). Oddness of s is needed by that theorem (13 odd is closed); the other
  two hypotheses feed [S9]. "at the earlier return": the base field is σ_s; that s < 13 is [S8], not needed
  here. ✓
- **[S11] `stage13Alternative_return_changed_off_gamma`** — §6 bullet 3: a cell where σ₁₃ and σ_s differ (a
  changed cell of that change: by `changedField_of_not` it lies in its toggle mask) is on none of the origin
  curves of stages s, s + 1, s + 2 — the fields `gamma_zero`, `next_gamma_zero`, `companion_zero` of the
  admissibility of [S10] with `lapIter_succ'` and the reviewed confinement `gammaCells_succ_subset`. Same
  hypotheses as [S10], which it uses. ✓
- **[S12] `stage13Alternative_return_le_nine`** — §6 bullet 4: s ≤ 9. Uses [S8] (s < 13), the existence of a
  cell where σ₁₃ ≠ σ_s (from [S7] and σ_s = σ′: "at least one cell changes"), [S11], untouchedness
  (`not_gammaCell_iff`) and iteration (`iter_symbol`, `lapIter_add`). Hypotheses exactly those of [S11]. ✓
- **[S13] `stage13Alternative_return_mod_four`** — §6 bullet 5: s % 4 = 1 from the axis-column symbol flux
  (`axis_column_symbol_flux_emod_four` at 13 and at s) and `stage13Change_half_column` at column 0. Hypotheses
  σ_s = σ′ and V_s = V₁₃ only: the proof uses no oddness (the flux identity holds at every stage), so its
  absence is right; the conclusion implies oddness anyway. The Nat/Int conversion (§6 "Handle the Nat/Int
  modulo conversion explicitly") is a proof obligation: the flux identity is in `Int` (`(k : Int) % 4`), the
  conclusion in `Nat`. ✓
- **[S14] `stage13Alternative_return_visited_nine`** — §6 bullet 6: V₉ = V₁₃ from s ≤ 9 and V_s = V₁₃ by
  monotonicity of visited sets along actual return times (`visited_mono_le`, `W_returnTime_visited`, return
  times monotone). It uses neither σ_s = σ′ nor oddness, and states neither (its name, not its statement,
  mentions the alternative). Independent content: the sandwich V_s ⊆ V₉ ⊆ V₁₃ = V_s. ✓
- **[S15] `stage13Alternative_return_window`** — §6's display, verbatim. Its four conjuncts are [S8], [S12],
  [S13], [S14]; none of them is proved from O1 or from the final exclusion (§6 last paragraph), and module 2
  cannot name them (it does not import module 3). ✓

## Module 3 — O1 and the final exclusion (commission §7, §8, §3)

- **[S16]–[S18]** — §7's three list facts, verbatim: (2, 2) ∉ blankCore, (2, 2) ∉ blankRing,
  (2, 2) ∈ blankLap10Trace.map HalfEdge.cell. They are the only goals closed by `decide` (§7 "Ordinary
  kernel-checked decide on the isolated literal-list membership goals is permitted"). Types: `blankCore`,
  `blankRing : List Cell`; `blankLap10Trace : List LatticeHalfEdge` (printed statements). ✓
- **[S19] `visitedIter_nine_blank_two_two`**, **[S20] `visitedIter_thirteen_blank_two_two`** — §7 "Derive the
  two visitedness values", from `visitedIter_nine_blank` (∀ x, V₉ x = true ↔ x ∈ blankCore ∨ x ∈ blankRing) and
  `visitedIter_thirteen_blank` (∀ x, V₁₃ x = true ↔ x ∈ blankCore ∨ x ∈ blankRing ∨ x ∈ List.map HalfEdge.cell
  blankLap10Trace) applied as theorems, with [S16]–[S18]. ✓
- **[S21] `visitedIter_nine_ne_thirteen_blank`** — O1, §7's display. ✓
- **[S22] `stage13Alternative_not_return_pointwise`** — §8's pointwise form, verbatim; the visited-set
  hypothesis is visible. ✓
- **[S23] `stage13Alternative_not_return`** — §3's principal target, verbatim. ✓

## The statement file's provenance claims

Checked line by line against the commission: [S2] §4 display; [S1] §4 "Retain the stronger…"; [S3] §4 general
corollary; [S4], [S5] §5 bullets 1–2; [S6] §5 display; [S7] §5 "Exclude s = 13 separately"; [S8] the window's
first conjunct; [S9]–[S14] the six bullets of §6 in their order (BlankReturnDataEq; the actual-history change;
the three origin curves; s ≤ 9; s % 4 = 1; V₉ = V₁₃); [S15] §6 display; [S16]–[S18] §7 list facts; [S19], [S20]
§7 "Derive the two visitedness values"; [S21] §7 display (O1); [S22] §8 pointwise form; [S23] §3 principal
target. All correct. The note on `(hb : BlockAligned σ₀)` versus `BlockAligned σ₀ →` is correct (same term; the
conformance file closes the literal text too).

## What the statements do not say (and must not)

None states exclusion of σ′ at every return regardless of visitedness, exclusion of every certified alternative,
`OddBlankReturnDataInjective`, determination on R, or the absence of all collisions (§3). None mentions another
stage index than 13 and 9 (the stage indices s + 1, s + 2 in [S11] are of the variable s), another alternative or
another witness cell. V₁₄ = V₁₃ and the single-pass remark (§9 last paragraph) appear nowhere.
