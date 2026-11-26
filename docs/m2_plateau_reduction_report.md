# M2 plateau reduction — report

Branch `lean/m2-plateau-reduction-2026-11-25`, from `d63245ca9a05aa0c9576e9ae7a532f96d553237b`. Commission:
`docs/m2_plateau_reduction_instruction_verbatim.md`; the author's later clarification on the conditional corollary is
quoted in the completion record. Evidence: `docs/m2_plateau_reduction_evidence/` (paths below are relative to it).
Process, parties, failures and reruns: `docs/m2_plateau_reduction_completion_record.md`. The Lean modules (proved to
statements that the orchestrating session, Claude Fable 5.2, fixed before the work), the verifier stage, the verifier
run of record and the theorem correspondence table are the subagent's (Claude Opus 5.5); this report was written by
the orchestrating session and checked by the subagent.

Notation, unchanged from the integrated modules: `T i` is the time of the `i`-th blank LLRR return; `V_i` is the
stored visited set `visitedIter i Parity.blank emptyVisited`; `A(t) = area llrr t` is the size of the inclusive
footprint (the cells occupied at times `0, …, t`); `H4 m`, `H8 m` are the first times at which the four-, eight-colour
area reaches `m`; `tour`, `start`, `finish`, `zeroGap` and `Z` are those of the growth clock.

## Summary

1. **Proved** (kernel-checked by the pinned Lean 4.34.1; foundations `propext`, `Classical.choice`, `Quot.sound`
   only). The plateau correspondence: for a rank `m ≥ 1` and a positive return `i`, lying in the run
   `tour (H4 m) + 1 ≤ i ≤ tour (H4 (m+1))`, having area `m`, and having the stored visited set of the `m`-cell
   footprint are equivalent; the run's end points are returns (`finish (H4 m) = T a_m`, `start (H4 (m+1)) = T b_m`,
   proved). Every two returns `i < j` with one stored visited set lie in one such run, that of `m = A(T i)`, with
   `T j − T i ≤ zeroGap m`; the corollary for distinct odd returns satisfying `BlankReturnDataEq` is conditional only. Unconditionally:
   `zeroGap m < 2*m*4^m` for `m ≥ 1`; `Z 0 = 0` and `3*Z n < 8*n*4^n` for `n ≥ 1`; `H4 (n+1) ≤ H8 (n+1) ≤ 4*n*4^n`
   for every `n`; `t < 4*A(t)*4^A(t)` for every `t`. And the reductions between four OPEN polynomial properties
   (equal-visited bound, gap bound, zero-work bound, time–area bound), with their constants and exponents.
2. **Targets not achieved: none.** All 35 statements fixed before the work are proved exactly as fixed. Three
   reductions (6A, 6B, 6C of the commission) are proved for every exponent, which is stronger than the commissioned
   "exponents at least one"; 6D carries `p ≥ 1`.
3. **Zero, empty and singleton cases** (section 2.2). Rank 0 and return 0 are outside the correspondence by its
   hypotheses (`m ≥ 1`, `i > 0`); `Z 0 = 0` is separate from the strict bound on `Z`, which needs `n ≥ 1`; the
   first-hit bound includes `n = 0`. For a rank `m ≥ 1`, the run is empty exactly when ranks `m` and `m+1` are
   discovered in one tour (then no positive return has area `m`), a single return when `a_m = b_m` (zero duration), a
   proper interval when `a_m < b_m` (positive gap). `zeroGap m = 0` holds in the empty AND the singleton case: it does not
   mean that the interval of returns is empty.
4. **Exponent losses** (section 2.5). A bound `C*m^q` on each plateau gives the cumulative bound `C*n^(q+1)`: one
   exponent is lost, by summation, and nowhere else. Every other direction keeps the exponent; the constant changes
   once (`B` to `2*B+2`), and `p ≥ 1` is needed once, to absorb the linear term of the crossing clock. The three
   existential properties are equivalent; the exponent is not preserved round trip.
5. **Still open, and unchanged.** No polynomial property is proved or refuted: the milestone reduces open
   properties to one another. Determination on R is neither proved nor refuted.
6. **Verification reproduced, and limits** (section 5). Repository verifier: PASS, with the earlier Parity and
   growth-clock outputs byte-identical to the previous milestone's. Focused nanoda audit of the new declarations and
   their dependency closure: 3,685 declarations checked, no errors — run by the orchestrating session, not by an
   independent party. The independent Codex review of the previous integration is known here only through the
   author's statement; it does not cover the new results.

## 1. The appended corrections

The section "Review corrections, appended on 2026-11-25 by the M2 plateau-reduction milestone" now ends
`docs/m2_growth_clock_integration_report.md`. The report as committed in `d63245ca` (47,242 bytes, sha256
`2332055623cb97806fa2887d6a681be21262f26c063651b5bc8df50be0266bf7`) is its exact prefix; the commit is not amended.
The section records the three corrections of the commission and attributes them to the independent Codex review, as
the author reported it; neither Claude party took part in that review or has seen its material.

- **(a) Logical implication.** The unqualified "Neither implies the other" (Summary item 4 and section 4) is
  withdrawn and replaced by the commission's sentence: "No implication in either direction is established by the
  reviewed results." The exponential counting argument yields no polynomial bound; that establishes neither logical
  independence nor the absence of another argument.
- **(b) Boundary conditions and exponents.** `Z(n) < (8/3)·n·4^n` needs `n ≥ 1`, and `Z(0) = 0` is stated
  separately; the plateau correspondence is stated for ranks `m ≥ 1` and positive returns `i > 0`; absorbing the
  linear term of the crossing clock needs `p ≥ 1`; the equivalence of (EV) with a power-law lower bound on the
  footprint is existential over the exponents and does not preserve the exponent (`O(m^q)` per plateau gives
  `O(n^(q+1))` cumulative work).
- **(c) Collision scope.** "every `BlankReturnDataEq` pair" is qualified as "every distinct odd collision pair"; the
  general equal-visited statement carries its index hypotheses (`i < j`, `V_i = V_j`).

They qualify paper statements; they do not repair a defect in the integrated Lean proofs. The section quotes every
affected sentence with its line number (30 tagged quotations). `correction/` holds every version, the subagent's
quotation checks and the append record; the session's own quotation checks are in `orchestrator_checks/`.

*Not appended, and why.* While drafting, the subagent found one further inexact sentence in the committed report:
section 3.2, paper step 2 (line 178) concludes `V_a = V_b` for `a = tour(H4 m)+1` and `b = tour(H4(m+1))` without
requiring `a ≤ b`. When both discoveries fall in one tour, `a = b + 1` and the run is empty; the step's use in step 3
is unaffected, because an empty gap is 0. The commission names three corrections and attributes them to the Codex
review, so this observation of ours is recorded here and not in that section; the case distinction is now exact in
Lean (2.2 below). The withdrawn or qualified sentences also stand, unchanged, in the frozen evidence files of the
previous milestone (`docs/m2_growth_clock_integration_evidence/paper_audit/`), which are not edited; the appended
section is the correction of record.

## 2. Newly proved: the plateau reduction

Three new modules under `TurmiteLean/Highways/Plateau/`, namespace `TurmiteLean.Highways.Plateau`: `Geometry.lean`
(434 lines), `Exponential.lean` (159), `Polynomial.lean` (262). No existing module, definition or theorem statement
was changed. Exact statements, hypotheses and helper lemmas: `theorem_correspondence.md`.

### 2.1 Names, endpoint identities and the canonical footprint

For a rank `m`: `firstReturn m := tour (H4 m) + 1` (a_m), `lastReturn m := tour (H4 (m+1))` (b_m) and
`footprint m := sites llrr (H4 m)` (D_m). `footprint m` is a mathematical canonical presentation of a set of cells —
the integrated duplicate-free list of the cells occupied at the times `0, …, H4 m`. It is not an additional M6 input
and not an executable construction from stored data.

- `finish_eq_T_firstReturn : finish (H4 m) = T (firstReturn m)` and
  `start_eq_T_lastReturn : start (H4 (m+1)) = T (lastReturn m)`, for every `m`: proved, by unfolding the definitions
  of `finish`, `start` and the recursion `T (i+1) = T i + L i` at a variable index; not assumed.
- `zeroGap_eq : zeroGap m = T (lastReturn m) - T (firstReturn m)` (natural subtraction), for every `m`.
- `footprint_nodup` (every `m`), `footprint_length` (`m ≥ 1`: exactly `m` entries), `mem_footprint` (every `m`:
  membership is the inclusive footprint `Seen llrr (H4 m)`).

### 2.2 The plateau correspondence, and the zero, empty and singleton cases

`plateau_correspondence`: for every rank `m ≥ 1` and every POSITIVE return `i > 0`, the three conditions

- `firstReturn m ≤ i ∧ i ≤ lastReturn m`,
- `area llrr (T i) = m`,
- `∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ footprint m`

are pairwise equivalent (`area_eq_iff_mem_interval`, `area_eq_iff_presented`). The inclusive footprint (`Seen`,
`sites`, `area`) and the stored, strict visited history (`visitedIter`) stay distinct: they are related only through
`VisitedBridge.seen_at_return`, with its hypothesis `0 < i`. The set equality is derived from the growth of the
footprint together with the exact lengths of two duplicate-free lists, not from equal cardinalities alone.

- **Return 0 and rank 0.** One direction needs no positivity of the return: every `i` in the run has area `m`
  (`area_of_mem_interval`). The converse and the third condition carry `0 < i`. Return 0 is outside every run by
  definition (`firstReturn m ≥ 1`); on paper, by the definitions, its inclusive area is 1 (`T 0 = 0`, and the
  footprint at time 0 is the origin alone), while its stored visited set does not contain the origin ([V4] of
  `VisitedBridge`) — the reason the hypothesis is there. No Lean statement of this milestone states these facts about
  return 0: the statements that need a positive return carry `0 < i`, and `equal_visited_same_plateau` derives it.
  The length of `footprint m` is `m` for `m ≥ 1` (`footprint_length`); on paper `footprint 0` is the origin alone, of
  length 1. The endpoint identities, `zeroGap_eq`, `footprint_nodup`, `mem_footprint` and `zeroGap_eq_zero_iff` hold
  for every `m`.
- **Empty run, a_m > b_m.** `firstReturn_le_lastReturn_succ`: `firstReturn m ≤ lastReturn m + 1` for `m ≥ 1`.
  `empty_iff_same_tour` (`m ≥ 1`, as for every case lemma below): `lastReturn m < firstReturn m` exactly when
  `tour (H4 (m+1)) = tour (H4 m)` — both discoveries in one tour. `empty_no_return`: then no positive return has area `m`.
- **Singleton, a_m = b_m.** `singleton_return`: `zeroGap m = 0`, and the positive returns of area `m` are exactly
  `i = firstReturn m` — one return, zero duration.
- **Proper interval, a_m < b_m.** `proper_interval`: `0 < zeroGap m`, `T (firstReturn m) < T (lastReturn m)`, both
  end returns have area `m`, and their stored visited sets are equal.
- **The warning.** `zeroGap_eq_zero_iff` (every `m`): `zeroGap m = 0 ↔ lastReturn m ≤ firstReturn m`. A zero gap is
  the empty case OR the singleton case; it does not mean that the interval of returns is empty.

### 2.3 Equal-visited pairs, and the conditional corollary

- `presenting_length`: for `i > 0`, every duplicate-free list presenting `V_i` has length `area llrr (T i)`.
- `equal_visited_same_plateau`: for arbitrary `i < j` with `V_i = V_j` (equality of the two stored functions), with
  `m = area llrr (T i)`: `0 < i` — derived from the library's `equal_visited_returns_index_pos`, not assumed —
  `1 ≤ m`, `area llrr (T j) = m`, both returns lie in `firstReturn m … lastReturn m`, `footprint m` presents both
  stored visited sets, and `T j - T i ≤ zeroGap m`.
- `odd_collision_same_plateau`, the conditional corollary: given distinct odd returns `i ≠ j` satisfying
  `BlankReturnDataEq i j`, there is a rank `m ≥ 1` with both returns positive, of area `m`, in the run of `m`, with
  `footprint m` presenting both stored visited sets and `T j - T i ≤ zeroGap m ∧ T i - T j ≤ zeroGap m`. It is
  conditional only: it establishes neither the existence nor the absence of such a collision and neither proves nor
  refutes determination on R. Only the visited-set conjunct of `BlankReturnDataEq` enters the proof; the two oddness
  hypotheses match the determination target and are not used.

### 2.4 Unconditional exponential bounds

These bound actual durations and discovery times. They are not the older bounded-representative theorem.

- `zeroGap_lt`: for `m ≥ 1`, `zeroGap m < 2 * m * 4 ^ m` (zero in the empty and singleton cases; otherwise the
  library's `equal_visited_returns_duration_lt` at the two end returns, with `footprint m` as the presenting list).
- `Z_zero : Z 0 = 0`, and `three_Z_lt`: for `n ≥ 1`, `3 * Z n < 8 * n * 4 ^ n` — the division-free form of
  `Z(n) < (8/3)·n·4^n`; at `n = 0` it would read `0 < 0`. (Helper, every `n`: `3 * Z n + 3 * n ≤ 8 * (n * 4 ^ n)`.)
- `first_hits_le`: for every `n`, zero included, `H4 (n+1) ≤ H8 (n+1) ∧ H8 (n+1) ≤ 4 * n * 4 ^ n`. For `n ≥ 1` the
  carrier is the eight-colour footprint at the last time `s` before the hit; every earlier time lies in it by
  definition, it has exactly `n` cells, `confined_prefix` gives the strict `s < 4*n*4^n`, and `H8 (n+1) = s + 1`
  turns it into the non-strict bound. At `n = 0`, `H8 1 = 0`, proved without evaluation. `H4 ≤ H8` comes from
  `physical_offset`.
- `time_lt_area_exp`: for every physical time `t`, `t < 4 * area llrr t * 4 ^ area llrr t`.

Read through logarithms — a paper consequence, not formalised, and no real-analysis dependency was added —
`A(t) + log₄ A(t) > log₄ t − 1` for `t ≥ 1`: the area grows at least logarithmically.

### 2.5 The polynomial reduction

Four predicates, stated transparently (a positive natural constant with a bound at every argument):
`EqualVisitedBound q` (any two returns `i < j` with `V_i = V_j` are at most `C * D.length ^ q` apart, for every
duplicate-free list `D` presenting `V_i`), `GapBound q` (`zeroGap m ≤ C * m ^ q` for `m ≥ 1`), `ZeroWorkBound p`
(`Z n ≤ B * n ^ p` for every `n`), `TimeAreaBound p` (`t ≤ K * area llrr t ^ p` for every `t`). The explicit-constant
lemmas track what each direction does:

| Lean theorem | from | to | constant | exponent | condition |
|---|---|---|---|---|---|
| `gap_of_equalVisited` | equal-visited bound | gap bound | same `C` | same `q` | none |
| `equalVisited_of_gap` | gap bound | equal-visited bound | same `C` | same `q` | none |
| `zeroWork_of_gap` | gap bound | zero-work bound | same `C` | `q` becomes `q+1` | none |
| `gap_of_zeroWork` | zero-work bound | gap bound | same `B` | same `p` | none |
| `timeArea_of_zeroWork` | zero-work bound | time–area bound | `2*B+2` | same `p` | `1 ≤ p` |
| `zeroWork_of_timeArea` | time–area bound | zero-work bound | same `K` | same `p` | none |

As predicates: `equalVisitedBound_iff_gapBound` (6A), `gapBound_imp_zeroWorkBound` (6B: `GapBound q →
ZeroWorkBound (q+1)`), `zeroWorkBound_imp_gapBound` (6C) — all three for EVERY exponent, which is stronger than the
commissioned "exponents at least one" — and `zeroWorkBound_iff_timeAreaBound` (6D) for `p ≥ 1`.
`polynomial_bounds_equivalent` (6E): the three existential properties `∃ q ≥ 1, EqualVisitedBound q`,
`∃ p ≥ 1, ZeroWorkBound p` and `∃ p ≥ 1, TimeAreaBound p` are equivalent.

**Exponent losses.** One place loses an exponent: summing a bound `C*m^q` on each plateau over the ranks `1, …, n`
gives `C*n^(q+1)`. So an equal-visited exponent `q` gives a time–area exponent `q+1`, while a time–area exponent `p`
gives an equal-visited exponent `p`: the round trip returns `q+1`, not `q`. The equivalence 6E is existential over
the exponents; it does not preserve the exponent of the plateau-duration bound. `p ≥ 1` is needed exactly once, to
absorb the linear term `2n` of `sharp_zero_area` into `n^p`. `TimeAreaBound p` is a positive-power lower bound on
the visited area; it is not an exact growth law, not a two-sided Θ statement and not the conjectured 7/12 exponent.

## 3. Inherited, not reproved

- **From the integrated growth clock** (previous milestone): `bracket`, `rank_rises`, `zero_gap_flat`, `hit_spec`,
  `hit_exact`, `hit4_first`, `attainable`, `mono`, `increment`, `mem_sites`, `distinct`, `fast_parity`,
  `physical_offset`, `confined_prefix`, `discoveries_plus_zero`, `sharp_zero_area`, and
  `VisitedBridge.seen_at_return`.
- **From the library of the baseline:** `equal_visited_returns_duration_lt` (the exponential duration bound for two
  returns with one stored visited set), `equal_visited_returns_index_pos`, `returnTime_lt_of_lt`, `returnTime_ge`,
  `atOrigin_W_returnTime`, and the definition `BlankReturnDataEq` with `blankReturnDataEq_iff`.

The new proofs add no dynamical content to these: the plateau reduction is geometry of indices, list reasoning and
arithmetic on top of them.

## 4. Still open, and unchanged

- **The polynomial bound.** None of the four predicates is proved or refuted, at any exponent. The milestone proves
  reductions between open properties. The unconditional bounds of 2.4 are exponential and give none of them.
- **Determination on R.** Unchanged: neither proved nor refuted. The corollary of 2.3 is conditional and asserts no
  pair. No implication in either direction between determination and a polynomial bound is established.
- The tour-count and return-index forms of the previous report ((PE) and (ML)) are outside this milestone, as
  commissioned; no M5 source was fetched.

## 5. Verification, preservation and limits

- **Repository verifier** (`scripts/verify_parity.sh`; one run, the run of record, `verify_parity_output.txt`,
  21:16:57–21:20:09 GMT by the stamps of its output file; the subagent's clock readings around the run are 21:16:44
  and 21:20:52): PASS. 235 Parity, 9 growth-clock and 3 plateau modules compiled. The five outputs of the
  earlier stages are byte-identical to the previous milestone's — `theorem_statements.txt` (6,602 signatures),
  `kernel_axiom_audit.txt` (11,354 records), `toolchain.txt`, `highways_theorem_statements.txt` (88 signatures),
  `highways_kernel_axiom_audit.txt` (419 records) — so every prior Parity and growth-clock signature and kernel
  record is preserved; the verifier's own step reports all 548 baseline signatures and 1,198 baseline kernel records
  preserved. New: `plateau_theorem_statements.txt` (the 62 public declarations) and
  `plateau_kernel_axiom_audit.txt` (106 constants by defining module, private and auxiliary ones included:
  88 rest on `propext`, `Classical.choice` and `Quot.sound`, 15 on `propext` and `Quot.sound`, 1 on `propext`,
  2 on none). The verifier edit is additive (numstat 45 3: three lines replaced by four extended ones, and 41 new
  lines); it protects 75 archive directories, the previous milestone's evidence now among them. Refusal rehearsal on a scratch replica:
  88 of 88 cases as expected.
- **Conformance.** The 35 propositions that the orchestrating session fixed before the work
  (`orchestrator_checks/targets_fixed.lean.txt`) are closed, verbatim, by the theorems of the agreed names, in the
  subagent's run (`phase2/conform_out.txt`, which also compares the printed types with the session's fixed output)
  and in the session's own (`orchestrator_checks/conform_orch_out.txt`), which also shows by `rfl` that the seven
  definitions equal the fixed text. The session read the three modules in full: no hypothesis beyond those of the
  fixed statements, and no evaluation of the walk beyond its initial state and rank zero. The subagent's scan
  (`phase2/scan.txt`) lists every `decide`, `rfl`, `simp` and `omega` of the modules with its line and what it
  proves; those at a numeral index are the initial state, rank zero or the first hit of rank one.
- **Focused nanoda audit** (`nanoda/README.md`): a fresh build of the 167-module closure, exported by the reviewed
  lean4export and checked by the reviewed nanoda binary under the reviewed policy: `Checked 3685 declarations with
  no errors` — the 106 constants that the three modules define, with their complete dependencies (288 constants of
  the growth-clock modules, 848 of the library, 2,443 of Lean's core). The export roots equal the verifier's audit
  list; no compiler helper had to be excluded (the modules define none); the audited sources are the working-tree
  files; read-back matched all 3,685 records; four controls behaved as required. It was run by the orchestrating
  session, not by an independent party.
- **Inherited, not reproduced here.** The Codex nanoda audit of `d16bdf03` (18,350 declarations of the library and
  their dependencies; its 93 compiler-generated `._unsafe_rec` partial helpers were not checked,
  `docs/m6_nanoda_audit_record.md`); the previous milestone's focused audit of the growth-clock modules; and the
  independent Codex review of that integration, which this milestone knows only through the author's statement in
  the commission. None of them covers the declarations of this milestone. Neither Claude party took part in the
  Codex audit of `d16bdf03` or in the Codex review of the integration, or reproduced their proof checks.
- **Preservation.** Against the hash lists taken before any work (the session's script, its run of 22:37:27 GMT,
  `process/check_before_final_placement_output.txt`): of the 5,850 tracked files, 5,848 are unchanged
  and the two others are the authorised changes — `docs/m2_growth_clock_integration_report.md`, by append only
  (its first 47,242 bytes are the committed file), and `scripts/verify_parity.sh`; the 5,214 tracked files of the
  98 directories under `docs` are unchanged; the author's 1,514 untracked files are unchanged; `Turmites` and
  `vant-hunts` were not touched; toolchain and dependencies are unchanged; the M5 was not contacted.
- **Limits.** The remarks on return 0 and on `footprint 0` in 2.2 and the logarithmic reading in 2.4 are paper
  statements, not Lean statements. The nanoda audit is not independent, and executable behaviour is not audited. No stage evaluation,
  trajectory search, simulation, Golly run or empirical measurement was made, and the open polynomial bound was not
  attempted.
- **An error found in the previous milestone's evidence.** Its nanoda README splits that audit's 3,766
  declarations into 417 new, "805" library and "2,544" core constants (lines 14-15, repeated in line 47); the split
  is 417, 806 and 2,543 (one private library constant,
  `_private.TurmiteLean.Parity.FiniteSupport.0.TurmiteLean.Parity.dedup.match_1.splitter`, was counted with the
  core). The total and every check are unaffected; the committed file is not changed (`nanoda/README.md`, last
  section but one).

## Review corrections, appended on 2026-11-26 by the M2 plateau-separation audit

The first 22,822 bytes of this file, everything above this section, are the report as committed in `f0f5a9ca940f980b51dc50a51460be5b7a199099`, unchanged byte for byte (sha256 `2c2488c283c24a117819fc5505be0beec3bd4a2c546b937bcf85f7e9b83b751d`). This section is appended after them, on the branch `docs/m2-plateau-separation-audit-2026-11-25`; the commit `f0f5a9ca` is not amended, and nothing above is rewritten. It records correction (b) of the commission of the M2 plateau-separation audit, recorded verbatim in `docs/m2_plateau_separation_audit_instruction_verbatim.md`; corrections (a) and (c) are appended to `docs/m2_growth_clock_integration_report.md`. The Lean file `TurmiteLean/Highways/Plateau/Polynomial.lean` is not changed.

Tags: [R:n] is line n of the report above; [CS:n] is line n of `docs/m2_plateau_separation_audit_instruction_verbatim.md` (line n of the commission is line n+6 of that record); [M2:p:n] is line n of the file p of the repository at `f0f5a9ca`; [RJ:n] is line n of the byte copy of the review's `RESULT.json`, `docs/m2_plateau_separation_audit_evidence/codex_review_RESULT.json`, described in the section appended to `docs/m2_growth_clock_integration_report.md`. A text in curly quotation marks or in backticks immediately before a tag is verbatim from that line.

### (b) Exponent-zero scope

The commission asks for a correction of the unqualified open-at-every-exponent wording, “including the corresponding docstring in Polynomial.lean. Leave that Lean file unchanged.” [CS:52]

*TimeAreaBound 0 is false.* The definition is `def TimeAreaBound (p : Nat) : Prop := ∃ K : Nat, 0 < K ∧ ∀ t : Nat, t ≤ K * area llrr t ^ p` [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:64]. At p = 0 the power `area llrr t ^ 0` is 1 for every t, so `TimeAreaBound 0` asserts a natural number K with 0 < K and t ≤ K for every natural t. Taking t = K + 1 gives K + 1 ≤ K, which is false; hence `TimeAreaBound 0` is false. This is the commission's argument, “its definition would give a constant K such that t ≤ K for every natural t; taking t = K+1 contradicts it.” [CS:54] It is arithmetic on the definition at a variable K (the condition 0 < K plays no part); no stage is evaluated. It is a paper statement here, not a theorem of the repository.

*The wording it corrects, every place found.* In the report:

- Summary item 1: “And the reductions between four OPEN polynomial properties” [R:25];
- Summary item 5: “**Still open, and unchanged.** No polynomial property is proved or refuted: the milestone reduces open” [R:40] “properties to one another.” [R:41];
- section 4: “None of the four predicates is proved or refuted, at any exponent.” [R:210] and “reductions between open properties.” [R:211];
- section 2.5, a description that holds only for p ≥ 1: “`TimeAreaBound p` is a positive-power lower bound on” [R:192] (at p = 0 the predicate bounds t by a constant and says nothing about the area).

In the docstrings of `TurmiteLean/Highways/Plateau/Polynomial.lean` (the file is unchanged):

- the module docstring: “**The four predicates are OPEN properties.**” [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:11] and “**Still open.** Each of the four predicates, at every exponent;” [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:42], with the description “`TimeAreaBound p` is a positive-power lower bound on the visited area” [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:36];
- the docstring of `TimeAreaBound`: “positive-power lower bound on the visited area, not an exact growth law, not a two-sided Θ statement and not the” [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:62] and “conjectured 7/12 exponent. An OPEN property. -/” [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:63];
- the docstrings of the other three predicates, which call each of them open without an exponent condition: “property: it is neither proved nor refuted here. -/” [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:51] (`EqualVisitedBound`), and “An OPEN property. -/” for `GapBound` [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:57] and for `ZeroWorkBound` [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:59].

As records of what the milestone proved, “None of them is proved or refuted here, and nothing in this module asserts that one of them holds.” [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:13] and the sentence of [R:210] are accurate: no theorem of the milestone proves or refutes a predicate. What fails is the qualification “open” at every exponent, under “Still open” and with “at any exponent” / “at every exponent”: at exponent 0, `TimeAreaBound` is refuted by the argument above.

*Corrected, on paper.* `TimeAreaBound 0` is false. The commissioned existential equivalences concern exponents at least one: `((∃ q : Nat, 1 ≤ q ∧ EqualVisitedBound q) ↔ (∃ p : Nat, 1 ≤ p ∧ ZeroWorkBound p)) ∧` [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:227] and `((∃ p : Nat, 1 ≤ p ∧ ZeroWorkBound p) ↔ (∃ p : Nat, 1 ≤ p ∧ TimeAreaBound p)) ∧` [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:228] (`polynomial_bounds_equivalent`), with `theorem zeroWorkBound_iff_timeAreaBound (p : Nat) (hp : 1 ≤ p) : ZeroWorkBound p ↔ TimeAreaBound p := by` [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:216]; the falsity of `TimeAreaBound 0` does not touch them. The reductions that the report says are proved for every exponent, [R:28] and [R:183], are proved for every exponent and are unaffected. The open question that the report means is the existential one, whether `∃ p ≥ 1, TimeAreaBound p` (equivalently either other existential property of `polynomial_bounds_equivalent`) holds; no reviewed result proves or refutes it. This correction makes no claim about any individual positive exponent. It changes no proved theorem and establishes no positive-exponent polynomial bound.

*The other three predicates at exponent 0.* At exponent 0, `EqualVisitedBound 0` asks for a C > 0 bounding T j − T i for every pair i < j with equal stored visited sets (every `D.length ^ 0` is 1); `GapBound 0` for a C > 0 with zeroGap m ≤ C for every m ≥ 1; `ZeroWorkBound 0` for a B > 0 with Z n ≤ B for every n. In each the bounded quantity is a duration, or a sum of durations, of the walk, not the free variable itself, so the argument above does not apply to them and neither proves nor refutes them. The proved reductions at exponent 0 do not transfer the falsity either: `theorem equalVisitedBound_iff_gapBound (q : Nat) : EqualVisitedBound q ↔ GapBound q := by` [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:197], `theorem zeroWorkBound_imp_gapBound (p : Nat) : ZeroWorkBound p → GapBound p := by` [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:210] and `theorem gapBound_imp_zeroWorkBound (q : Nat) : GapBound q → ZeroWorkBound (q+1) := by` [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:205] relate the three among themselves and to `ZeroWorkBound 1`; the step from a time–area bound, `theorem zeroWork_of_timeArea (p K : Nat) (h : ∀ t : Nat, t ≤ K * area llrr t ^ p) :` [M2:TurmiteLean/Highways/Plateau/Polynomial.lean:177], has at p = 0 a premise now known to be false, and gives nothing. This correction therefore asserts nothing about the status of the other three predicates at exponent 0: neither that they are open nor that they are false.

Two further module docstrings carry open-wording without an exponent condition: “**Still open.** Every polynomial bound on the plateau durations, and determination on R: nothing here decides either.” [M2:TurmiteLean/Highways/Plateau/Geometry.lean:47] and “**Still open.** Every polynomial bound; the bounds here are exponential.” [M2:TurmiteLean/Highways/Plateau/Exponential.lean:40]. They are outside the commission's naming and are not corrected here; the argument above concerns `TimeAreaBound` only.

*The Codex review.* The record of the independent Codex review of `f0f5a9ca` is in the section appended by this audit to `docs/m2_growth_clock_integration_report.md`, under (c); the one fact of it that concerns this correction is that the review “checked the exponent-zero counterstatement in an isolated review file.” [CS:62], recorded in the review's JSON as `"zero_exponent_counterstatement_lean_checked": true,` [RJ:14].

This section was drafted by the subagent of the M2 plateau-separation audit (Claude Opus 5.5) and checked by its quotation script: every quotation above stands at the stated line of the stated file. The orchestrating session (Claude Fable 5.2) reviewed it, made two edits (the date in the heading and the path of the byte copy) and checked the quotations with its own script.
