# The stage-13 reachability exclusion: stage13Alternative is not a second return (m6-stage13-reachability-exclusion)

**Status.** Kernel-checked in Lean 4.34.1 (core and Std only): 23 theorems whose statements were fixed
in advance from the commission, and 15 helper lemmas, in three new modules, all within the standard
foundations; the registered verifier passed in both its runs (the second after an amendment of the
modules' doc-comments, which changed no statement, proof, name or import). The principal exclusion is
`stage13Alternative_not_return` (Stage13ReachabilityExclusion.lean:73):

```
¬ ∃ s : Nat, s % 2 = 1 ∧ lapIter s blank = stage13Alternative ∧
    visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited
```

The visited-set equality is a hypothesis of this statement: the alternative is the field of no odd
blank return that has the visited set of return 13. For a return before 13 with another visited set
nothing is claimed; the returns from 13 on are excluded without that hypothesis (§1). The historical
paper verdict C of the reachability audit stays intact; this milestone closes its remaining obligation
(O1) using the explicitly authorised comparison of the reviewed lists blankCore, blankRing and
blankLap10Trace at the witness cell (2, 2).

## §1 The statements

General chronological theorem (commission §4; no oddness, reflection, visited-set, admissibility or
certificate hypothesis): `returns_changed_even_cell` (ReturnChronology.lean:65)

```
∀ (σ₀ : SymbolField), BlockAligned σ₀ → ∀ (i j : Nat), i < j →
  (∀ x, rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x)) →
  ∃ x : Cell, lapIter j σ₀ x ≠ lapIter i σ₀ x ∧ parity (lapIter i σ₀ x) = 0
```

The stronger `returns_even_cell_raised` (ReturnChronology.lean:43) has, for the same cell,
lapIter j σ₀ x = lapIter i σ₀ x + 1 in place of the inequality; the corollary
`not_later_return_of_changed_odd` (ReturnChronology.lean:74): a field with the rotor field of return i,
all of whose changed cells are odd there, is the field of no later return of the same history.

Unconditional later-return exclusion (no visited-set and no oddness hypothesis):
`stage13Alternative_not_later` (Stage13ReturnWindow.lean:153), ∀ s : Nat, 13 < s →
lapIter s blank ≠ stage13Alternative; return 13 itself: `stage13Alternative_not_at_thirteen`
(Stage13ReturnWindow.lean:158).

Conditional window lemma, proved without O1 and without the final exclusion (its module does not
import theirs): `stage13Alternative_return_window` (Stage13ReturnWindow.lean:290)

```
∀ s : Nat, s % 2 = 1 → lapIter s blank = stage13Alternative →
  visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited →
  s < 13 ∧ s ≤ 9 ∧ s % 4 = 1 ∧ visitedIter 9 blank emptyVisited = visitedIter 13 blank emptyVisited
```

O1 at the witness (2, 2), with V_k := visitedIter k blank emptyVisited:
`cell_two_two_not_mem_blankCore` (Stage13ReachabilityExclusion.lean:37) (2, 2) ∉ blankCore;
`cell_two_two_not_mem_blankRing` (Stage13ReachabilityExclusion.lean:41) (2, 2) ∉ blankRing;
`cell_two_two_mem_blankLap10Cells` (Stage13ReachabilityExclusion.lean:46)
(2, 2) ∈ blankLap10Trace.map HalfEdge.cell; with `visitedIter_nine_blank` (BlankStage89.lean:164) and
`visitedIter_thirteen_blank` (BlankStage1213.lean:170) applied as theorems these give
`visitedIter_nine_blank_two_two` (Stage13ReachabilityExclusion.lean:51) V₉ (2, 2) = false,
`visitedIter_thirteen_blank_two_two` (Stage13ReachabilityExclusion.lean:56) V₁₃ (2, 2) = true, and
O1, `visitedIter_nine_ne_thirteen_blank` (Stage13ReachabilityExclusion.lean:60): V₉ ≠ V₁₃.

Principal exclusion: displayed above; pointwise form `stage13Alternative_not_return_pointwise`
(Stage13ReachabilityExclusion.lean:68): for odd s with V_s = V₁₃, lapIter s blank ≠ stage13Alternative.

## §2 Correspondence with the paper audit

The labels [S1]–[S23] number the 23 fixed statements in the order of the modules (the evidence file
`module_statements.txt` gives label, name, line and text): [S1]–[S3] are `returns_even_cell_raised`,
`returns_changed_even_cell` and `not_later_return_of_changed_odd`; [S4]–[S15] are the theorems of
Stage13ReturnWindow.lean named `stage13Alternative_…`, with the endings `changed_changeMask`,
`changed_odd`, `not_later`, `not_at_thirteen`, `return_lt_thirteen`, `return_dataEq`, `return_change`,
`return_changed_off_gamma`, `return_le_nine`, `return_mod_four`, `return_visited_nine`, `return_window`;
[S16]–[S21] are the six O1 theorems in the order of §1, [S22] the pointwise form and [S23] the principal
exclusion. X, W, Q, E, [C], (O1) and (R) are those of the audit report
(`docs/m6_stage13_reachability_audit_report.md`, §1, §4 and §6).

- X (no s > 13) ↔ [S1]–[S3] in general and [S4]–[S7] for σ′: `extremal_single_visit`
  (NonRepetition.lean:252) at the two return times, whose order, common origin pose and fields are
  derived by `returnTime_lt_of_lt` (BoundedReturns.lean:72), `atOrigin_W_returnTime` (Returns.lean:225)
  and `W_returnTime_symbols` (Returns.lean:199); then `changedField_of_not` (AdmissibleChange.lean:115),
  `stage13Change_changeMask_iff` (Stage13ZeroForcing.lean:128), `stage13Change_support_odd`
  (Stage13ZeroForcing.lean:101), `stage13Alternative_rotor` (Stage13ZeroForcing.lean:239) and, for
  s = 13, `stage13Alternative_ne` (Stage13ZeroForcing.lean:223); [S8] is their consequence s < 13.
- W (s ≤ 9) ↔ [S9]–[S12]: `blankReturnDataEq_iff` (ReturnDataBridge.lean:64) with
  `stage13Alternative_stageRecord` (Stage13ZeroForcing.lean:258), `collision_change_data`
  (CollisionRunConstraints.lean:88) at (s, 13), the fields gamma_zero, next_gamma_zero and
  companion_zero of `AdmissibleChange` (AdmissibleChange.lean:63), `lapIter_succ'` (Returns.lean:112),
  `gammaCells_succ_subset` (DecisionDomains.lean:90), `not_gammaCell_iff` (Companions.lean:46),
  `iter_symbol` (Transport.lean:132) and `lapIter_add` (DecisionDomains.lean:32).
- Q (s ≡ 1 mod 4) ↔ [S13]: `column_unvisited_cutoff_exists` (VisitFluxRuns.lean:102),
  `axis_column_symbol_flux_emod_four` (VisitFluxAxis.lean:52) at 13 and at s,
  `column_changedField_sum_sub` (ChangeSymbols.lean:85), `column_change_sum_emod_four`
  (ChangeParityCount.lean:215) with `stage13Change_admissible` (Stage13ZeroForcing.lean:71),
  `stage13Change_zero_of_meetsLine` (Stage13ZeroForcing.lean:84), `origin_meetsLine`
  (AxisIncidence.lean:68), and `stage13Change_half_column` (Stage13ZeroForcing.lean:165) at column
  zero; the Int congruences are turned into s % 4 = 1 in Nat by an explicit arithmetic helper.
- E (V₉ = V₁₃) ↔ [S14]: `visited_mono_le` (VisitedSet.lean:108), `W_returnTime_visited` (Returns.lean:203).
- The audit's lemma [C] (§6) is [S15], with the binder typed (`s : Nat`); its (O1) is [S21];
  "(O1) gives ¬ (R)" is [S22]/[S23].

Already proved and only applied: every reviewed declaration cited here. Newly formalised: the 23
statements and the 15 helper lemmas — X, W, Q, E and the window were paper results of the audit, O1
its open obligation.

Helper lemmas (15, each with a docstring):
`symbol_add_one_ne_self` (ReturnChronology.lean:31) ∀ a : Symbol, a + 1 ≠ a;
`parity_not_zero_and_one` (ReturnChronology.lean:35) ∀ p : Parity, p = 0 → p = 1 → False;
`symbolField_exists_ne_of_ne` (Stage13ReturnWindow.lean:49) f ≠ g → ∃ x, f x ≠ g x;
`nat_lt_three_cases` (Stage13ReturnWindow.lean:53) k < 3 → k = 0 ∨ k = 1 ∨ k = 2;
`lapIter_add_eq_of_not_gammaCell` (Stage13ReturnWindow.lean:59) for any start, a cell off the origin
curves of stages s, s + 1, s + 2 keeps its symbol for n ≤ 3 laps;
`returnTime_le_of_le_index` (Stage13ReturnWindow.lean:76) return times are monotone in the index;
`visitedIter_true_of_le` (Stage13ReturnWindow.lean:86) visited sets grow along the returns;
`visited_column_zero_cutoff` (Stage13ReturnWindow.lean:96) and `alternatingSum_column_zero_add`
(Stage13ReturnWindow.lean:102) rewrite 0 + L as L for any visited set or field;
`parity_two_mul_val_eq_zero` (Stage13ReturnWindow.lean:109) ∀ p : Parity, p = 0 → 2 * (p.val : Int) = 0;
`nat_mod_four_eq_one_of_flux` (Stage13ReturnWindow.lean:114) the Int-to-Nat step of Q;
`nat_thirteen_sub_le_three` (Stage13ReturnWindow.lean:119), `nat_add_two_eq_add_one_add_one`
(Stage13ReturnWindow.lean:123), `nat_thirteen_mod_two` (Stage13ReturnWindow.lean:127) and
`nat_nine_le_thirteen` (Stage13ReturnWindow.lean:131): arithmetic on natural numbers (a variable s or
numerals only).

## §3 What is not claimed, and what remains open

Not claimed (commission §3): exclusion of the alternative at every return regardless of visitedness;
exclusion of every certified alternative; `OddBlankReturnDataInjective` (ReturnDataInjectivity.lean:47);
determination on R; absence of all collisions. V₁₄ = V₁₃ and the single-pass remark are not formalised.
The certified counterexample `stage13_zero_forcing_counterexample` (Stage13ZeroForcing.lean:205) to
universal zero forcing remains valid: the change δ = `stage13Change` still satisfies C13, Z13, HC13 and
Cor13 and is not the zero change, and its changed field σ′ still has the rotor field and the complete
stage record of σ₁₃. The new result separates satisfaction of those static constraints from this
particular proposed actual-return realisation: δ satisfies them, and yet σ′ is the field of no return
from 13 on and of no odd return with the visited set of return 13. This is one instance; no broader
independence is claimed. Open: whether σ′ is the field of a return before 13 whose visited set differs
from that of return 13; `OddBlankReturnDataInjective`; determination on R; other admissible changes at
13; other base returns; and whether any collision exists.

## §4 Evaluation scope

`decide` closes exactly the three isolated list-membership goals [S16]–[S18] (plain `decide`) and three
closed tables over a variable Symbol or Parity; `omega` occurs only in the six arithmetic helpers, whose
statements name no history-dependent constant; the module code has no `#eval`, `#reduce`, `simp`, `rfl`,
`unfold`, `delta`, `show` or `change` (scope scan; all 14 planted-violation copies rejected). Diagnostics
of each new proof, re-elaborated alone at threshold 0: lapIter, visitedIter, lapVisited, lapSymbols,
itinerary, visitCount, W, step, returnTime, countersIter, historyParity, stageRecord, OnGamma and tiling
are unfolded in no declaration; lapIter ([S11], a helper), visitedIter ([S13]) and returnTime ([S1], a
helper) appear only in the section "def_eq heuristic for solving f a =?= f b". Opened, with the reason:
stage13Alternative to changedField (lapIter 13 blank) stage13Change in [S4], [S13] (changedField_of_not,
column_changedField_sum_sub); BlankReturnDataEq in [S9], [S10]; changeMask in [S4], [S5], [S11];
GammaCell, GammaCells, AttachedCells, CompanionCell in [S11] (admissibility, gammaCells_succ_subset);
UntouchedDuring, Untouched in a helper (iter_symbol); AtOrigin and, as a reducible structure projection,
WalkerState.symbols in [S1] (the return states at the two return times); MeetsLine, axisEdge in [S13];
BlockAligned in the six proofs that take or pass on a block-alignment proof ([S1]–[S3], [S6], [S14], one
helper), FiniteRotorSupport and FinitePorts in [S1] and two helpers; in [S16]–[S18] the literal list,
in [S18] also HalfEdge.cell, and the decidability instances, as permitted. The verifier recompiled all
235 Parity modules, re-elaborating and re-checking the reviewed proofs with whatever reductions they
contain; no claim is made that no reduction or evaluation of any kind occurred. The diagnostics cover
only the 38 new proofs; the scans are textual.

## §5 Verification and preservation

Verifier, run twice (2026-11-21 00:56:46–00:59:37 and, after the doc-comment amendment, 02:48:07–02:50:59
GMT): each run exit 0, `verify_parity: PASS`, 235 Compiled lines, 237 files scanned, 6602 signatures,
11354 kernel records, the 548 baseline signatures and 1198 baseline records preserved, no warning or
error; the two outputs, statement listings and kernel audits byte-identical (`verifier_runs.txt`).
Inclusion: the 6564 prior signatures and 11310 prior records
unchanged; added exactly the 38 declarations and 44 records (the 38 and one `_proof_1_1` per omega
helper); no record of an existing name; dependency sets within {propext, Classical.choice, Quot.sound};
failure test exit 1. Conformance: the 23 fixed texts and the commission's literal text of its section 4
closed, exit 0. Controls: five rejected proofs — a new theorem offered for its own statement with one
token changed (`s % 4 = 3` and `s ≤ 7` in the window, `13 ≤ s` in the later-return exclusion, parity
`= 1` in the general theorem, `s % 2 = 0` in the principal exclusion) — give five type mismatches, with
no watched name in any diagnostics section (a rejection, not a refutation); the companions file proves
the first three mutated propositions true. Audit report: its first 25,825 bytes equal the committed file.
Archives: 95 directories / 4,841 files identical; 1,514 untracked files identical; exactly four tracked
files changed; root verify.sh on a fresh replica: output identical to the preserved original.

Failures and reruns (each at its command's clock reading; the full list is failures_and_reruns.txt):
- 2026-11-20 23:57:12 prefix script: wrong heading assertion (all bytes matched); rerun PASS.
- 2026-11-21 00:26:32 R01: the deliberate error plus an unused-binder warning; fixed, R02 clean.
- 00:28:58 prechecks dry run 1: module-1 header text and two regex false positives; fixed, rerun PASS.
- 00:33:06 prechecks run 3: All.lean's new imports counted as module-name clashes; fixed, rerun PASS.
- 00:50:06 dry audit: a matcher from [S23]'s pattern lambda; proof rewritten, affected checks rerun.
- 00:51:18 R04: a draft importing All clashed with the placed modules (method error); scratch copy used.
- 02:43:13 doc-comment amendment (8 comment replacements), modules re-placed; verifier run 2 02:48:07: PASS.
- 02:56:29 controls gen: output directory pre-created by the subagent (method error); rerun into a new one.
- 03:10:39 diff script: difflib's junk heuristic showed an unchanged blank line as changed; fixed, PASS.
- 03:24:43–03:25:46 evidence: failures_and_reruns.txt placed before its last entries; completed, re-placed.

## §6 Checks by the orchestrating session (reproduced; evidence only read)

Reproduced by the session's own commands on the uncommitted tree, in two passes on 2026-11-21: from
01:29 GMT on the modules as first placed, and from 03:28 GMT on the final files, after the doc-comment
amendment and the second verifier run (§7). Unless a pass is named, a statement below is the result of
the second pass, and the first pass gave the same.

- State: HEAD is the baseline 4e2dbd47 and nothing is staged. Of the 5,455 baseline tracked files exactly
  four differ: `All.lean` (three import lines), `scripts/parity/TheoremStatements.lean` (38 `#check`
  lines), `scripts/verify_parity.sh` (the four prescribed edits; 6 insertions, 4 deletions) and the audit
  report (§7). The 4,841 tracked archive files and the author's 1,514 untracked files match the hash
  lists taken before the branch was created.
- Modules: all three were read line by line in the first pass. The final files are byte-identical to the
  texts that the session computed from the first ones and its eight replacements; with comments removed
  they equal the first files byte for byte, and the 38 `theorem` lines keep their numbers. Each module
  recompiled alone: exit 0, no output; a scratch copy of each with a false `example` before its last line
  reports exactly that one error. `lake build TurmiteLean.Parity.All`: exit 0, no warning or error line.
- Statements: the session fixed the 23 texts from the commission before the subagent started, and proved
  none. Its own conformance file, generated from those texts, accepts all 23 with the bare theorem names,
  and the commission's literal text of its section 4 with `returns_changed_even_cell`: the commission
  writes that hypothesis as the named binder `(hb : BlockAligned σ₀)`, the modules as `BlockAligned σ₀ →`
  (an unused binder name draws a linter warning) — the same proposition. Of the 38 declarations 4 depend
  on {propext}, 10 on {propext, Quot.sound} and 24 on all three standard axioms.
- Preservation: the statement listing and the kernel audit, regenerated into scratch in each pass, are
  byte-identical to the evidence files of the verifier run before it; the listings, the toolchain file
  and the output of the second run are byte-identical to those of the first. Against the evidence of the
  zero-forcing milestone no prior signature or record is missing or changed; added: the 38 signatures,
  and 44 records (the 38 and six `_proof_1_1`).
- Controls: the session's own five rejected proofs, generated from the fixed controls file and each
  compiled alone with diagnostics: five type mismatches, no history-dependent name in any section. Its
  own proofs of the first three mutated propositions: exit 0.
- What the proofs unfold: each of the 38 placed proofs was re-elaborated alone in a scratch namespace
  with diagnostics (threshold 0), in each pass; the outputs of the two passes agree. `lapIter`,
  `visitedIter`, `lapSymbols`, `lapVisited`, `visitCount`, `itinerary`, `W`, `step`, `returnTime`,
  `countersIter`, `historyParity`, `stageRecord`, `stageCertificate`, `blank` and `emptyVisited` are
  listed as unfolded, by elaborator or kernel, in none of the 38 outputs; `returnTime` (two proofs),
  `lapIter` (two) and `visitedIter` (one) are listed only in the section that compares two applications
  of a constant argument by argument. The three lists are listed as unfolded in the three
  list-membership proofs and nowhere else. The other project names listed as unfolded are those named in
  §4, and type abbreviations: this is the result of a listing of every name outside Lean's core in the
  38 outputs (§7), and the subagent's table agrees.
- Boundary: a text scan by the session's own script (comments removed) of the three modules, of the
  subagent's scratch Lean files (112 in the first pass, 182 in the second) and of the session's own (89,
  then 143) finds no `#eval`, `#reduce`, `native_decide`, `sorry` or `decide +kernel`, and no literal
  index other than 13 after `lapIter` or other than 13 and 9 after `visitedIter`. `decide` occurs only in
  the three list goals, in the three closed tables over a `Symbol` or `Parity` variable, in the
  subagent's one planted failing example about `Nat`, and in one positivity side goal of a toy definition
  of the session. Stage tables and theorems about them, other than the three permitted lists and the two
  permitted visited-set theorems, are named only in the subagent's two dry-run copies of the generated
  statement listing, which names every declaration of the library, and in the session's self-test copies
  (text only, never compiled) of theorems of the reviewed `Stage13ZeroForcing.lean`.
- An observation on scope. `stage13Alternative_return_mod_four` ([S13]) has no oddness hypothesis: from
  σ_s = σ′ and V_s = V₁₃ it gives s % 4 = 1. So an even s with the field σ′ and the visited set of
  return 13 is excluded as well (a short scratch proof of the session; not part of the commit). The
  modules state the principal exclusion for odd s, as commissioned; its visited-set hypothesis stays.
- Transcript: the subagent's tool calls — 312 up to its first hand-back, 573 up to its hand-back after
  the amendment — were audited by script on copies that were not displayed: every shell command starts
  with the `cd` into the repository; git only through read-only subcommands; no tool input names a
  protected tree or an entry of an earlier milestone's scratch; `lake` and `lean` ran with the repository
  in effect, except inside its two replicas of the root verifier, as prescribed; three messages, all of
  the amendment phase, carried more than one tool call (§7). The six closed replay modules are named in
  one command, as exclusions from its rehearsal copy of the tree, and in no other tool input; its two
  copies made for the root verifier, removed after use, held the library's sources, the closed modules
  among them.

Read as evidence, not reproduced: the two verifier runs themselves, the refusal rehearsal (85 cases), the
two root `verify.sh` replica runs, the subagent's scope scans with the 14 planted-violation copies, its
dry runs, its statement audit and its check that the three lists are literal.

## §7 Deviations

The subagent, each point reported by itself and checked by the session against its transcript or its
evidence files, unless marked. One shell loop (00:32 GMT) built six file paths from a loop variable — the
tail-probe file and its output file for each of the three modules — where the brief wants every path
written out; it logged this at once. One `python3 --version` (23:57) lacks the `-I` that the brief
prescribes for Python (found by the session's audit; the command runs no code). Its check that the three
lists are literal printed, besides its verdict, the set of side names occurring in `blankLap10Trace`; it
logged this and used it nowhere. In the amendment phase three of its messages carried more than one tool
call, where the brief allows one: five edits of one scratch script (03:05) and three single `cp` commands
into the evidence directory (03:15), both reported by it, and a Read of a scratch script together with a
shell command that reads scratch files (02:53), found by the session's audit. Form: each of the two
header edits of `verify_parity.sh` is wrapped over two lines; its rehearsal copy also left out the six
closed modules, which is stricter than the brief; some evidence files bundle several outputs; it did not
open the two notes files of the paper audit that the brief allowed (no tool input of its transcript names
them); further notes of form are in `failures_and_reruns.txt`. Its failed and rerun commands are in §5
and, in full, in that file. It staged and committed nothing before the session's reviews.

The doc-comments and the second verifier run. Re-reading its modules in Phase B, the subagent found four
inexact doc-comments: a summary of hypotheses that left out those of the corollary; "The stage index 13
enters only through the reviewed stage-13 theorems; every other stage is the variable s", although
general theorems are applied at 13, stage 9 appears and the helpers quantify their own indices; "a
number above 9 is within three of 13", true only of the truncated difference, with "closed arithmetic"
said of lemmas over a variable; and "σ′ satisfies those static constraints", where it is the change δ
that satisfies them. The session added two findings of its own — "Nothing is computed.", twice, and
"proved directly from reviewed theorems" — and decided that the comments be corrected before the commit
rather than noted. It put together eight replacement texts, partly in wording that the subagent
proposed, each with the number of lines of the text it replaces, so that every declaration keeps its
line. With comments removed, the three modules are byte-identical to those that the first verifier run
compiled; no statement, proof, name or import changed. Because the files changed after that run, the
verifier ran a second time, on the final files (§5); the first run's evidence directory was moved whole
into the subagent's scratch, and `verifier_runs.txt` describes both runs and what was repeated after
the second.

The notes that the harness displayed to the subagent. By its account, at its launch, and again in Phase
B when its context was continued after a compaction (logged at 02:08 GMT on 21 November), the harness
displayed the project instructions of the author's application project, the index of the session's notes
and a git-status snapshot of another repository; with the continuation, also a reminder about commit
trailers. Of this programme the index held the previous milestone's result and open questions (the paper
audit at 4e2dbd47, its verdict and paper conclusions, O1 as not evaluated, the three rulings put to the
author), the state of the earlier milestones (commits, push state, default branch, counts), the
session's account of its own errors in that round, its rules and, of this milestone, that it was in
progress on its branch. By its account it used none of this, and noticed no display in the amendment
phase.

The subagent's stops. In Phase B it stopped before staging anything, with eight points: three on this
report (the name `WalkerState.symbols`, missing from §4; "three file paths"; the paragraph on the
displayed notes, incomplete and overtaken by the second display), three on the commit message (the
hypotheses of the corollary; "one forced rerun"; the displays), one on a sentence of its own failures
file, and the four doc-comments. In the amendment phase it stopped once more, before changing anything,
on one of the session's replacement texts. In its second pass of Phase B it stopped a third time, with
three points on this section: an account of one of its doc-comment points that gave one of its three
reasons, a slip of grammar, and a sentence that passed over the session's two changes to its tightening
(below). All twelve points were right.

The orchestrating session.

- The correction section of the audit report. The session wrote it and appended a first version on
  2026-11-20 at 23:35 GMT, before any Lean of this milestone existed. The subagent's review found four
  inexact places in it: "(R) does not imply an occurrence", which, read as an implication, asserts more
  than the report shows; "317 lines" above the heading, where there are 318; "neither correction changes
  a deduction", although Correction A corrects a table cell; and the mirror-line clause of `C13`. On
  re-reading, the session found that the phrase which its last sentence quotes stands twice in the
  report, and tightened its descriptions of the four constraints. It re-placed the file on 2026-11-21 at
  01:39 GMT: the committed 25,825 bytes are still an exact prefix, 50 lines are appended and none
  removed (the session's own check). The evidence files of the prefix check and of the quotation check
  say which version of the section each of them checks.
- The session's replacement texts for the doc-comments. One of the eight — a list of what the parts of
  the window are proved from — left out the Lean core lemmas that the proofs use: the standard that the
  session had just applied to the subagent's sentence. The subagent's wording was taken. Its tightening
  of a second text was taken with two changes of the session's: the definition of σ′ is named as a
  source, and the last sentence is shorter.
- A missed name. The session's first listing of the project names unfolded in its 38 outputs was keyed on
  its declaration index, which holds no structure projections, and so missed `WalkerState.symbols`, which
  the subagent's table had. Its second listing, of every name outside Lean's core, finds no other.
- "Three file paths" for six, in the first placed version of this section: the session had the command
  before it and miscounted.
- The controls file, written by the session, filed the mutated proposition of the fifth control as "not
  settled". It is true (§6).
- The fixed title of this report has 116 characters, against the 110 that the session's own brief set
  for the subagent's lines.
- The session's context was compacted twice during the round, at 23:46 GMT on 20 November and at 01:28
  GMT on 21 November. After each it continued from the summary of its own earlier work, from the files
  and from fresh outputs. The header of the commission record says that the context had not been
  compacted since 21:16; that was true when the record was placed (23:33).
- Three commands of the session failed, all after the first hand-back and none writing into the
  repository: a search pattern that this `grep` refuses (01:30), redone with a script; its first check
  of the revised correction section (01:38), which stopped on the session's own wrong assertion that the
  quoted phrase stands once; and its composer of this report (01:53), which stopped on an over-long line
  of a draft before any report file was written. The first placed version of this section named only the
  first two. One slip of its clock log (entry 7: "four failures" for five) is corrected in entry 8. The
  table pattern of its text scan also matches the name of the new theorem
  `visitedIter_nine_ne_thirteen_blank`.
- Thought before the record is stated in the record's header: planning, a sketch of how the commissioned
  statements read in Lean, the commission's own outline of O1, and which sentences the corrections
  concern; no proof step and no evaluation.
- In the subagent's returned text the session made the corrections listed in the Attribution, and it
  appended §6, §7 and the Attribution.

## Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating
Claude Fable 5.2 session. The subagent returned the title, the Status and §1–§5 as text in its first
hand-back and, after the second verifier run, replacements for three passages of that text: the clause on
the verifier in the Status, the first sentence of §5 and four new entries in §5's list of failures and
reruns; these are placed as it wrote them, except that "by me" in one entry reads "by the subagent" and
that entry's closing "PASS" is dropped for length. In its text the orchestrating session made ten
corrections:
(1) Status — "23 commissioned theorems" became "23 theorems whose statements were fixed in advance from
the commission"; (2) Status — "nothing is claimed for a return with another visited set" was limited to
returns before 13, the returns from 13 on being excluded without that hypothesis; (3) §1 — the stronger
theorem is described by what it has in place of the inequality; (4) §2 — the paragraph explaining the
labels [S1]–[S23] and the audit's X, W, Q, E, [C], (O1) and (R) was added; (5) §2 — "verbatim", said of
the audit's lemma [C], became "with the binder typed"; (6) §2 — the helper lemmas were added to what is
newly formalised; (7) §2 — "closed arithmetic" became "arithmetic on natural numbers (a variable s or
numerals only)"; (8) §3 — the sentence on the counterexample was expanded into the explanation that the
commission asks for, and the open question about returns before 13 with another visited set was added;
(9) §4 — the places where `BlockAligned`, `FiniteRotorSupport` and `FinitePorts` are listed as unfolded
were corrected, `HalfEdge.cell` was added and, at the subagent's proposal in Phase B,
`WalkerState.symbols`; (10) §5 — the five controls are described, and "the literal §4 text" is said to
be the commission's. Layout only: blank lines around the headings, between the items of §1, before two
paragraphs of §2 and before the list of §5; the three displayed statements are set as code blocks,
without the punctuation that closed two of them. The session wrote §6 and §7, placed the file, and wrote
the correction section appended to the audit report; it put together the eight replacement texts of the
doc-comment amendment, partly in wording that the subagent proposed.

## Later documentation entry (2026-11-21): independent nanoda audit of this commit

Added under the documentation commission of 2026-11-21; it is separate from this milestone's results and
attribution above and revises none of them. A Codex audit session checked this commit,
`d16bdf037d935e47792cd69f7ad4be4d0413c998`, with the independent checker nanoda, and a separate Codex review
accepted the result. The accepted verdict is "PASS for the complete stated mathematical scope of turmite-lean
at d16bdf037d935e47792cd69f7ad4be4d0413c998." Coverage: all 312 canonical library modules, built afresh;
18,350 declarations checked with no errors, namely 15,218 project declarations, among them all 9,967 project
theorems, and 3,132 imported dependencies; all 8,975 named inventory entries, including the 6,602 parity
signatures. The 93 compiler-generated partial helpers ending in `._unsafe_rec`, 85 of which are among the
11,354 parity kernel records, were not checked and their executable behaviour was not audited; the dependency
closure of all project theorems reaches none of them. The principal exclusion `stage13Alternative_not_return`,
as displayed in the Status above, was checked with its odd-return and visited-set premises; it does not
exclude every certified alternative or establish determination on R. This entry was drafted by a Claude Opus
5.5 subagent and reviewed and corrected by the orchestrating Claude Fable 5.2 session; neither took part in
the audit or in the review, or reproduced their proof checks. The record and its evidence:
[m6_nanoda_audit_record.md](m6_nanoda_audit_record.md).
