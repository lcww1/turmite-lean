# The stage-13 paired-change counterexample to universal zero forcing (m6-stage13-zero-forcing)

**Status.** All 43 fixed texts ([D1]–[D6], [S1]–[S37]) closed exactly as stated, each without premise, in
`Stage13ZeroForcing.lean`, which holds those 43 and nothing else (scope scan, check C1); the bridge
`PairChangeConstraints.lean` holds 24 theorems for arbitrary arguments. Of the 14 fixed negative controls,
13 were compiled; the rejected-proof check of [K08] was withheld (§5).

“Universal zero forcing by these constraint families fails at stage 13. Determination on R and
OddBlankReturnDataInjective remain unresolved because the alternative has not been shown to be another
actual blank return.”

## §1 The counterexample and the propositions refuted

The objects (commission §4), as Lean terms: σ = `lapIter 13 blank`; V = `visitedIter 13 blank emptyVisited`;
p = `stage13Candidate` (opaque); δ = `stage13Change` (Stage13ZeroForcing.lean:47), whose body is
`pairChange (lapIter 13 blank) stage13Candidate`; σ′ = `stage13Alternative` (Stage13ZeroForcing.lean:220),
body `changedField (lapIter 13 blank) stage13Change`; the raw `reflectHalfEdge` throughout. Printed by
script, wrapped at 110 characters (bodies from the conformance file, statements from its Lean output):

```
C13 ε := AdmissibleChange (lapIter 13 blank) (visitedIter 13 blank emptyVisited) ε ∧ (∀ q : LatticeHalfEdge, ε
    (reflectHalfEdge q) = ε q) ∧ (∀ q : LatticeHalfEdge, MeetsLine (tiling (lapIter 13 blank)) q → ε q = 0)
Z13 ε := (∀ (L : Nat) (j y₀ : Int), MaximalColumnRun (visitedIter 13 blank emptyVisited) j y₀ L →
    columnChangeParity (lapIter 13 blank) ε j y₀ L = 0) ∧ (∀ (L : Nat) (x₀ y : Int), MaximalRowRun
    (visitedIter 13 blank emptyVisited) x₀ y L → rowChangeParity (lapIter 13 blank) ε x₀ y L = 0)
HC13 ε := ∀ (u : Int) (L : Nat), u % 2 = 0 → u ≠ 0 → visitedIter 13 blank emptyVisited (u, (L : Int)) = false
    → columnChangeParity (lapIter 13 blank) ε u 0 L = 0
Cor13 ε := ∀ x : Cell, IsCornerCell (visitedIter 13 blank emptyVisited) x → ∀ s : Side, ε ⟨x, s⟩ = 0
[S28] C13 stage13Change ∧ Z13 stage13Change ∧ HC13 stage13Change ∧ Cor13 stage13Change ∧ stage13Change ≠ fun x
    => 0
[S29] ¬∀ (ε : Labels), C13 ε → Z13 ε → ε = fun x => 0
[S30] ¬∀ (ε : Labels), C13 ε → Z13 ε → HC13 ε → Cor13 ε → ε = fun x => 0
```

Remark. [S28] shows δ to be a nonzero member of C13 satisfying the other three families at the authentic odd
base return 13; [S29] and [S30] refute universal zero forcing over the certified alternatives of that family,
by the run equations alone and with the half-column and corner conditions added; they do not refute a
statement restricted to differences between two actual returns. The commission gives its §4–§6 formulas in
Lean-like text; the orchestrating session fixed all 43 Lean texts, adding [S9], [S15], [S24]–[S27].

Index. `Stage13ZeroForcing.lean` — [D1] stage13Change 47, [S1] stage13_field_reflInvariant 50, [S2]
stage13_visited_reflInvariant 54, [S3] stage13_candidate_not_connected_reflect 58, [S4]
stage13Change_candidate 62, [S5] stage13Change_ne_zero 67, [S6] stage13Change_admissible 71, [S7]
stage13Change_reflect 78, [S8] stage13Change_zero_of_meetsLine 84, [S9] stage13Change_eq_one_iff 92,
[S10] stage13_candidate_mirror_no_common_cell 96, [S11] stage13Change_support_odd 101, [S12]
stage13_candidate_oneArc 107, [S13] stage13_candidate_mirror_oneArc 114, [S14] stage13Change_not_bothArcs
122, [S15] stage13Change_changeMask_iff 128, [S16] stage13Change_entry_sides 133, [S17]
stage13Change_entry_sides_off 138, [S18] stage13_isCornerCell_reflect 144, [S19] stage13Change_corner_zero
149, [S20] stage13Change_column_run 155, [S21] stage13Change_row_run 160, [S22] stage13Change_half_column
165, [S23] stage13Change_even_half_column 171, [D2] C13 177, [D3] Z13 180, [D4] HC13 183, [D5] Cor13 186,
[S24] stage13Change_C13 189, [S25] stage13Change_Z13 193, [S26] stage13Change_HC13 197, [S27]
stage13Change_Cor13 201, [S28] stage13_zero_forcing_counterexample 205, [S29] stage13_not_zero_forcing_runs
209, [S30] stage13_not_zero_forcing_all 213, [D6] stage13Alternative 220, [S31] stage13Alternative_ne 223,
[S32] stage13Alternative_reflInvariant 231, [S33] stage13Alternative_rotor 239, [S34]
stage13Alternative_tiling 248, [S35] stage13Alternative_stageRecord 258, [S36] stage13_origin_label 269,
[S37] stage13Alternative_certificate 276; `PairChangeConstraints.lean` — M1.01 entry_sides_of_changeMask 58,
M1.02 changeMask_iff_exists_side_eq_one 67, M1.03 changeMask_odd_of_support_odd 89, M1.04
labels_ne_zero_of_eq_one 98, M1.05 connected_or_of_pairChange_eq_one 105, M1.06 pairChange_eq_one_iff 115,
M1.07 pairChange_entry_sides_off 128, M1.08 no_common_cell_of_aboveLine 139, M1.09 odd_of_connected_reflect
150, M1.10 pairChange_support_odd 162, M1.11 parity_eq_zero_of_entry_sides_connected 175, M1.12
oneArcOn_of_connected_of_odd 185, M1.13 pairChange_not_bothArcs 206, M1.14
positionCount_emod_two_of_alternatingSum 228, M1.15 entryLabelSum_eq_one_of_changeMask 243, M1.16
entryLabelSum_eq_zero_of_not_changeMask 251, M1.17 columnChangeParity_eq_zero_of_label_balance 260, M1.18
rowChangeParity_eq_zero_of_label_balance 276, M1.19 columnChangeParity_run_eq_zero 293, M1.20
rowChangeParity_run_eq_zero 301, M1.21 columnChangeParity_half_column_eq_zero 313, M1.22 isCornerCell_reflect
331, M1.23 not_isCornerCell_of_connected_reflect 344, M1.24 pairChange_corner_zero 355.

## §2 Correspondence with §2 of the earlier occurrence report

Standing hypotheses (each lemma's own antecedent is in `module1_statements.txt`): hρ, hV reflection
invariance of σ, V; C a certificate; hd K ≠ ςK; ab, od, cf: K above the line, all odd, corner-free; for ε:
hε admissible, nb no both-arcs cell, sp odd support, ln 0 where the line is met.

| §2 item | status there | main module-1 lemmas (hypotheses); the index lists all 24 | stage 13 |
|---|---|---|---|
| 1 one arc per cell | paper | M1.11 (C), M1.12 (C, od) | [S12], [S13] |
| 2 the mirror | kernel (steps) | M1.08 (hρ, ab), M1.09 (hρ, od) | [S1]–[S3], [S10] |
| 3 pair change | kernel | reviewed pair-change lemmas; M1.04 (none) | [S4]–[S8], [S24] |
| 4 support | paper | M1.06 (hd), M1.10 (hρ, od), M1.13 (hρ, C, ab, od) | [S9], [S11], [S14]–[S17] |
| 4 runs | paper | M1.19, M1.20 (hε, nb, sp) | [S20], [S21], [S25] |
| 5 half-columns | paper | M1.21 (hε, ln, nb, sp) | [S22], [S23], [S26] |
| 6 corners | paper | M1.22 (hV); M1.23, M1.24 (hρ, hV, cf) | [S18], [S19], [S27] |

## §3 Which paper deductions are now kernel-checked

Items 1, 4, 5 and 6 are kernel-checked for an arbitrary σ, V, o, p or ε under the hypotheses of the §2 table
(module 1), and at stage 13 without hypotheses ([S12]–[S23]); the stage-13 assembly is [S24]–[S30].
One arc per cell is derived: `parity_eq_zero_of_entry_sides_connected` (PairChangeConstraints.lean:175) (a
certificate; both entry sides connected to one half-edge) makes the cell even, by the cell equation and
`Certificate.constant_on_connected` (Certificate.lean:48) (a certificate, a connection). The cancelling
both-arcs case is excluded case by case in `pairChange_not_bothArcs` (PairChangeConstraints.lean:206) (hρ, C,
ab, od): both entry sides on K, or both on ςK, give an even cell against all-oddness; one on each gives a
common cell, against the separation above the line. The signed balance `alternatingSum L f = 0` stays an
`Int` identity (from `column_run_label_balance` (ChangeLabelBalance.lean:164) for an admissible change and a
maximal run, the row form alike, or `column_label_balance_of_zero_boundary` (ChangeLabelBalance.lean:125)
from cross and arc constancy and zero labels at `axisHalfEdge` (AxisEdges.lean:40) u and at the south side
of (u, L)); it is
reduced modulo 2 once, in `positionCount_emod_two_of_alternatingSum` (PairChangeConstraints.lean:228). [S22]
is the stronger form for every column u; [S23], the registered family for even u ≠ 0, is derived from it and
stated apart. Not formalised: the assembly for an arbitrary odd return (only 13 is assembled), item 1's
label λ_r(K) + 1 of the other arc, and the identification of [S23] with the simultaneous report's equations
and of [S19] with Proposition VII's (Cor).

## §4 The certified alternative: unchanged data and certificate-level status

From the reviewed `symmetric_alternative_of_not_meetsLine` (SymmetricPair.lean:282) (hρ, hV, a certificate,
`StageAnchorFree σ V p`, ¬ `MeetsLine (tiling σ) p`), applied with the stage-13 certificate (labels τ):
- [S31] σ′ ≠ σ;
- [S32] σ′ is reflection-invariant;
- [S33] σ′ has the rotor of σ at every cell;
- [S34] the tilings of σ′ and σ are equal;
- [S35] the full stored stage records of σ′ and σ for V are equal, the dependent fields included;
- [S36] `originIter 13 0 = 1` by `originIter_odd` (DecisionDomains.lean:259), 13 % 2 = 1 from the occurrence;
- [S37] a certificate of σ′, same V and origin label `originIter 13 0`, labels τ + δ (flipped at p, ςp).
Kept apart: the same visited-set parameter V, not another trajectory's visited history; nothing is claimed
about reachability, a later stage or an M6 query requesting this label (§7).

## §5 Evaluation scope (summary)

Module 1 (its text has none of the thirteen stage words listed in §8) proves the bridge for arbitrary
arguments; module 2 applies it and reviewed theorems to the stage-13 inputs (scope scan: both modules and
100 scratch `.lean` files, the 14 control files and the companions among them; its six negative controls
rejected). The diagnostics of the 67 declarations list none of the 22 watched history-dependent names of
`elaboration_diagnostics.txt` as unfolded (`stageRecord` only, for [S35], as compared). [K08] was not
compiled: a toy probe of its shape unfolded the function standing there (here `visitedIter`); scope_audit.md.

## §6 Verification and preservation (the agent's checks)

One verifier run, 07:46:55–07:49:45 GMT, re-checking every existing module: 232 modules compiled, 234 files
scanned, signatures 6,497 → 6,564, kernel records 11,239 → 11,310, 548/1198 preserved, `verify_parity: PASS`,
no warning or error line. New records: the 67 declarations, `C13._proof_1` (`NeZero (1 + 1)`, a literal's
proof) and three `_proof_1_1` (`omega` in M1.14–M1.16); all within {propext, Classical.choice, Quot.sound}.
Archives 94 / 4,731 identical before and after; of 5,339 tracked files only All.lean, verify_parity.sh and
TheoremStatements.lean differ; 1,514 untracked files identical; each new module recompiled alone, no output;
conformance clean; inclusion check passed (its failure test exit 1); rehearsal 84 ok, 0 failed; the root
`verify.sh` on a replica: exit 0, output identical to the original. Controls: 13 type mismatches, 0 timeouts,
0 other errors, [K08] withheld; mutated statements: 9 refuted, 2 proved true, 3 not settled. Phase A:
- F01 06:52:48 name list too broad (all tracked `.lean` names, none read) — rebuilt; corrected in place.
- F02 07:08:04 signature probe named an identifier outside the opened namespaces — not rerun.
- F03 07:21:01 combined draft: one proof error and the planted failing example — fixed and rerun (clean).
- F04 07:35:42 scope scan netted the module name on an import line — script fixed and rerun (PASS).
- F05 07:55:27 classification line of the uncompiled [K08] misleading — wording corrected, first output kept.
- F06 08:00:31 scope-audit generator mislabelled three scratch copies, missed a note — corrected, run kept.
- F07 08:01:33 scope-audit generator listed a clock line that is not a note — corrected, run kept.
- F08 08:02:49 the same with another clock line — corrected, run kept.
- F09 08:03:27 the same; the note filter became an explicit list — corrected, run kept.

## §7 What is not claimed

Not claimed (commission §2, §6, §7): anything about determination on R; that σ′ is another actual blank
return, reachable or unreachable, or a later stage; another trajectory's visited history; that an M6 query
requests this label. Open, as the commission names them: determination on R and OddBlankReturnDataInjective.

## §8 Checks by the orchestrating session (reproduced; evidence only read)

Reproduced by the session's own commands on the uncommitted tree, on 2026-11-20 from 08:39 GMT, before this report was placed (details in the evidence file `orchestrator_process_record.md`):

- State: HEAD is the baseline and nothing is staged; of the 5,339 baseline tracked files exactly `All.lean`, `TheoremStatements.lean` and `verify_parity.sh` differ (2 import lines; 67 `#check` lines; the four prescribed edits, 5 insertions and 4 deletions); the 4,731 archive files and the author's 1,514 untracked files match the hash lists taken before the branch was created.

- Modules: both read line by line; each recompiled alone (exit 0, no output); `lake build TurmiteLean.Parity.All` exit 0 with no warning or error line. The text of module 1, comments included, has none of the thirteen stage words `lapIter`, `visitedIter`, `blank`, `emptyVisited`, `stage13`, `stage14`, `originIter`, `stageCertificate`, `historyParity`, `lapSymbols`, `visitCount`, `Exchanged`, `itinerary` (the session's own search of that one file, letter case ignored). Module 2 holds the 43 fixed declarations in the fixed order; its proofs consist of applications of module-1 lemmas and reviewed theorems, nine `show` steps that open `stage13Change` or `stage13Alternative`, and `obtain` steps on reviewed results; it has no `decide`. The six `decide` steps of module 1 decide closed propositions about `Parity`; its three `omega` steps act on arbitrary counts and labels.

- Statements: the session wrote the 43 fixed texts from the commission and the reviewed definitions before the subagent started, and proved none of them. Its own conformance file, generated from those texts: the 37 statements are accepted with the bare theorem names, the two object definitions equal their fixed bodies by `rfl`, and the four propositions equal theirs at every ε by `rfl`. Of the 67 declarations 6 depend on {propext}, 3 on {propext, Quot.sound} and 58 on all three.

- Preservation: the kernel audit and the statement listing, regenerated into scratch, are byte-identical to the evidence files; against the evidence of the stage-13 occurrence milestone no prior signature or record is missing or changed; added: the 67 signatures, and 71 records (the 67 and the four auxiliaries of §6).

- Controls: the session's own thirteen rejected proofs (generated from the fixed controls file; their statement texts are identical to the agent's), each compiled alone with diagnostics: 13 type mismatches, no timeout. Outside the instance section the thirteen outputs list twenty names in all (type names, numeral and addition instances, `Ne`, `bothArcs`, `C13`, `Cor13`; the complete list is in the process record), none of them history-dependent. The agent's companions file, recompiled by the session: exit 0, no output; nine mutated statements refuted, two proved true, none attempted for [K05]–[K07]. The rejected-proof check of [K08] was compiled by neither party (§9).

- What the proofs unfold: each of the 61 placed theorems was re-elaborated alone in a scratch namespace with diagnostics (threshold 0); the six definitions were not (the agent's table covers all 67). No output lists `lapIter`, `visitedIter`, `lapSymbols`, `lapVisited`, `visitCount`, `increment`, `itinerary`, `Exchanged`, `AttachedAt`, `OnGamma`, `OnCompanion`, `GammaCell`, `CompanionCell`, `stageCertificate`, `historyParity`, `countersIter`, `returnTime`, `blank`, `emptyVisited`, `stage13Candidate` or `originIter` in any section. `stageRecord` is listed once, for [S35], in the section "heuristic for solving `f a =?= f b`": two applications of it were compared argument by argument; it is not listed as unfolded. Listed as unfolded, among the reviewed predicates whose definitions speak of the history: `AllOddCornerFreeResidual` in the six theorems that take its clauses ([S10]–[S14], [S19]; elaborator and kernel); `StageAnchorFree` in the seven that pass it on ([S6], [S31]–[S35], [S37]; elaborator only); `BlankResidualOccurrence` for [S36] (opened to take its first clause, 13 % 2 = 1; elaborator and kernel). Also listed as unfolded: `BlockAligned` (Returns.lean:34), a property of a single field (every symbol is 0 or 2, and its nonzero cells satisfy `FinitePorts`), here of the START field, in the nine theorems that pass `blank_blockAligned` to `stageCertificate` (elaborator only); the label projection `Certificate.τ` for [S37] and M1.11; and reviewed predicates that do not speak of the history, such as `ReflInvariant`, `VisitedReflInvariant`, `changeMask` and `IsCornerCell` (the process record, section 6, names them). The body of `StageAnchorFree`, like the fields of `AdmissibleChange` and `stageRecord`, names `lapSymbols σ`: terms naming the successor field of σ therefore exist in what is elaborated; the lists show no lap, visit count, visited-set update or exchange predicate unfolded or compared.

- Boundary: a text scan by the session's own script (comments removed; copies of repository trees not entered) of the two modules, of the agent's 101 scratch Lean files and of the session's own 79: no `#eval`, `#reduce` or `native_decide`; no index other than 13 after `lapIter`, `visitedIter` or `originIter`; no use of the candidate's coordinates; no explicit stage table or theorem about one, except in the agent's dry-run copy of the generated statement listing, which names every declaration of the library; every `decide` decides a closed proposition about `Parity`, apart from one planted failing `example` about `Nat`.

- The agent's transcript up to its hand-back (337 tool calls), audited by script on a copy that was not displayed: 247 of its 248 shell commands start with the `cd` into the repository (the exception is in §9); no git mutation; no tool input names a protected tree or an entry of the session's scratch; no Read call names a closed module (the closed modules are named in one search pattern for import lines of other files and in log and note text); in the previous milestone's scratch only entries that the brief allowed are named; at command position `lake` and `lean` ran with the repository in effect, except one `lean --version` inside its own replica of the root verifier.

Read as evidence, not reproduced: the verifier run itself (its 232 compile lines, proof-source scan and preserved-milestone check), the refusal rehearsal, the root `verify.sh` replica run, the agent's scope scan and its six text-only controls, its dry runs, its tail probes, its statement audit, its toy probe of the unification order and its diagnostics table (which agrees with the session's outputs: `stageRecord` for [S35] is the only one of the 22 watched names listed). The evidence files that the session did not read are listed in the process record.

## §9 Deviations (brief; details in `failures_and_reruns.txt` and `orchestrator_process_record.md`)

The agent, each point reported by itself and found again in the session's audit of its transcript, unless marked. It withheld the rejected-proof check of [K08] before any control was compiled, following the commission over the brief (below). In Phase A two messages carried more than one tool call, where the brief allows one: an Edit together with a shell command (08:01:26–08:01:30 by the transcript), and three single `cp` commands into the evidence directory (08:07:28–08:07:32). One shell command, the removal of its own rehearsal replica (08:20:57), lacked the leading `cd` into the repository; it names its target by a literal absolute path, and no command of the agent changes directory at top level except into the repository. At 07:27:40 it read lines 1–120 of a tool of the previous milestone that the brief had allowed as a model; that text displays goals about the previous milestone's stage tables, among them the candidate's component as a named list at a concrete cell; it logged this at once, stopped reading the file and, by its account, did not use it. It read `Stage3ResidualTarget.lean` up to line 55, past the two definitions it needed. In [S36] it took 13 % 2 = 1 from the first clause of the reviewed occurrence rather than from a `decide`, so that module 2 has none. The commission's sentence in the Status is wrapped over three lines, because the brief limited the agent's lines to 110 characters; the words are the commission's. Its evidence bundles the 67 diagnostics drivers and their outputs into two files, and its closure sizes are lower bounds. It removed its own two replicas; no tool input of its transcript names a retained scratch replica of an earlier milestone. Its failed and rerun commands of Phase A are in §6, those of Phase B in the Phase B section of `failures_and_reruns.txt`.

The notes that the harness displayed to the agent. By its account the harness displayed the session's project notes and the index of the session's notes to it at its launch, and again when its context was compacted — the second time with a git-status snapshot of the application project's working directory and a summary that names its transcript file, which it did not open. Of the launch display its log records only "a one-line summary of the previous Lean milestone's stage-13 result". Of the second display it reports that the index held the previous milestone's result (the candidate's coordinates, which the commission also gives; the statement that the occurrence consists of the eight half-edges of one named loop; the state of stage 14 and of lap 14), the session's two disclosed breaches of that round and that round's open questions, and nothing of this milestone; by its account it used none of it. Two things here do not agree with what was written earlier, and both are left visible. The agent's first stop message placed the second display before it wrote hand-back A, which had said that no later display was noticed; its transcript holds one compaction, stamped 09:11:51, after hand-back A (08:38:01) and after the session's Phase B message, and on checking its own log the agent agreed in its second pass: the display came when it was resumed for Phase B, the sentence of hand-back A was true when written, and the wrong sentence was the last line of its first stop message, "No display of your notes in Phase B". And the first placed version of this section said that the index held, of this milestone, the words that it was in progress and the name of its branch: there the session had described the file on disk, which it had edited at 06:16 and 06:24, whereas the agent's description matches the older copy that the harness also holds in the session's own context.

Phase B. The agent stopped three times before staging anything. The first time it gave eleven points on this report, the process record and the commit message: eight on sentences of the session, one on a sentence of its own in §5, one on a statement of its own hand-back A that the three texts had repeated, and one optional remark. The second time, after the corrections, it gave two more — the corrected texts credited the agent with finding two inexact sentences that the session had found, and gave two wrong counts about the agent's Phase B log — and four optional remarks. All of these were then corrected (process record, sections 11 and 12). The third time it had found nothing more in the texts; its own check of the placed report failed on layout alone: its script applied the limit of 110 characters, which the brief sets for the agent's lines, to every line of the report, and the session's sections have long lines; all twelve citations passed. The session decided that the limit holds for the agent's part only, as the brief has it, and asked the agent to restrict the script's rule to lines 1–152, to run it again and to keep both outputs (process record, section 13; the entry PB-F03 of `failures_and_reruns.txt` has the outcome). The session's audit of the Phase B part of its transcript finds four messages with more than one Read call in its first pass (09:14:34, 09:19:33, 09:33:07 and 09:33:16), which the first stop message does not mention and which the agent logged when told of them, and none in its second or third pass.

The orchestrating session.

- A wrong control. The controls file, written by the session, said of all fourteen controls that the elaborator can reject the offered proof "without comparing a history-dependent term with anything but itself". For [K08] that is false. Its mutated statement drops the two hypotheses on the column, so the elaborator has to compare `u % 2 = 0` with `visitedIter 13 blank emptyVisited (u, ↑L) = false`, and it compares the explicit arguments of the two equalities before their type argument. The agent saw this on reading the file, logged it at 07:12 before any control was compiled, and showed with a toy function (no project object) that the function standing in that place is then unfolded. Compiled, [K08] would have made the elaborator unfold `visitedIter` on the blank history — a stage calculation by a negative control, which the commission forbids. It was compiled by neither party; its text is in the evidence (`K08.lean.txt`), and `negative_controls_classification.txt` records it as not run; the session decided against a replacement, because the conformance check already separates [S22] from [S23]. The session's two statement probes of 06:33 and 06:44 elaborated statements only, with no offered proof.

- A model that should not have been offered. The brief allowed, by name and without the session re-reading it, the previous milestone's evaluation-site tool, whose text displays stage-table goals (above).

- Inexact sentences of the session in the placed versions of this report, of the process record and of the commit message, corrected before the commit (process record, sections 11 and 12). Found by the agent in Phase B: `BlockAligned` listed among predicates that speak of the history; in the commit message, an unqualified list of unfolded predicates, an inexact account of the agent's text scan, an incomplete list of the agent's deviations and "94 evidence directories" for 93 evidence directories and one scratch-proof archive; "marked as not run" for the text of [K08], which carries no mark; two sentences of the process record (where names of the history occur in the agent's scratch files; what the agent's list of intended exits covers); and, in the second placed versions, the crediting of the next two items to the agent and two counts about its Phase B log. Found by the session while it checked the agent's first stop: that the output of the command after the one without the `cd` "shows the repository as the directory in effect" (that output follows the later command's own `cd`; the agent had said that it could not check the sentence), and that its own description of the index was of the file on disk (from the agent's description of the second display).

- Failed commands of the session, each in a read-only step: a shell wildcard that matched nothing and a `cat` option that this system lacks (both before the record, in its header); one audit helper first run without its second argument (08:40), then rerun. One muddled clause of its clock log (entry 4) is corrected in entry 5. Before the brief, 26 read-only git commands were written with an option before `-C`; the repository path was written out each time.

- Thought before the record (in the record's header): planning, a sketch of the four propositions from the commission's wording, and a restatement of the commission's own outline; no proof step and no evaluation.

- In the agent's returned text the session made three corrections and, at the agent's proposal in Phase B, a fourth; they are listed in the Attribution. It appended §8, §9 and the Attribution.

## Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable 5.2 session. The subagent returned the title, the Status and §1–§7 as text in its hand-back. The orchestrating session made three corrections in that text — in §2 the legend of the table now says that it lists standing hypotheses and where each lemma's own antecedent is printed; in §3 "at (u, L)" became "at the south side of (u, L)"; in §5 the two references to the session's brief were replaced by the thirteen words of §8 and by the list in `elaboration_diagnostics.txt` — and, at the subagent's proposal in Phase B, a fourth: the scope-scan parenthesis of §5 now counts the control files and the companions among the 100 scratch files. The session wrote §8 and §9 and placed the file.
