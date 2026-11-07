# Lawful visited-set exploration, finite-frontier completeness and the input to L9 (correspondence report)

Status: **COMPLETE within its bounded scope** (written 2026-11-07 from 11:50:27 GMT). Four new modules, **139 named
declarations (118 theorems, 18 definitions, 3 structures)**, compiled and kernel-checked by the verifier's only run
(`verify_parity: PASS`, §Verification). **Every proposed theorem closed; no obstruction.** Arbitrary-input execution
properties: §A; actual-history correctness and the frontier theorem: §B; the L9 input; what remains: §C.

Provenance. Preflight 2026-11-07 10:55:45 GMT: HEAD `b30cbd785f28f735dbc952dee1d6552f62a7829f` on
`lean/m6-lawful-exploration-2026-11-07`; the unfiltered porcelain showed exactly 17 lines, all `??` (the author's
`backups/` and sixteen `docs/postrelease_*` entries — untouched, uncommitted); the record, the report and
`docs/m6_lawful_exploration_evidence` absent (10:55:58); the commission file 78 lines, sha256
`aa6e308958bd73ad090c4226e93abc9619bcc9148e7371c526ca03387829abc8`. **Branch**: created by the orchestrating session at
2026-11-07 10:39:18 GMT from `b30cbd78…` (the HEAD of `lean/m6-finite-projection-2026-11-07`) after its own preflight;
this agent ran no branch command. **The orchestrator's disclosure, verbatim**: Before this agent ran, at 2026-11-07
10:34:45 GMT, the orchestrating session's first branch command was executed by the shell harness in the protected
checkout `/Users/liamwelsh/Claude/Turmites` instead of this repository (a parallel batch of shell calls lost its leading
directory change); it created a branch `lean/m6-lawful-exploration-2026-11-07` at that repository's HEAD
`6ad665468715c47fcc693e4e8adc3d963a3b100f` and moved its HEAD to it. No working-tree file, index entry or object of that
repository changed. The orchestrator's two attempts to restore `main` and delete the stray branch were refused by the
permission classifier, so that checkout is left on the stray branch for the author to restore. This agent never read,
listed, wrote or ran anything in either protected tree. Verbatim record:
[m6_lawful_exploration_instruction_verbatim.md](m6_lawful_exploration_instruction_verbatim.md), written in scratch at
10:56:50 before any other work and placed with one `cp` (`tail -n 78 … | cmp -` empty at 10:57:01; the tail's sha256 is
the commission's). **Protected trees**: no command of this agent read, listed or wrote a file in
`/Users/liamwelsh/Claude/vant-hunts` or `/Users/liamwelsh/Claude/Turmites`, changed into them, or ran anything there; no
manuscript was opened. **Anchoring, on the submitted text** (this transcript's `wireToolInputs`, measured at 11:55:39
GMT by the scratch `wire_count.py`): 172 Bash commands, every one beginning with `cd` — 88 to the repository, 80 to the
scratch directory `…/scratchpad/lawful_exploration` or below, and **4 that deviated** by changing into other unprotected
directories for read-only reads (10:56–11:00, into the orchestrator's scratchpad and the previous agent's
`finite_projection/` scratch). Five commands named a protected path as text only (the heredoc of the record's
disclosure; the heredoc and one edit of this report's protected-trees sentence; the counting and citation scripts'
search strings). Python ran only as `python3 -I` (28 invocations). **One assistant message carried TWO Bash calls**
(11:30:34–11:31:03: the placement `cp` of `Exploration.lean` and of `ExplorationInvariants.lean`, each beginning with
`cd` to the repository), contrary to the brief's one-call rule; both completed without output and both repository copies
were then verified byte-identical to the scratch drafts; the protected tree was not inspected. Commands after 11:55:39
(the citation check, the placement of this report, the commit) are left to the orchestrating session's re-check. No
`#eval`, no exploration or trajectory evaluated, no search, no candidate enumeration, no implementation of P; no
permission refusal occurred.

## A. Arbitrary-input execution properties (items 1–3, determinism)

**Interface (item 1).** The explorer's only inputs are R, ov `: {u : Cell // ¬ R.erase.NDom u} → Bool` and a public fuel
used solely to totalise the traversal: no start field, index, visited set, presentation, bounding box, budget,
certificate, parity answer or proof. Every visitedness value is `visitedLookup R.erase ov` at T_i
(`visitedLookupQ_fst`): the stored N inside `R.erase.NDom`, with no external question; `ov` on its subtype outside, with
one `VisQuestion` carrying the answer used. There is no forced-visited branch and no T_{i+2} adapter, and no module
names one. The domain test is the classical pointwise decision of `visitedLookup` itself, the only classical decision in
the definitions (`open Classical in` is scoped to `visitedLookupQ`). **This is a mathematical operational model: it does
not resolve U1** (an executable record representation with decidable membership) and uses no blank-walk replay and no M2
interpretation.

**Definitions (item 2)** (`Exploration.lean`, 350 lines; 2 structures, 18 definitions, 27 theorems). `VisQuestion` has
exactly two fields, `cell` and `answer` (no rotor or parity form). `ExploreState` keeps `queue` (FIFO, head next),
`discovered` (marked on enqueue), `processed` (cells with captured answers) and `transcript`; E = `positives`, F =
`negatives`; `lookups` and `externalQuestions` count separately. `neighbours4` is north, east, south, west.
`exploreStep` answers the head by `visitedLookupQ` and expands (`enqueueNew`, skipping discovered cells) only after a
true answer. `explore` charges one unit per processed cell; zero fuel and the empty queue are explicit branches, and the
empty queue is absorbing (`explore_of_complete`). `completedOutput` is `some (E, F, transcript)` exactly on an empty
queue and `none` on exhaustion with pending work (`completedOutput_some_iff`, `completedOutput_of_pending`).

| theorem | exact hypotheses | what it proves |
|---|---|---|
| `visitedLookupQ_fst`, `visitedLookupQ_stored`, `visitedLookupQ_oracle` | R ov u (h) | the value is `visitedLookup R.erase ov u`; the two branches |
| `visitedLookupQ_stored_noQuestion`, `visitedLookupQ_event`, `visitedLookupQ_length`, `visitedLookupQ_det` | `h : R.erase.NDom u`; `hq`; —; agreement at the recorded questions | stored reads ask nothing; each question lawful at u with the answer used; ≤ 1; one lookup's footprint determinism |
| `explore_zero`, `explore_succ_empty`, `explore_succ_cons`, `exploreStep_empty`, `exploreStep_cons`, `explore_add`, `explore_of_complete`, `exploration_zero` | the queue shape where relevant | the explicit branches; fuel composes; the empty queue absorbs |
| `exploration_inv` (`ExploreInv`: `fifo`, `nodup`, `answers`, `transcript`, `expanded`, `provenance`) | R ov fuel | the execution invariant (`exploreInv_init`, `exploreInv_step`, `exploreInv_explore`) |
| `exploration_processed_nodup`, `exploration_positives_nodup`, `exploration_negatives_nodup`, `exploration_queue_nodup`, `exploration_discovered_nodup` | R ov fuel | each cell looked up at most once; no duplicates anywhere |
| `exploration_discovered_eq`, `exploration_queue_disjoint`, `exploration_mem_processed_iff`, `exploration_not_mem_both`, `mem_positives`, `mem_negatives` | (x, hx) | discovered = processed ++ queue; disjointness; partition into E and F by the captured answer |
| `exploration_answers`, `exploration_provenance`, `exploration_origin_discovered` | membership | answers are T_i lookups; every discovered cell is (0, 0) or a neighbour of E |
| `exploration_transcript_eq`, `exploration_transcript_lawful`, `exploration_stored_silent`, `exploration_outside_recorded` | (u, b, membership, domain) | the transcript IS the outside lookups with their answers, in order; each event `VisQuestion.Lawful R q ∧ q.answer = visitedLookup R.erase ov q.cell` and a captured pair; none at a cell of dom(N) |
| `exploration_lookups_eq`, `exploration_externalQuestions_eq`, `exploration_externalQuestions_le`, `exploration_transcript_cells_nodup` | R ov fuel | lookups = \|E\| + \|F\|; questions = outside lookups ≤ lookups; no cell asked twice |
| `exploration_lookups_le_fuel`, `exploration_lookups_eq_fuel_of_pending`, `explore_processed_length_of_pending` | (pending) | one unit per lookup; with work pending every unit was spent |
| `exploration_processed_prefix_of_le`, `exploration_transcript_prefix_of_le`; `explore_processed_prefix`, `explore_transcript_prefix`, `explore_discovered_prefix` | `n ≤ m`; any n, s | an exhausted prefix is literally the start of every longer run (no rerun) |
| `exploration_stable`, `completedOutput_stable` | `(exploration R ov n).queue = []`, `n ≤ m` | `exploration R ov m = exploration R ov n`: same cells, answers, transcript |
| `exploration_frontier`, `exploration_positives_closed` | `hc : (exploration R ov fuel).queue = []` | every neighbour of E processed and in E or F; E closed under true lookups |
| `explore_det`, `exploration_det`, `completedOutput_det` | agreement of ov' on the recorded transcript only | the same state, output and transcript |

Inauthentic inputs get exactly this section: no global completeness, no authenticity detection; any fuel may run out.

## B. Actual-history correctness (item 4 and the frontier theorem of item 5)

Hypotheses throughout: σ₀ `hb` i R ov with `hR : RealisesArcs R σ₀ i` and `hov : VisOracleCorrect σ₀ hb i R.erase ov` —
hypotheses of the theorems, never inputs of the explorer; V := `(W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited`.

| theorem | exact hypotheses beyond `hR hov` | what it proves |
|---|---|---|
| `exploration_sound` | fuel, `x ∈ positives` | V x = true |
| `exploration_lookups_le`, `exploration_discovered_le` | every list L with `∀ x, V x = true ↔ x ∈ L` | at most `1 + 4 * L.length` processed (discovered) cells |
| `exploration_complete_of_fuel` | L as above | `1 + 4 * L.length ≤ fuel → (exploration R ov fuel).queue = []` |
| `exploration_bound_distinct`, `exists_nodup_visited_presentation`, `nodup_presentation_length_eq` | fuel | some duplicate-free L (\|L\| = m, well defined) gives the 1 + 4m bound and sufficient fuel |
| `exploration_terminates` | — | `∃ fuel, (exploration R ov fuel).queue = []` |
| `exploration_zero_return` | `returnTime σ₀ ⋯ i = 0`, fuel | V empty, E = [], `1 ≤ fuel →` complete |
| `exploration_presents_lookup_of`, `exploration_complete_of`, `exploration_lookups_le_of_complete` | `hc` | on completion `visitedLookup R.erase ov x = true ↔ x ∈ E`, i.e. V = E; ≤ 1 + 4\|E\| lookups |
| `exploration_correct_at_return`; `exploration_correct_at_blank_return` (j, blank) | fuel | soundness ∧ (∀ L, bound ∧ sufficient fuel) ∧ (`hc` → V = E ∧ frontier) |
| `frontier_complete_of` | ov ov' fuel `hc`, a second return (σ₀', hb', i') with `hR' hov'`, agreement on the transcript | the second return's visited set is exactly E (the first need not be authentic) |
| `frontier_complete`; `frontier_complete_blank` (j j') | both returns authentic, `hc`, agreement | the second visited set is E and equals the first |

**Proof outline.** Soundness: a captured answer is the T_i lookup, which is V (`visitedLookup_correct_arcs`). Bound:
every discovered cell is (0, 0) or a neighbour of a cell of E ⊆ V, the discovered list is duplicate-free, so
`List.Nodup.length_le_of_subset` against `(0, 0) :: L.flatMap neighbours4` (length 1 + 4|L|). Termination: if the queue
were nonempty after `fuel` units, no step was skipped, so `fuel` cells were processed while the discovered cells,
processed plus queue, number at most 1 + 4|L| — impossible once 1 + 4|L| ≤ fuel. Fuel counts processed cells and an
empty queue costs nothing, so 1 + 4|L| units suffice (for the zero return one unit processes the origin, which answers
false). Completeness, positive return: the origin is visited (`origin_visited`), discovered at the start and, the queue
being empty, processed with answer true; on completion E is closed under the neighbours on which the lookup answers true
(`exploration_positives_closed`); `visitedLookup_closure_of`, i.e. `visited_closure` along the walk's actual path,
forces every visited cell into E. A finite negative frontier alone would not suffice: without the path a visited cell
far from E is consistent with every answer on E ∪ F. The zero return is separate: V is `emptyVisited` (`W_zero_fields`),
so E = []. No oddness, reflection, rotor or parity hypothesis appears — none is used; the blank form covers every odd j,
whose oddness enters only inside Λ's conjuncts (item 6). Frontier: `exploration_det` turns the second execution into the
first (complete, same E); `exploration_complete_of` applied to the SECOND return — its own authenticity and its walk's
connectivity — gives V' = E. No equality of global oracles is assumed and V' is not supplied; this is distinct from the
equality of executions.

## The input to L9 (item 6)

`ExplorationLabels.lean` (85 lines, 5 theorems; the only new module importing `BoundedLabels`). For j, R, ov, fuel with
`hR : RealisesArcs R blank j`, `hov` and `hc`: `exploration_presents_lookup` gives
`∀ x, visitedLookup R.erase ov x = true ↔ x ∈ (exploration R ov fuel).positives`; `explored_presentation` adds
`positives.Nodup`; `explored_labels_iff` is
`blankLabelSet_iff_bounded R o ov e (exploration R ov fuel).positives (exploration_presents_lookup …) v`, the reviewed
L9 unchanged, with the bound `projectedStateBound (exploration R ov fuel).positives.length + 1`;
`explored_labels_iff_literal` writes it as `… .positives.length * 2 ^ (7 * … .positives.length + 2) + 1`;
`explored_labels_iff_of_fuel` discharges `hc` from a presenting L with `1 + 4 * L.length ≤ fuel` (L a hypothesis, not an
input). The explorer inspects neither the index nor a semantic list. **Limitation**: this supplies L9's visited-set
presentation from lawful observations (R's stored N and the transcript's questions). L9's candidate-compatibility
conditions `RealisesArcs`, `RotorOracleCorrect`, `VisOracleCorrect` remain semantic; no candidate enumeration, finite
record comparison, Theorem F or parity recovery is implemented, and nothing is claimed on R.

## C. Remaining implementation obligations (NOT done)

* **U1** (the audit's §7.3): a presented-record representation of R with decidable membership — `R.erase.NDom u` is
  decided classically here; U2 (deciding `OnGamma`, `OnCompanion` for a candidate's record) is not touched.
* Candidate enumeration; the finite record comparison L7′, L7″; the spatial carrier L4, L5, L7; Theorem F and the
  procedure P; parity recovery; the operational transcript of the whole procedure (rotor questions included);
  achievement (c); any determination or non-determination claim on R; Addendum 4. Nothing was executed.

## Verification

* **Compile rounds** (scratch `rounds.txt`): round 0 (11:13:07–11:13:11), an API probe whose deliberate false `example`
  was the only error reported; rounds 1–4 (11:26:38–11:30:27) on one combined scratch file — round 1 one error
  (`Option.noConfusion`, replaced by `cases`), then silent; a second deliberate-error probe at the file's end (11:27:24)
  showed the silent compile reaches it; rounds 5–9 in the repository before and after the restructure
  (`lake build TurmiteLean.Parity.All`, 171 jobs; `lake env lean` per module; round 7 combined), all silent. The sources
  contain no `simp` and no `unfold`.
* **Pre-checks** (11:36:30): the generator's rule finds 139 names, no clash with any existing record; `#check @` of all
  139: exit 0, 0 errors or warnings; no forbidden word, `if_pos`/`if_neg`, `#eval`, `example` or excluded name;
  transitive import closures 42/43/46 modules for the first three modules contain no tracer/adapter module, the L9
  module reaches them only through the reviewed `BoundedLabels`.
* **Dry run** (11:38:43–11:38:56; nothing written to the repository): generator on a scratch copy (4,963 names),
  statements and `scripts/parity/KernelAudit.lean` into scratch; checker dry runs (11:39:36–11:43:49) caught two defects
  of the checkers themselves (an `open Classical` filter matching prose; a PASS tally counting the summary line), fixed
  before the genuine runs.
* **The verifier, its only run** (`EVIDENCE=docs/m6_lawful_exploration_evidence sh scripts/verify_parity.sh`,
  11:44:02–11:45:36): exit 0; last line `verify_parity: PASS`; 0 lines containing warning or error; 148 `Compiled` lines
  (144 + 4); `Proof-source scan passed for 150 Lean files`; `Prepared signatures for 4963` (4,824 + 139);
  `Kernel dependency audit passed for 8878` (8,678 + 200);
  `Preserved all 548 baseline named signatures and 1198 kernel dependency records.` Statements, audit and the
  regenerated `scripts/parity/TheoremStatements.lean` byte-identical to the dry run. No failed run, no rerun.
* **Inclusion** (`inclusion_check.py`, exit 0): all 4,824 prior signatures identical; added exactly the 139 (Exploration
  47, ExplorationInvariants 69, ExplorationCorrectness 18, ExplorationLabels 5); all 8,678 prior records identical; the
  200 new records are the 139 declarations and 61 auxiliaries — 33 generated by the three `structure` commands, their 12
  fields, 7 recursion auxiliaries (`enqueueNew._f`, `._sunfold`, `._unsafe_rec`, `.match_1`; `explore._f`, `._sunfold`,
  `.match_1`), 9 `_proof_n` abstractions (8 arithmetic goals of the `omega` calls; `enqueueNew._proof_1`, the
  `LawfulBEq (Int × Int)` instance behind the decidable membership test); **no `.eq_n`/`._unfold`/`_simp_n`/`congr_simp`
  record**, none of an existing name; axiom sets ⊆ {propext, Classical.choice, Quot.sound}.
* **Statement correspondence** (`statement_correspondence_check.py`, ends `sys.exit(0 if ok else 1)`): 150 PASS, 0 FAIL,
  `exit: 0` — (a) binders, (b) T_i lookup, (c) completion/exhaustion and stability, (d) question domains and accounting,
  (e) termination, (f) frontier, (g) L9 (the reviewed `blankLabelSet_iff_bounded` and `bounded_labels_iff` blocks
  byte-identical to the prior evidence), (h) determinism, (i) derivations read in the proofs, (j) scope sentences. It
  supplements, not replaces, the reading above. **Negative control** (scratch root; frontier_complete's agreement
  hypothesis replaced by `ov' = ov`): 3 FAIL, 147 PASS, `exit: 1`; the repository statements' sha256 `49a2111d…a5c509`
  unchanged.
* **Refusal rehearsal** (scratch replica, `lake`/`lean` shimmed, 11:38:08–11:38:12): `total: 60 ok, 0 failed` — 59
  refusals, each exit 2 with "Nothing was built or written" and no build attempt (EVIDENCE unset;
  `docs/m6_finite_projection_evidence` plain, trailing-slash, dot, absolute, alias, descendant-through-alias,
  descendant; the 46 earlier archives; an existing directory, file, `existing symlink docs/existing_symlink (dangling)`,
  outside docs, docs itself) and the control (exit 1 at the shim; created in the replica only). Docs-tree snapshot
  `a9484a96…1eb89` before = after.
* **Archives**: the 47 archives' 318 tracked files hashed at 11:37:30 (equal to the orchestrator's list); after the run
  (11:45:55) and the evidence writes (11:49:08) `shasum -a 256 -c`: 318 OK; porcelain and `git diff --stat HEAD` over
  them empty. **Root verifier** on a fresh scratch replica (11:48:05–11:48:44): exit 0; 738 declarations; 36 files; 1552
  audited; 548 / 1198 preserved; `docs/theorem_statements.txt`, `docs/kernel_axiom_audit.txt`,
  `scripts/TheoremStatements.lean` byte-identical to the tracked copies.
* **Evidence**: `docs/m6_lawful_exploration_evidence/`, the previous milestone's 11-file set.

## Edits to existing files

* `scripts/verify_parity.sh`, exactly four edits before any verification write (header milestone list rewrapped to end
  `m6-finite-projection and m6-lawful-exploration milestones).`; header archive list extended by
  `docs/m6_finite_projection_evidence`; the 47th `historical` entry `'docs/m6_finite_projection_evidence'`; the compile
  loop `… BoundedLabels Exploration ExplorationInvariants ExplorationCorrectness ExplorationLabels All`); `sh -n`
  passes; 7 insertions, 5 deletions; the 47 entries equal the header list and the orchestrator's list, in order.
* `TurmiteLean/Parity/All.lean`: four imports appended. `scripts/parity/TheoremStatements.lean`: regenerated by the
  verifier, +139 lines, 0 deletions. Nothing else changed.
* **Deviations from the brief.** (1) Layout: determinism lives in `ExplorationInvariants.lean` (§A) and the frontier
  theorem in `ExplorationCorrectness.lean` (§B), and item 6 in `ExplorationLabels.lean`, so only that module imports
  `BoundedLabels`; an earlier fourth module of this agent (scratch `split_v1/ExplorationFrontier.lean`, items 5–6
  together), placed in the repository at 11:30, was removed with one `rm` by 11:33:56 (never committed). (2) Names:
  `visitedLookupQ_stored_noQuestion` (the brief's name ending in noQuery contains the excluded word); `ExploreInv`,
  `exploreInv_init`, `exploreInv_step`, `exploreInv_explore`, `exploration_inv` for the brief's Inv and inv_ names; no
  inv_enqueueNew — intermediate states of a step violate `expanded`, so field-level lemmas (`enqueueNew_append`,
  `enqueueNew_nodup`, `enqueueNew_covers`, `stepWith_append`, `stepWith_covers`) carry the step. (3) Stronger
  statements: the bound and termination hold for every presenting list (no `L.Nodup`; the 1 + 4m form is
  `exploration_bound_distinct`); `exploration_stored_silent` needs no processed membership; `frontier_complete_of` needs
  no first authenticity, `frontier_complete` uses it for the equality of the two visited sets. (4) Extra declarations
  (`afterLookup`, `stepWith`, `enqueue`, prefix and count lemmas). (5) The four `cd`s, the two-call message and the
  second deliberate-error probe (above).

## Clock

GMT, 2026-11-07, from `date -u` (scratch `clock.txt`).

| event | time |
|---|---|
| commission received (orchestrator); branch created (orchestrator) | ≈ 10:32; 10:39:18 |
| preflight; scratch; record written; placed | 10:55:45; 10:55:58; 10:56:50; 10:57:01 |
| round 0; rounds 1–4 (scratch) | 11:13:07–11:13:11; 11:26:38–11:30:27 |
| first placement and build (rounds 5–6) | 11:30:34–11:32:09 |
| restructure; round 7; final placement, build, rounds 8–9 | by 11:33:56; 11:34:58; 11:35:54–11:36:07 |
| pre-checks; verifier edits; archive baseline | 11:36:30–11:36:40; 11:36:56; 11:37:30 |
| rehearsal; dry run; checker dry runs | 11:38:08–11:38:12; 11:38:43–11:38:56; 11:39:36–11:43:49 |
| verifier run (only run) | 11:44:02–11:45:36 |
| archives re-checked; inclusion; correspondence; negative control | 11:45:55; 11:46:37; 11:46:59; 11:47:16 |
| root `scripts/verify.sh` replica; anchoring count (final) | 11:48:05–11:48:44; 11:55:39 |
| report drafting began; report placed; commit | 11:50:27; in the hand-back |

## Attribution and citation check

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable
5.1 session; the commit carries `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>` and
`Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>`.

**Citation check** (scratch `citation_check.py`, reading this report, the new evidence's printed statements, the four
modules and the tracked file list): final run (11:56:01 GMT, repeated after this sentence was added): 308 backticked
spans outside fenced code (265 distinct), all classified — 263 identifiers or expressions of the printed statements and
sources, 17 repository paths, 8 scratch files or paths, 6 hashes, 4 branches, 9 quoted outputs, fragments, commands or
paths, 1 symbolic — 0 unresolved; 1 relative link, resolving. Run 1 had left 10 spans (wildcard names, the brief's
unadopted names, verifier fragments), fixed by rewording and two new classes.
