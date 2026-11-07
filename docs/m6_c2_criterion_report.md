# Stage-record congruence (L7′) and the factorised finite candidate-comparison criterion C2 (L7″) (correspondence report)

Status: **COMPLETE within its bounded scope** (written 2026-11-07 from 18:08:48 GMT). Four new modules, **51 named
declarations (50 theorems, 1 definition)**, compiled and kernel-checked by the verifier's only run
(`verify_parity: PASS`, §Verification). **Both Appendix C statements closed exactly as stated**: `stageRecord_congr`
is L7′ and `candidateCriterion` is L7″ — the conformance probe accepted each BARE name at the Appendix C type copied
from `docs/m6_finite_reduction_audit_report.md`. No obstruction, nothing weakened; the optional Λ corollary is proved.
§A–§E as commissioned; then item 1, verification, edits, clock, attribution.

Provenance. Preflight 2026-11-07 17:21:49 GMT: toplevel `/Users/liamwelsh/Claude/turmite-lean`, HEAD
`b3b4de211aa6c799e23d105f3e4fcdf630db9283` on `lean/m6-c2-criterion-2026-11-07`, the unfiltered porcelain exactly 17
lines, all `??` (the author's `backups/` and sixteen `docs/postrelease_*` entries, untouched); the three destinations
absent (17:21:57); the commission 87 lines, sha256 `04480dddf8e72d1838b264e5ec96d77a29f2b0fe6fe60a9cf2aa84698185a74f`.
**Branch**: created by the orchestrating session at 2026-11-07 17:06:53 GMT from `b3b4de21…` (the HEAD of
`lean/m6-finite-observations-2026-11-07`) with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c …`, after
checking `rev-parse --show-toplevel` and HEAD in the same command, because the classifier refuses agents' branch
commands; this agent ran no branch command. Verbatim record:
[m6_c2_criterion_instruction_verbatim.md](m6_c2_criterion_instruction_verbatim.md), written in scratch at 17:22:57
before any other work and placed with one `cp` (`tail -n 87 … | cmp -` empty at 17:23:21; the tail's sha256 is the
commission's). **Protected trees**: no command of this agent read, listed or wrote a file in
`/Users/liamwelsh/Claude/vant-hunts` or `/Users/liamwelsh/Claude/Turmites`, changed into them or ran anything there;
no manuscript was opened. **Anchoring, on the submitted text** (this run's own transcript, read-only, by the scratch
`wire_count.py`; counts in §Clock): every Bash command began with `cd`; every git invocation was
`git -C /Users/liamwelsh/Claude/turmite-lean …`, and `rev-parse --show-toplevel` is checked immediately before the
`git add` and the `git commit` (which follow the final count and are left to the orchestrating session's re-check);
Python only as `python3 -I`. **Two deviations, both read-only**: one assistant message (≈ 17:24) carried THREE Bash
calls — three `sed -n` reads of `TurmiteLean/Parity/StoredArcs.lean`, each beginning with `cd` to the repository —
contrary to the one-call rule; and five commands began with `cd` to the scratchpad's parent (`…/scratchpad`) rather
than to `…/scratchpad/c2_criterion`, to read the previous agent's scripts and the orchestrator's hash list. Nothing
was mutated by them and no protected tree was inspected. No permission refusal occurred; nothing was evaluated,
enumerated or replayed.

## A. General stage-record congruence (L7′, `StageCongruence.lean`)

The Appendix C statement, verbatim (lines 505–509 of the audit report):
`∀ (σ σ' : SymbolField) (V : Cell → Bool), tiling σ' = tiling σ → Exchanged σ' = Exchanged σ → Exchanged (lapSymbols σ') = Exchanged (lapSymbols σ) → (∀ x : Cell, (stageRecord σ V).erase.PiDom x → parity (σ' x) = parity (σ x)) → stageRecord σ' V = stageRecord σ V`.
`stageRecord_congr (σ σ' : SymbolField) (V : Cell → Bool) (h) (hE) (hE1) (hπ)` states exactly this, binder names and
order included: four hypotheses, no actual-return, blankness, oddness, certificate or reflection hypothesis.

Proof: the reviewed `StoredArcState.mk_congr` (the pattern of `stageRecord_toggleOn`), its ten bullets in order —
arcs0 `rw [h, onGamma_eq_of_tiling h]`; arcsAtt `onCompanion_eq_of h hE`, `h`; arcs1 and arcsFos in the lapped tiling,
equal by `tiling_lap_eq_of h hE` (=: `h1`), through `onGamma_eq_of_tiling h1` and `onCompanion_eq_of h1 hE1`; c0
`visitCount_eq_of_tiling h`; F0 `hE`; c1 `visitCount_eq_of_tiling h1`; F1 `hE1`; N by `rfl` (both read V); π by
`hπ x hx'`, where `hx'` is the σ-side membership that `mk_congr` supplies. **The dependent domains**: `mk_congr`
substitutes the arc fields BEFORE N and π are compared, each membership proof taken in its own record; equality of the
records or of their domains is never assumed. `stageRecord_congr_piDom` derives the equality of the two Π-domains from
`h`, `hE`, `hE1` alone (its three arc fields, by the same lemmas), with no parity hypothesis.

## B. Authentic-blank-return C2 (L7″, `CandidateCriterion.lean`)

`candidateCriterion (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (hR) (ho) (hV)` is the
Appendix C statement verbatim (lines 512–521; type-checked as such by the conformance probe and textually compared by
the correspondence checker): from `RealisesArcs R blank i`, `RotorOracleCorrect blank blank_blockAligned i R o` and
`visitedIter j blank emptyVisited = visitedIter i blank emptyVisited`,

```
(RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o) ↔
  ((∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x)) ∧
    (∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) ∧
    (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) ∧
    (∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = parity (lapIter j blank x)))
```

**Forward** (`criterion_forward`, from `hRj : RealisesArcs R blank j` and `hoj` alone — none of `hR`, `ho`, `hV`):
`RealisesArcs.rotorLookup_correct` at j with `W_returnTime_symbols`; F0, F1 and π are the realisation fields `hRj.F0`,
`hRj.F1`, `hRj.π` (the restricting hypotheses are accepted and not needed). **Reverse**
(`candidateCriterion_reverse`): exactly `hR`, `ho`, `hV` and the four comparisons (call them h1–h4); every chain lemma
takes the first k of these seven and nothing else, in the commission's order:

| step | theorem(s) | derives | from |
|---|---|---|---|
| 1 | `criterion_rotor_eq` | the FULL rotor fields at T_j and T_i agree | h1 and `RealisesArcs.rotorLookup_correct` at i on visited cells; on unvisited cells both returns carry the blank start symbol (`unvisited_symbols_start`, `W_returnTime_visited`, hV) — **the only use of blankness** |
| 2 | `criterion_tiling_eq`, `criterion_visitCount_eq`, `criterion_onGamma_eq` | current tilings, counts, origin curves | `tiling_eq_of_rotor`, `visitCount_eq_of_tiling`, `onGamma_eq_of_tiling` |
| 3 | `criterion_exchanged_eq` | the current exchange sets | **the exchange rule** `exchanged_iff` (count 2) and `not_exchanged_of_zero` (count 0); count 1: h2 and `hR.F0` |
| 4 | `criterion_tiling_lap_eq`, `criterion_tiling_succ_eq`, `criterion_visitCount_lap_eq`, `criterion_visitCount_succ_eq` | next tilings and counts | `tiling_lap_eq_of`; the stage j + 1 through `lapIter_succ'` |
| 5 | `criterion_exchanged_succ_eq`, `criterion_exchanged_lap_eq` | the next exchange sets | the same case analysis at T_{j+1}: h3 and `hR.F1`; `lapIter_succ'` for the `lapSymbols` form |
| 6 | `criterion_arcs_eq`, `criterion_piDom_iff`, `criterion_piDom_iff_record` | the four arc fields of `observeArcs blank j` and `observeArcs blank i`, hence their Π-domains, and R's (`RealisesArcs.piDom_iff`) | steps 2–5; the fossil arcs in the tiling of stage j + 1 |
| 7 | `criterion_parity_eq` | parities at T_j and T_i agree on the input's Π-domain | the bridge `observeArcs_eq_stageRecord`; membership carried to the candidate's domain and R's by step 6 BEFORE h4 is applied; `hR.π` |
| 8 | `criterion_stageRecord_eq`, `criterion_observeArcs_eq`, `criterion_realises`, `criterion_rotorOracleCorrect` | equal stage records; `observeArcs blank j = observeArcs blank i`; realisation; oracle correctness at j | L7′ (`stageRecord_congr` with steps 2, 3, 5, 7); the actual-stage bridge on both sides with hV; the unchanged `realisesArcs_iff_eq` with `RealisesArcs.eq_observeArcs`; step 1 at the oracle's cells |

**Why the π clause is not vacuous**: h4 is usable only at cells of the CANDIDATE's Π-domain; step 7 obtains that
membership, for every cell of the input's domain, from step 6 — the domain correspondence is proved, never assumed.
**Not assumed in the reverse direction**: candidate realisation, candidate oracle correctness, equality of the full
rotor fields, of the exchange sets or of the records (the checker scans every premise of the 20 chain lemmas).
**Timestamps**: the rotor and π comparisons read T_j (`lapIter j blank`), F0 the stage j, F1 and the fossil geometry
the stage j + 1 (`lapIter (j + 1) blank`); `lapIter_succ'` gives the next stage. No oddness hypothesis; j = i is not
assumed.

## C. The finite-list reformulation (`CriterionFinite.lean`)

**Exact lists exist** (`∀ x, P x ↔ x ∈ L`): `exists_visited_list` (and `exists_nodup_visited_list`) for the common
visited set — `visited_finite` at the return time with `W_returnTime_visited`; `exists_countOne_list` and
`exists_countOne_next_list` for the cells passed exactly once at stages j and j + 1 — they are origin-curve cells,
finite by `originCells_finite` with `finiteOrigin_iter`; `exists_piDom_list` for the candidate's Π-domain. **The
companion contribution**: Π is NOT assumed finite nor inside the visited set; every cell of it lies on a companion of
the stage j + 1 (`piDom_companionCell_succ`: the bridge, `stageRecord_piDom`, `lapIter_succ'`), and the companion
cells are finite by the reviewed `companionCells_finite` (`PrefixPresentation.lean`: finitely many attachment sites,
four sides each, every curve component finite by `component_finite_of_finiteRotorSupport`) at the finite rotor support
`finiteRotorSupport_iter (j + 1) blank …`. Two generic helpers, `exists_list_of_finitePorts` and
`exists_exact_list_of_cover` (a classical filter, the one `open Classical in`).

**The list form**: `CriterionLists R o j L L1 L2 LPi` is the four comparisons over four lists; `criterionLists_iff`
proves it equal to the right-hand side of L7″ under the four exact presentation hypotheses, so
`candidateCriterion_lists` is C2 over lists; `exists_criterion_lists` supplies presentations and
`candidateCriterion_exists_lists` packages both. **Invariance**: `criterionLists_congr` (member-equivalent lists,
`∀ x, x ∈ L ↔ x ∈ L'` for each list), `criterionLists_perm` (reordering, `List.Perm.mem_iff`), `criterionLists_dup`,
`criterionLists_dup_countOne`, `criterionLists_dup_countOne_next`, `criterionLists_dup_piDom` (a duplicated entry,
through `mem_cons_iff_of_mem`). **Scope**: these are classical existence theorems — not an executable candidate-domain
generator; they resolve neither U1 (an executable representation of the record) nor U2. The indices i and j are
semantic theorem parameters, not newly permitted inputs to a parity-recovery rule.

## D. The completed-observation corollary (`CriterionObservation.lean`)

Input authentic at the blank return i (`hR`, `ho`, `hov`), the reviewed observer completed
(`hc : (exploration R ov fuel).queue = []`), E := `(exploration R ov fuel).positives`, its ACTUAL positive list.
`observation_positives_eq_visited`: E is exactly the input's visited set (`exploration_complete_of`). For a candidate
whose visited set is exactly E (`hE`): `visitedIter_eq_of_positives` gives the hypothesis hV of L7″;
`visOracleCorrect_of_visited_eq` gives `VisOracleCorrect blank blank_blockAligned j R.erase ov` for the SAME oracle on
the same R-defined domain `{u // ¬ R.erase.NDom u}`; `rotors_comparison_iff` and `rotors_comparison_iff_visited`
restate C2's rotor comparison over the CAPTURED values `(observation R o ov fuel).rotors` — the T_i lookup on E
(`observation_rotors_eq_of_complete`), the values inside `R.Material` recovered from the record. Hence
`candidateCriterion_of_observation`:
`RealisesArcs R blank j ∧ RotorOracleCorrect … j R o ∧ VisOracleCorrect … j R.erase ov` — the full compatibility
package of `blankLabelSet` — holds exactly when the captured rotor values agree with T_j and the stored F0, F1 and π
comparisons hold. **The optional Λ corollary is proved**: `blankLabelSet_iff_criterion` restates Λ as the existence of
an odd j with visited set E passing those comparisons with label v (oddness only because Λ carries it; j a semantic
parameter, not an enumeration). No new external query and no executed-transcript claim: the F0, F1 and π comparisons
are reads of the stored record, separate from every external oracle question.

## E. The remaining operational gaps (NOT done)

Candidate replay or enumeration; the procedure P; achievement (c) and any terminating uniform recovery rule or budget;
the truth of (a)_R or (b)_R; Λ's cardinality; any parity-recovery rule or recovered label; an executable record
representation (U1) and U2; the spatial-carrier lemmas L4, L5 and L7 of Appendix C; empirical execution (no Golly run,
extraction, synthetic witness or validation rerun); residual elimination; Addendum 4.

## Item 1 — the appended update to the determination report

`docs/m6_current_data_determination_report.md` gained §15 "Update (appended by the m6-c2-criterion milestone,
2026-11-07 GMT)", 16 lines, 3,895 bytes, appended by one `cat` between 17:53:19 and 17:53:35 GMT:
`determination_equiv` proves (a)_R ⇔ (b)_R through `observed_oracles_eq`; §4.3's "No converse is claimed" is qualified
for R ((a)_R ⇒ (b)_R holds there; nothing changes for 𝒮_cert or other starts); §4.2 (b)'s unqueried-cell gap is
qualified for R (closed by the completed transcript among authentic blank returns sharing R); neither property has
been proved true, no label recovered, no implication to (c) formalised, the vacuity warning stands; the observer is a
mathematical operational model, not an executable record representation (U1 open); this milestone's results are
reported here. **Prefix check** (`determination_report_prefix_check.txt`): the first 79,777 bytes are identical to the
original of `b3b4de21…` (`head -c 79777 … | cmp -` empty; sha256
`06992bd11751546a585d9b41aaede8ab41f2486ad5e33c11e7a4f8dfd123b864` both), new size 83,672 bytes (357 lines), numstat
`16 0`.

## Verification

* **Compile rounds** (scratch `rounds.txt`): round 0 (17:27:35), a probe of the reviewed signatures whose deliberate
  false `example` was reported; round 1 (17:39:07, `StageCongruence` and `CandidateCriterion` combined) and round 2
  (17:41:41, all four) silent at the first attempt; each tail probe reported exactly one error at its line;
  `lake build TurmiteLean.Parity.All` 178 jobs (17:44:09–17:44:12); `lake env lean` per module silent. No `simp`,
  `unfold`, `omega` or `decide` tactic; no pattern-matching lambda (no matcher record).
* **Conformance probe** (`appendix_c_conformance.txt`, 17:44:52): the two Appendix C blocks copied by script from the
  audit report, two `example`s typed by them and proved by the bare names `stageRecord_congr` and
  `candidateCriterion`: exit 0, no error or warning; axioms `[propext, Classical.choice, Quot.sound]`.
* **Pre-checks** (17:45:09): 51 names by the generator's regex (no docstring line matches), none an existing record;
  `#check @` of all: no error or warning; `#print axioms` of `stageRecord_congr`, `candidateCriterion`,
  `candidateCriterion_reverse`, `candidateCriterion_lists`, `candidateCriterion_of_observation` and six more:
  `[propext, Classical.choice, Quot.sound]`; no forbidden or excluded word; no `All` import; Parity closures 24 / 122
  / 124 / 132 modules (incl. each module) — the last three contain `SemanticState`'s 114, whose 8 adapter modules
  (`Visited2Lookup` and the like) are used by nothing here.
* **Dry run** (17:48:51–17:49:04, nothing written to the repository): the generator on a scratch copy (5,125 = 5,074 +
  51), statements and `scripts/parity/KernelAudit.lean` into scratch: 9,069 records, the new ones exactly the 51
  declarations — no auxiliary record of any kind, none of an existing name. Checker dry runs (17:49:50–17:59:01):
  inclusion passed and its failure test exited 1; the first correspondence dry run exposed a defect of the checker (it
  split the corollary at the first `↔`, inside the `hE` premise), fixed before the genuine run.
* **The verifier, its only run** (`EVIDENCE=docs/m6_c2_criterion_evidence sh scripts/verify_parity.sh`,
  17:59:24–18:01:00): exit 0; last line `verify_parity: PASS`; 0 lines containing warning or error; 155 `Compiled`
  lines (151 + 4); `Proof-source scan passed for 157 Lean files`; `Prepared signatures for 5125` (5,074 + 51);
  `Kernel dependency audit passed for 9069` (9,018 + 51);
  `Preserved all 548 baseline named signatures and 1198 kernel dependency records.` Outputs byte-identical to the dry
  run. No failed run, no rerun.
* **Inclusion** (`inclusion_check.py`, exit 0): all 5,074 prior signatures identical; added exactly the 51
  (StageCongruence 2, CandidateCriterion 22, CriterionFinite 20, CriterionObservation 7); all 9,018 prior records
  identical; the 51 new records are the declarations themselves, **0 auxiliaries**, no equation, unfolding or simp
  record, none of an existing name; axiom sets: 49 `[propext, Classical.choice, Quot.sound]`,
  `exists_list_of_finitePorts` `[propext, Quot.sound]`, `mem_cons_iff_of_mem` `[propext]`.
* **Statement correspondence** (`statement_correspondence_check.py`, ends `sys.exit(0 if ok else 1)`): 244 PASS, 0
  FAIL, `exit: 0` — (a) Appendix C: printed statements equal to Lean's printing of the copied Appendix C expressions
  (exact) and to the raw text after a documented coarse normalisation; (b) exact printed statements of all 20 chain
  lemmas and the packages, every premise one of the seven, none illicit; (c) source order 1 → 8, each step's
  citations, the π step citing step 6 before h4, blankness in one proof only; (d) timestamps; (e) the list theorems
  and their exact presentations; (f) the corollary's captured data, no `Query` or transcript; (g) 37 reviewed blocks
  byte-identical to the prior evidence's; (h) the prefix sha256 and the appended sentences; (i) scope sentences,
  imports, no placeholder. It supplements, not replaces, the reading above. **Negative controls** (fresh scratch
  roots, the unchanged checker; `statement_correspondence_negative_control.py`): the premise
  `RealisesArcs R blank j →` inserted before the conclusion of `candidateCriterion_reverse`: 3 FAIL, exit 1; the
  premise `(∀ (x : Cell), rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) →`: 3 FAIL, exit 1; the
  repository files' sha256 unchanged in both.
* **Refusal rehearsal** (scratch replica, `lake`/`lean` shimmed, 17:48:06–17:48:10): `total: 62 ok, 0 failed` — 61
  refusals, each exit 2, "Nothing was built or written", no build attempt (EVIDENCE unset;
  `docs/m6_finite_observations_evidence` in seven spellings incl. alias and descendants; the 48 earlier archives; an
  existing directory, file and `existing symlink docs/existing_symlink (dangling)`; outside docs; docs itself) and the
  control (exit 1 at the shim, replica only); docs-tree snapshot `09369b58…ac80` before = after.
* **Archives**: the 49 archives' 343 files hashed at 17:46:55 (= the orchestrator's list, 343 OK); after the run and
  again after the evidence writes `shasum -a 256 -c`: 343 OK; porcelain and `git diff --stat HEAD` over them empty.
  Whole-tree baseline (4,497 files): 4,493 OK, exactly four differ — `TurmiteLean/Parity/All.lean`,
  `scripts/verify_parity.sh`, `scripts/parity/TheoremStatements.lean`, `docs/m6_current_data_determination_report.md`.
  **Root verifier** on a fresh scratch replica (without `.git`, `backups`, `docs/postrelease_*` and `.lake`, then
  `.lake/build` copied): exit 0; 738 declarations; 36 files; 1552 audited; 548 / 1198 preserved; its three regenerated
  files byte-identical to the tracked copies.
* **Evidence**: `docs/m6_c2_criterion_evidence/`, 15 files (the verifier's three, its output, the rehearsal log, the
  root-verifier output, the conformance probe, the prefix check, both checkers with outputs, the control driver and
  both control logs).

## Edits to existing files

* `scripts/verify_parity.sh`, exactly four edits before any verification write: the header milestone line now ends
  `m6-finite-projection, m6-lawful-exploration, m6-finite-observations and m6-c2-criterion milestones).`; the header
  archive list ends `docs/m6_finite_projection_evidence, docs/m6_lawful_exploration_evidence,` /
  `docs/m6_finite_observations_evidence) or a path`; the 49th `historical` entry
  `'docs/m6_finite_observations_evidence'`; the compile loop
  `… DeterminationEquivalence StageCongruence CandidateCriterion CriterionFinite CriterionObservation All`; `sh -n`
  passes; 6 insertions, 4 deletions; the 49 entries equal the header list and the orchestrator's list, in order.
* `TurmiteLean/Parity/All.lean`: four imports appended. `scripts/parity/TheoremStatements.lean`: regenerated by the
  verifier, +51 lines, 0 deletions. `docs/m6_current_data_determination_report.md`: the item-1 append (+16, 0).
  Nothing else changed.
* **Deviations from the brief.** (1) The Π-list uses the reviewed `companionCells_finite`, which packages exactly the
  brief's flatMap over sites × four sides of finite components, instead of re-deriving it. (2) Extra declarations:
  `criterion_visitCount_lap_eq`, `criterion_piDom_iff_record`, `exists_nodup_visited_list`,
  `exists_countOne_next_list`, `piDom_companionCell_succ`, `candidateCriterion_exists_lists`, `mem_cons_iff_of_mem`;
  the duplicate lemmas for the other three lists are named `criterionLists_dup_countOne`,
  `criterionLists_dup_countOne_next`, `criterionLists_dup_piDom`. (3) Extra evidence: the control driver. (4) The
  read-only anchoring deviations stated in the provenance paragraph.

## Clock

GMT, 2026-11-07, from `date -u` (scratch `clock.txt`).

| event | time |
|---|---|
| commission received (orchestrator); branch created (orchestrator) | ≈ 17:06; 17:06:53 |
| brief confirmed; preflight; record written; placed | 17:21:43; 17:21:49; 17:22:57; 17:23:21 |
| round 0; rounds 1–2 (scratch); placement and build; tail probes; conformance probe | 17:27:35; 17:39:07, 17:41:41; 17:44:09–17:44:12; 17:44:35; 17:44:52 |
| pre-checks; verifier edits; archive baseline; rehearsal; dry audit; checker dry runs | 17:45:09; 17:46:44; 17:46:55; 17:48:06–17:48:10; 17:48:51–17:49:04; 17:49:50–17:59:01 |
| item-1 update drafted; appended | 17:53:01; 17:53:19–17:53:35 |
| verifier run (only run) | 17:59:24–18:01:00 |
| archives re-checked; inclusion; correspondence; controls; root `scripts/verify.sh` replica; whole tree | 18:01:33; 18:02:22; 18:02:44; 18:03:06, 18:03:17; 18:04:44–18:05:29; 18:06:04 |
| report drafting began; final anchoring count; report placed; commit | 18:08:48; 18:13:15 (164 Bash commands, all beginning with cd: 79 repository, 80 scratch, 5 scratchpad parent; 2 name a protected path as text only; 46 python3, all -I; 7 git, all git -C; 162 messages, one with three calls); in the hand-back |

## Attribution and citation check

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude
Fable 5.1 session; the commit carries both `Co-Authored-By` trailers (Opus 5.5, then Fable 5.1).

**Citation check** (scratch `citation_check.py`, reading this report, the new evidence's printed statements, the four
modules and the tracked file list): final run (run 7, 18:15:15 GMT, on this final text): 283 backticked spans outside
fenced code (231 distinct), all classified — 218 identifiers or expressions of the printed statements and sources, 24
repository paths or evidence files, 8 scratch files, 7 commands, 6 hashes, 6 quoted evidence outputs, 5 quoted
fragments of the edited verifier, 3 symbolic, 2 branches, 1 path, 1 scratch path, 1 evidence-script fragment, 1 name
resolved by Lean (Quot.sound) — 0 unresolved; 1 relative link, resolving. Earlier runs, reported honestly: run 1
crashed on the 290-character inline span of the L7′ statement (a file-name probe of the checker, guarded since), run 2
left the command sed -n unclassified (allowed as a command word since); runs 3–6, on earlier versions of this text,
gave the same output.
