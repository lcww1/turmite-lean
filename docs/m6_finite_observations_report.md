# Finite lawful observations determine the permitted oracle data on R; (a)_R ⇔ (b)_R (correspondence report)

Status: **COMPLETE within its bounded scope** (written 2026-11-07 from 16:35:18 GMT). Three new modules, **111 named
declarations (95 theorems, 15 definitions, 1 inductive type)**, compiled and kernel-checked by the verifier's only run
(`verify_parity: PASS`, §Verification). **Every proposed theorem closed; no obstruction; nothing weakened.** One
forced rename: the observer is `observation` (the reviewed `observe σ₀ i : ObservableState` of `Observable.lean` owns
the name), its theorems `observation_*`. §A arbitrary-input execution; §B authentic-return completeness; §C (a)_R ⇔
(b)_R; §D what stays open.

Provenance. Preflight 2026-11-07 15:46:39 GMT: HEAD `f0631e9bc5ae24be7ea54545e84ca3e24e5d86f5` on
`lean/m6-finite-observations-2026-11-07`; the unfiltered porcelain exactly 17 lines, all `??` (the author's `backups/`
and sixteen `docs/postrelease_*` entries — untouched, uncommitted); the three destinations absent (15:46:46); the
commission 90 lines, sha256 `4df2ffc6442c2cdd870dc8e16791be5b09b8c95b36c81684121b6fb282b8f426`. **Branch**: created by
the orchestrating session at 2026-11-07 15:37:06 GMT from `f0631e9b…` (the HEAD of
`lean/m6-lawful-exploration-2026-11-07`) with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c …`, after
checking `rev-parse --show-toplevel` and HEAD in the same command, because the classifier refuses agents' branch
commands; this agent ran no branch command. Verbatim record:
[m6_finite_observations_instruction_verbatim.md](m6_finite_observations_instruction_verbatim.md), written in scratch
at 15:47:46 before any other work and placed with one `cp` (`tail -n 90 … | cmp -` empty at 15:48:12; the tail's
sha256 is the commission's). **Protected trees**: no command of this agent read, listed or wrote a file in
`/Users/liamwelsh/Claude/vant-hunts` or `/Users/liamwelsh/Claude/Turmites`, changed into them or ran anything there;
no manuscript was opened. **Anchoring, on the submitted text** (this run's own transcript, read-only, by the scratch
`wire_count.py`; counts in §Clock): every Bash command began with `cd` to the repository or to
`…/scratchpad/finite_observations`; every git command was `git -C /Users/liamwelsh/Claude/turmite-lean …`, and
`rev-parse --show-toplevel` is checked immediately before the `git add` and the `git commit` (which follow the final
count and are left to the orchestrating session's re-check); Python only as `python3 -I`. **One assistant message
carried TWO Bash calls** (16:28:52: the placement `cp` of `verify_parity_output.txt` and of
`refusal_rehearsal_log.txt`, each beginning with `cd` to the repository), contrary to the one-call rule; both copies
were verified byte-identical; no protected tree was inspected. No permission refusal occurred; nothing was evaluated,
enumerated or replayed.

## A. Arbitrary-input execution properties (items 1–2, determinism)

**Interface (item 1).** `observation R o ov fuel` has exactly four operational inputs: R, its restricted oracles `o`
(on `{c // ¬ R.Material c}`) and `ov` (on `{u // ¬ R.erase.NDom u}`), and a public fuel used solely to totalise the
reviewed exploration — no start field, index, presentation, bounding box, certificate, proof, parity answer or budget.
It runs the unchanged `exploration R ov fuel`; on exhaustion it is `Observation.exhausted (exploration R ov fuel)`,
with no rotor question; on completion `Observation.completed` with the rotor sample over E =
`(exploration R ov fuel).positives` in E's order: `rotorLookupQ` reads the record on `R.Material` and asks `o` once
outside it; its value is `StoredArcState.rotorLookup` (`rotorLookupQ_fst`), its questions those of `lookupTileQ`
(`rotorLookupQ_snd`). The sampling needs no budget (bounded by |E| structurally). Blankness occurs only in §B's
proofs; no oracle answer is replaced by a blank inference. **Classical content.** The only pointwise classical domain
decisions: `R.erase.NDom u` inside the reviewed `visitedLookupQ` and `R.Material x` inside `rotorLookupQ`
(`Classical.propDecidable`; `rotorLookupQ` is the only definition under `open Classical in`); `y ∈ s.discovered`,
`queue = []` and the Boolean answers are computable; the stored reads are the reviewed record functions (the stored N;
`StoredArcState.materialRotor`, whose own classical content, `recoverTile` and `tileFrom`, is documented in
`StoredArcs.lean`). **A mathematical operational model: U1 is not resolved.**

**The bridge and the combined transcript (item 2).** `VisQuestion.toQuery q := .vis q.cell q.answer` (the existing
`Query` unchanged); `ExploreState.queries` maps the transcript in order (`ExploreState.queries_eq`); lawfulness and
agreement are the same propositions (`VisQuestion.toQuery_lawful`, `VisQuestion.toQuery_agreesWith`, `Iff.rfl`).
`Observation.transcript` is `s.queries` on exhaustion, `s.queries ++ qs` on completion. New projections `Query.cell`,
`Query.visCell`, `Query.rotorCell` state the per-type duplicate-freedom.

| theorem | exact hypotheses (beyond R o ov fuel) | what it proves |
|---|---|---|
| `observation_of_complete`, `observation_of_pending`, `observation_state`, `observation_isComplete_iff`, `observation_isComplete_iff_completedOutput` | `(exploration R ov fuel).queue = []` / `≠ []` | the explicit branches; the state is the unchanged exploration; completion ⇔ empty queue ⇔ a finished answer exists |
| `observation_transcript_of_complete`, `observation_transcript_of_pending`, `observation_rotorQuestions_of_pending`, `observation_transcript_eq`, `mem_observation_transcript`, `mem_observation_rotorQuestions`, `observation_rotorQuestions_cells` | the queue shape where relevant | transcript = queries ++ (sample on E) on completion, = queries on exhaustion; rotor questions only on completion, one per cell of E outside the material, in E's order |
| `observation_transcript_lawful`, `observation_vis_lawful`, `observation_rotor_lawful` | membership | every event is `Query.Lawful R`; `.vis u b` ⇒ `¬R.erase.NDom u`; `.rotor x r` ⇒ `¬R.Material x` |
| `observation_vis_answer`, `observation_rotor_answer`, `observation_transcript_agrees` | membership | `(u, b)` is a captured answer, `b = visitedLookup R.erase ov u`; `x ∈ E`, `(x, r)` among the rotor values, `r = R.rotorLookup o x`; the transcript agrees with (o, ov) |
| `observation_visCells_eq`, `observation_visCells_nodup`, `observation_rotorCells_nodup` | — | no cell asked twice within either question type |
| `observation_rotorQuestions_le`, `observation_rotorQuestions_le_rotors`, `observation_rotors_length_of_complete`, `observation_rotors_eq_of_complete`, `observation_transcript_length` | (`hc`) | at most \|E\| rotor questions; questions ≤ rotor values read = \|E\| (stored reads separate); events = external visitedness questions + rotor questions |
| `observation_stable`, `observation_transcript_stable`, `observation_complete_eq` | `(exploration R ov n).queue = []`, `n ≤ m`; both fuels complete | larger fuel gives the same observation; two completing fuels agree, through `max n m` |
| `observation_det`, `observation_transcript_det`, `observation_state_det` (`observation_agree_vis`, `observation_agree_rotor`, `rotorSample_det`, `rotorLookupQ_det`) | o' ov', agreement on `(observation R o ov fuel).transcript` only | `observation R o' ov' fuel = observation R o ov fuel` |

**Determinism, in the commission's order.** The visitedness part of the agreement gives
`exploration R ov' fuel = exploration R ov fuel` (`exploration_det`), hence the same completion status and the same E;
only then, on that same E, the rotor part gives `rotorSample R o' E = rotorSample R o E`; the two sampling domains are
derived equal, never assumed. Supporting layer: `rotorLookupQ_*` (branches, event, ≤ 1, determinism), `rotorSample_*`
(values, questions exactly at the cells outside the material, lawful, answers used, ≤ |L|, duplicate-free, only rotor
questions, determinism). Inauthentic inputs get exactly this section.

## B. Authentic-return completeness of the finite observations (item 2's bound, items 3–4)

Hypotheses: σ₀ hb i R o ov, `RealisesArcs R σ₀ i`, `VisOracleCorrect σ₀ hb i R.erase ov` (never observer inputs); V
the actual visited set; no rotor correctness is used here.

| theorem | exact hypotheses beyond hR hov | what it proves |
|---|---|---|
| `observation_transcript_le` | fuel, every L with `∀ x, V x = true ↔ x ∈ L` | `transcript.length ≤ 1 + 5 * L.length` |
| `observation_transcript_bound_distinct` | fuel | `∃ L, L.Nodup ∧ (presentation) ∧ transcript.length ≤ 1 + 5 * L.length` — the 1 + 5m form |
| `observation_accounting`, `observation_lookups_le`, `observation_rotors_length_le`, `exploration_positives_le` | fuel, L presenting V | external visitedness questions ≤ lookups ≤ 1 + 4\|L\|; rotor questions ≤ rotor values read ≤ \|L\|; \|E\| ≤ \|L\| |
| `observation_complete_of_fuel`, `observation_terminates`, `observation_eventually_constant` | L, `1 + 4 * L.length ≤ fuel`; — | sufficient fuel (the witness from `exploration_terminates` lives in the proof); constant from some completing n on |
| `observation_zero_return` | `returnTime σ₀ ⋯ i = 0`, `1 ≤ fuel` | `observation R o ov fuel = Observation.completed (exploration R ov fuel) [] []` |

The bound: at most `1 + 4 * L.length` visitedness questions (`exploration_externalQuestions_le`, the reviewed
`exploration_lookups_le`) plus |E| ≤ |L| rotor questions (E ⊆ V by `exploration_sound`, E duplicate-free); exhausted
runs included. **Item 3, the blank trajectory**: two returns j, j' (no relation assumed), ONE R typing both pairs
(`o o'` share `{c // ¬ R.Material c}`, `ov ov'` share `{u // ¬ R.erase.NDom u}`), both authenticity packages
(`RealisesArcs`, `RotorOracleCorrect`, `VisOracleCorrect` at j and at j'), `hc : (exploration R ov fuel).queue = []`,
agreement of (o', ov') on `(observation R o ov fuel).transcript`. In order: (1) `observed_exploration_eq` (arbitrary
inputs; `exploration_det`), with `observed_same_completed_E`; (2) `observed_visited_eq`: both actual visited sets are
exactly E (`frontier_complete_blank` for j', `exploration_complete_of` for j); (3) `observed_vis_eq`:
`∀ u, ov' u = ov u`; (4) `observed_rotor_agree_on_E` (arbitrary inputs, `hc`): `o' ⟨x, h⟩ = o ⟨x, h⟩` at every x ∈ E
outside the material; (5) `observed_symbols_blank_outside`: outside E both actual symbol fields are `blank x`
(`unvisited_symbols_start` and step 2) — **the only place where blankness enters**; with starts σ₀ ≠ σ₀' the fields
outside E would be σ₀ and σ₀', so the conclusion is restricted to the blank trajectory although the frontier theorem
allows different starts; (6) `observed_rotor_eq`: `∀ c, o' c = o c` (on E by (4), outside E by both correctness
premises and (5)); (7) `observed_oracles_eq`, the package. The converse `agreesWith_of_oracles_eq` (arbitrary inputs)
and `observed_agree_iff`: among authentic blank returns sharing R, agreement with this finite transcript ⇔ equality of
both full oracle functions. **Not assumed**: equality of global oracle functions, symbol fields, return indices or
labels; no oddness (the zero return is covered: E = [], step 6 is all step 5). Completion is not an authenticity test:
for inauthentic inputs only §A holds, and an inconsistent oracle may exhaust any fuel.

## C. The conditional equivalence (a)_R ⇔ (b)_R (item 5)

From §4.1–§4.3 of [m6_current_data_determination_report.md](m6_current_data_determination_report.md): a situation is
(j, R, o, ov, e) with j odd, `RealisesArcs R blank j`, `RotorOracleCorrect blank blank_blockAligned j R o`,
`VisOracleCorrect blank blank_blockAligned j R.erase ov`; its label is `historyParity blank blank_blockAligned j e`.
Whole-record equality R_{S₁} = R_{S₂} is a hypothesis of the comparison, here substituted (one variable `R`, which
makes the two oracle domains coincide as types); the observer never decides equality of records; one shared e. In
outline (the full source definitions are checked verbatim by the correspondence check):

```
DeterminedByData := ∀ (j₁ j₂ : Nat) (R) (o₁ o₂) (ov₁ ov₂) (e), j₁ % 2 = 1 → j₂ % 2 = 1 →
  [authentic at j₁] → [authentic at j₂] → (∀ c, o₁ c = o₂ c) → (∀ u, ov₁ u = ov₂ u) →
  historyParity … j₁ e = historyParity … j₂ e
DeterminedByFiniteObservations := ∀ (j₁ : Nat) (R) (o₁) (ov₁) (e), j₁ % 2 = 1 → [authentic at j₁] →
  ∃ Q : List Query, (∀ q ∈ Q, q.Lawful R ∧ q.AgreesWith R o₁ ov₁) ∧
  ∀ (j₂ : Nat) (o₂) (ov₂), j₂ % 2 = 1 → [authentic at j₂] → (∀ q ∈ Q, q.AgreesWith R o₂ ov₂) →
  historyParity … j₂ e = historyParity … j₁ e
```

(a)_R formalises "the return indices i₁, i₂ are arbitrary odd numbers (not required equal: i is not permitted data)"
with "the oracle agreement required is equality of the FULL functions"; (b)_R formalises "a finite list Q of questions
q with `q.Lawful R` (R := R_{S₁}), carrying S₁'s answers" against every S₂ that merely agrees on Q — the conjunct
`q.AgreesWith R o₁ ov₁` keeps (b) from vacuity, and no whole-function equality enters it.
`determinedByData_imp_finite` ((a) ⇒ (b)): fuel from `exploration_terminates` inside the proof; Q := the completed
combined transcript, lawful (`observation_transcript_lawful`) and carrying S₁'s answers (`agreesWith_of_oracles_eq`);
an S₂ agreeing on Q has equal full oracle functions (`observed_oracles_eq`), and (a) gives the labels. This is the
converse §4.3 did not claim ("No converse is claimed"), obtained through the observer. `finite_imp_determinedByData`
((b) ⇒ (a)): equal functions agree with every question carrying S₁'s answers (`Query.agreesWith_of_eq`).
`determination_equiv`: (a)_R ↔ (b)_R. **An equivalence of properties**: it proves neither, does not establish that Λ
is a singleton, computes no label.

## D. Still open: the truth of those properties and a parity-recovery rule (NOT done)

* Whether (a)_R or (b)_R holds; Λ's cardinality; any label; any determination or non-determination claim on R. **The
  vacuity warning of §4.3**: on R alone, if i ↦ (R_i, o_i, ov_i) is injective on odd i, (a)_R holds trivially and
  recovers nothing; that injectivity is not established and not claimed — by the equivalence (b)_R would then hold
  equally without a recovery rule.
* C2; candidate replay or enumeration; the complete procedure P; achievement (c); a parity-recovery rule; an
  executable record representation (U1); empirical execution; residual elimination; Addendum 4.

## Verification

* **Compile rounds** (scratch `rounds.txt`): round 0 (15:57:15), a probe whose deliberate false `example` was
  reported; rounds 1–6 (16:06:23–16:12:53) — round 1: 101 error lines (the `observe` clash; two filter rewrites
  needing the predicate), rounds 2–6 silent; every tail probe reported exactly one error; build 174 jobs;
  `lake env lean` per module silent. No `simp`/`unfold`.
* **Pre-checks** (16:15:07–16:15:39): 111 names, none an existing record; `#check @` of all: exit 0, no error or
  warning; `#print axioms` of `observed_oracles_eq`, `observed_agree_iff`, `determination_equiv`, `observation_det`:
  `[propext, Classical.choice, Quot.sound]`; no forbidden or excluded word; closures 46/50/51 modules, no excluded
  one.
* **Dry run** (16:17:55–16:18:33, nothing written to the repository): generator on a scratch copy (5,074 = 4,963 +
  111), statements and `scripts/parity/KernelAudit.lean` into scratch: 9,018 records, no `eq_n`/`_simp_n`/`_unfold`
  record, none of an existing name. Checker dry runs (16:19:35–16:25:39) caught two defects of the correspondence
  checker itself (an arrow count inside the oracle types; a regex matching `Query.cell` as a redeclaration of
  `Query`), fixed before the genuine run.
* **The verifier, its only run** (`EVIDENCE=docs/m6_finite_observations_evidence sh scripts/verify_parity.sh`,
  16:26:10–16:27:47): exit 0; last line `verify_parity: PASS`; 0 lines containing warning or error; 151 `Compiled`
  lines (148 + 3); `Proof-source scan passed for 153 Lean files`; `Prepared signatures for 5074` (4,963 + 111);
  `Kernel dependency audit passed for 9018` (8,878 + 140);
  `Preserved all 548 baseline named signatures and 1198 kernel dependency records.` Outputs byte-identical to the dry
  run. No failed run, no rerun.
* **Inclusion** (`inclusion_check.py`, exit 0): all 4,963 prior signatures identical; added exactly the 111
  (Observation 86, ObservationCorrectness 20, DeterminationEquivalence 5); all 8,878 prior records identical; the 140
  new records are the 111 declarations and 29 auxiliaries — 22 generated by `inductive Observation` (recursor, cases,
  no-confusion, constructor-index, eliminator and size-of records; the constructors `exhausted`, `completed` with
  `.elim`, `.inj`, `.injEq`, `.noConfusion`, `.sizeOf_spec`), 5 recursion/matching auxiliaries (`rotorSample._f`,
  `._sunfold`, `.match_1`; `Observation.state.match_1`, `Query.cell.match_1`, reused by the other projections), 2
  `_proof_1_1` abstractions of `omega` goals; **no equation, unfolding or simp record**, none of an existing name;
  axiom sets ⊆ {propext, Classical.choice, Quot.sound}. Its failure exit was tested on a scratch copy missing one
  record: exit 1.
* **Statement correspondence** (`statement_correspondence_check.py`, ends `sys.exit(0 if ok else 1)`): 214 PASS, 0
  FAIL, `exit: 0` — (a) binders, (b) failure and completion branches, (c) the combined transcript and bridge, (d)
  query domains, answers, accounting, 21 reviewed blocks byte-identical to the prior evidence, (e) the full-oracle
  conclusion (each of `o' c = o c`, `ov' u = ov u` exactly once, after the last top-level arrow), (f) both properties'
  quantifiers (source and `#print`), (g) bound and fuel, (h) derivations (in `observation_det`, `exploration_det`
  before `rotorSample_det`), (i) scope sentences. It supplements, not replaces, the reading above. **Negative
  controls** (fresh scratch roots, unchanged checker): data — `observed_oracles_eq`'s agreement hypothesis replaced by
  `(∀ (c : { c // ¬R.Material c }), o' c = o c) →`: 3 FAIL, `exit: 1`; source — in `DeterminedByFiniteObservations`,
  `q.AgreesWith R o₂ ov₂` replaced by `∀ c, o₁ c = o₂ c`: 3 FAIL, `exit: 1`; the repository files' sha256 unchanged in
  both.
* **Refusal rehearsal** (scratch replica, `lake`/`lean` shimmed, 16:17:23–16:17:27): `total: 61 ok, 0 failed` — 60
  refusals, each exit 2, "Nothing was built or written", no build attempt (EVIDENCE unset; the new archive in seven
  spellings incl. alias and descendants; the 47 earlier archives; an existing directory, file and
  `existing symlink docs/existing_symlink (dangling)`; outside docs; docs itself) and the control (exit 1 at the shim,
  replica only); docs-tree snapshot `9c33594c…4024a1` before = after.
* **Archives**: the 48 archives' 329 files hashed at 16:16:40 (= the orchestrator's list); after the run and the
  evidence writes `shasum -a 256 -c`: 329 OK; porcelain and `git diff --stat HEAD` over them empty; whole-tree
  baseline 4,475 OK plus the three authorised edits. **Root verifier** on a fresh scratch replica: exit 0; 738
  declarations; 36 files; 1552 audited; 548 / 1198 preserved; its three regenerated files byte-identical to the
  tracked copies.
* **Evidence**: `docs/m6_finite_observations_evidence/`, 14 files (the verifier's three, its output, the rehearsal
  log, the root-verifier output, the `#print` file, both checkers with outputs, both control logs, their driver).

## Edits to existing files

* `scripts/verify_parity.sh`, exactly four edits before any verification write: the header milestone line now ends
  `m6-finite-projection, m6-lawful-exploration and m6-finite-observations milestones).`; the header archive list ends
  `docs/m6_finite_projection_evidence, docs/m6_lawful_exploration_evidence) or a path`; the 48th `historical` entry
  `'docs/m6_lawful_exploration_evidence'`; the compile loop
  `… ExplorationLabels Observation ObservationCorrectness DeterminationEquivalence All`; `sh -n` passes; 4 insertions,
  4 deletions; the 48 entries equal the header list and the orchestrator's list, in order.
* `TurmiteLean/Parity/All.lean`: three imports appended. `scripts/parity/TheoremStatements.lean`: regenerated by the
  verifier, +111 lines, 0 deletions. Nothing else changed.
* **Deviations from the brief.** (1) Names: `observation`/`observation_*` for `observe`/`observe_*` (forced by the
  clash); full branch equations `rotorLookupQ_stored`/`rotorLookupQ_external` beside the brief's question-list forms;
  `observation_isComplete_iff_completedOutput`. (2) `Query.agreesWith_of_eq` lives in `Observation.lean` (§B's
  converse uses it). (3) Stronger: `observation_transcript_le` needs no `L.Nodup` (unused by the proof); the 1 + 5m
  form is `observation_transcript_bound_distinct`. (4) Extra supporting declarations (listed above). (5) Extra
  evidence: the `#print` file, the source control and the driver. (6) `existing_verify_sh_output.txt` ends with the
  house-format line `verify.sh exit: 0` (measured exit 0). (7) The two-call message.

## Clock

GMT, 2026-11-07, from `date -u` (scratch `clock.txt`).

| event | time |
|---|---|
| commission received (orchestrator); branch created (orchestrator) | ≈ 15:27; 15:37:06 |
| brief confirmed; preflight; record written; placed | 15:46:32; 15:46:39; 15:47:46; 15:48:12 |
| round 0; rounds 1–6 (scratch); placement; build, per-module compile, tail probes | 15:57:15; 16:06:23–16:12:53; by 16:14:08; 16:14:18–16:14:47 |
| pre-checks; verifier edits; archive baseline; rehearsal; dry run; checker dry runs | 16:15:07–16:15:39; 16:16:25; 16:16:40; 16:17:23–16:17:27; 16:17:55–16:18:33; 16:19:35–16:25:39 |
| verifier run (only run) | 16:26:10–16:27:47 |
| archives re-checked; inclusion; correspondence; controls; root `scripts/verify.sh` replica; archives again | 16:28:22; 16:29:28; 16:29:54; 16:30:03, 16:30:11; 16:31:42–16:32:48; 16:33:38 |
| report drafting began; final anchoring count; report placed; commit | 16:35:18; 16:40:24 (153 Bash commands, all `cd`: 78 repository, 75 scratch; 3 name a protected path as text only; 31 `python3 -I`; 152 messages, one with two calls); in the hand-back |

## Attribution and citation check

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude
Fable 5.1 session; the commit carries both `Co-Authored-By` trailers (Opus 5.5, then Fable 5.1).

**Citation check** (scratch `citation_check.py`, reading this report, the new evidence's printed statements, the three
modules and the tracked file list), final run (16:42:54 GMT): 298 backticked spans outside fenced code (260 distinct),
all classified — 240 identifiers or expressions of the printed statements and sources, 11 commands, 9 repository
paths, 9 scratch files, 8 record suffixes, 5 wildcard names, 4 hashes, 3 verifier fragments, 2 branches, 2 quoted
outputs, 2 symbolic, 1 script fragment, 1 resolved by `#check`, 1 scratch path — 0 unresolved; 2 relative links,
resolving. Runs 1 and 4 had left 15 and 1 spans (wildcards, commands, suffixes), classified by three new classes.
