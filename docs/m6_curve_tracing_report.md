# Effective frozen-curve tracing and first-lap construction from finite symbol data, producing the two origin-curve domains needed by C2 (correspondence report)

Status: **COMPLETE within its bounded scope** (written 2026-11-08 from about 14:10 GMT). Six new modules, **157 named
declarations (132 theorems, 22 definitions, 1 structure, 2 inductive types)**, kernel-checked by the verifier's only run
(`verify_parity: PASS`). **Every commissioned target closed as stated or in a stronger form**; nothing was weakened. As
the brief anticipated, twelve operational definitions depend on `propext` — the decoder `tableSymbols` (the numeral of
the reviewed `blank`) and the eleven definitions that read it — and none on `Classical.choice` or `Quot.sound` (§A).

Provenance. Preflight 2026-11-08 13:22:36 GMT: toplevel `/Users/liamwelsh/Claude/turmite-lean`, HEAD
`7e1d0510a6e760724b2ce142e9537fd5474dcee4` on `lean/m6-curve-tracing-2026-11-08`, the unfiltered porcelain exactly 17
lines, all `??` (`backups/` and sixteen `docs/postrelease_*`; 1,514 with `--untracked-files=all`; 4,540 tracked files);
the three destinations absent (13:22:42). The brief (275 lines, sha256
`613abb37fca9fb1041a2b9894e2bab3b3bcdb62437c4ffb6044ef76e7fa01066`) and the commission (77 lines, sha256
`5fcc7a05e421135c05273915a0f0f99a54953f65f3c830674f96ca5085f2f1ec`) were confirmed by this agent's first command.
**Branch**: created by the orchestrating session at 13:06:56 GMT from `7e1d0510…` (the HEAD of
`lean/m6-blank-replay-2026-11-08`) with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c …`, after checking
`rev-parse --show-toplevel`, HEAD and the absence of modified tracked files in the same command, because the permission
classifier refuses agents' branch commands; this agent ran no branch command. Verbatim record:
[m6_curve_tracing_instruction_verbatim.md](m6_curve_tracing_instruction_verbatim.md), written in scratch at 13:23:27
before any other work and placed with one `cp` at 13:23:32 (`tail -n 77 … | cmp -` empty; the tail's sha256 is the
commission's). **Protected trees**: no command of this agent read, listed or wrote anything in
`/Users/liamwelsh/Claude/vant-hunts` or `/Users/liamwelsh/Claude/Turmites`, entered them or ran anything there; no
manuscript was opened. **Anchoring, on the submitted text** (this run's own transcript, read-only, by the scratch
`wire_count.py` at 14:17:14; counts in §Clock): exactly one Bash call per assistant message; every git invocation was
`git -C /Users/liamwelsh/Claude/turmite-lean …`, with `rev-parse --show-toplevel` checked in the same command
immediately before the `git add` and before the `git commit`; Python only as `python3 -I`; no command began with `cd` to
the scratchpad parent. **One deviation**: every Bash command began with `cd` to the repository or to the scratch
directory `…/scratchpad/curve_tracing` except the 13:39 command that wrote module 1, which began with `mkdir -p` of the
scratch subdirectory `…/scratchpad/curve_tracing/src` (an absolute path inside this agent's own scratch) and only then
changed into the scratch directory — against the rule that every command begins with `cd` and that no `mkdir` comes
first; it created only that subdirectory. No permission refusal occurred.

## A. Computable definitions

**The finite symbol-data interface** (`SymbolTable.lean`, item 1). `structure SymbolTable` has exactly the fields
`cover : List Cell` and `entry : {x : Cell // x ∈ cover} → Symbol` — the finite-indexed row form of the reviewed
`BlankReplayState`, the index type enumerated by the explicit list `cover.attach` (`tableRows_enumeration`).
`tableSymbols F x := if h : x ∈ F.cover then F.entry ⟨x, h⟩ else blank x`, membership decided by the reviewed structural
`blankReplayMemDec` (a local high-priority instance, as in every reviewed table lookup). The cover need only cover the
nonblank cells (`tableSymbols_mem_of_ne_blank`): it may list blank cells and need not be the exact support. The
operational inputs of the whole construction are the cover, the entries, one public `fuel : Nat` and, for the generic
tracer only, a base half-edge `e₀`; no return index, curve presentation, period, certificate, stored record, oracle or
proof is an input (printed signatures, §Verification). **The adapter** `tableOfSnapshot st := ⟨D, st.symbols⟩` reads the
snapshot's domain list and symbol rows only — never its time, head cell, heading, visited flags or crossing parities —
and `tableOfSnapshot_symbols` (by `rfl`) proves that it decodes to the reviewed `blankReplaySymbols st`.

**The tracer** (`TableTrace.lean`, item 2). `tableTile F x := Tile.ofRotor (oddColour x) (rotorOf (tableSymbols F x))`
is built from the decoded symbol and the public tile rule (`tableTile_eq`: it is `tiling (tableSymbols F) x`).
`tableTiles F := fun x => some (tableTile F x)` is a TOTAL table: the cover is not a confinement domain, a curve may
leave it, and outside it the decoded symbol is known to be blank (`tableSymbols_of_not_mem`), so its tile is known.
`tableTraceFrom F e₀ fuel e path := replayFrom (tableTiles F) e₀ fuel e path` is the reviewed table replay, unchanged;
`tableTrace F e₀ fuel := replay (tableTiles F) e₀ fuel`; the origin wrapper
`tableOriginTrace F fuel := tableTrace F axisEdge fuel`. No first-exit stopping rule is used. **Closure is directed**:
the reviewed `replayFrom` closes when `cross ⟨e.cell, t.mate e.side⟩ = e₀`, an equation of half-edges, so a later
passage through the cell of e₀ along its other arc is a different directed state and the trace continues
(`tableTraceFrom_cont` needs only Q e ≠ e₀). **Ordering convention**: `path` is NEWEST FIRST; `path.reverse` lists the
directed states Q⁰ e₀, Q¹ e₀, … in traversal order, each with the tile of its cell (`tableVisit`); the closing arrival
at e₀ is not recorded again; nothing is recorded at an exhausted state. The reviewed result type keeps its
missing-geometry branch, proved impossible for the total table.

**The readers and the lap** (`TableTraceCorrespondence.lean`, `TableLap.lean`, items 3–4). `tracePassCount r x` counts
the recorded states in cell x; `traceCells r` is `dedupCells` of the recorded cells; `traceCountOne r` filters them by
count one; `traceArcs r` maps `Visit.arc`. The lap: `tableLapCover F r := dedupCells (F.cover ++ traceCells r)` (an
explicit finite cover from the input cover and the traced cells), `tableLapTable F r` (that cover; entry
`tableSymbols F y.val + increment (tracePassCount r y.val)`), and the exchange decision
`tableExchanged F r x := decide (rotorOf (tableSymbols F x + increment (tracePassCount r x)) ≠ rotorOf (tableSymbols F x))`
— a decided equality of rotors from the known symbol and the computed count; `tableExchangedList` filters the traced
cells by it. `inductive TableLapOutcome` (`incomplete trace` | `complete trace next`); `tableLap F fuel` matches on
`(tableOriginTrace F fuel).outcome`: only the `.closed` arm forms the lap table, the other arms propagate the trace (the
`.missing` arm is unreachable, present because the reviewed outcome type has it).

**The pipeline** (`TablePipeline.lean`, item 5). `inductive TablePipelineOutcome` (`firstIncomplete` |
`secondIncomplete` | `complete`); `tablePipeline F fuel` runs the same origin tracer on the table actually produced by
`tableLap`. **Fuel convention**: the one public `fuel` is the budget of BOTH origin traces, verbatim; no budget is
derived from the first trace and no stage consumes a hidden budget.

**Statement-side definitions** (in theorem statements only; no operational definition reads them): `orbitSegment` (a
segment of a frozen orbit), `Lap.toCurvePeriod` (a lap as a period of the axis-edge orbit), `DescribesOrigin σ r` (the
ten-part description of Γ(σ) below; it mentions the classical `visitCount`), `PipelineEquiv` (equivalence of outcomes).

**Operational purity** (`operational_purity.txt`, probe of 13:54:32): no operational definition or data type depends on
`Classical.choice` or `Quot.sound`. Fifteen depend on no axioms — `SymbolTable` with `SymbolTable.mk`,
`tableOfSnapshot`, `tracePassCount`, `traceCells`, `traceCountOne`, `traceArcs`, `tableLapCover`, `TableLapOutcome` and
`TablePipelineOutcome` with their five constructors; twelve depend on `propext` only — `tableSymbols`, `tableTile`,
`tableTiles`, `tableVisit`, `tableTraceFrom`, `tableTrace`, `tableOriginTrace`, `tableLapTable`, `tableExchanged`,
`tableExchangedList`, `tableLap`, `tablePipeline` — the footprint of the reviewed `blank` and `blankReplaySymbols`,
entering through the numeral `0` of `blank` in the decoder. The reused `replayFrom`, `replay` and `stepTable` depend on
no axioms. Statement side: `orbitSegment`, `Lap.toCurvePeriod`, `PipelineEquiv` `[propext]`; `DescribesOrigin`
`[propext, Classical.choice, Quot.sound]`.

## B. Arbitrary finite-field correctness

For EVERY `SymbolTable F`, with σ := `tableSymbols F`. **The representation**: finite rotor support is proved, not
assumed — `tableSymbols_finiteRotorSupport` (the R-rotor cells lie on the cover, `tableSymbols_mem_of_rotor_right`, by
the reviewed `finitePorts_mono`), hence `tableSymbols_finiteOrigin` and `tableSymbols_componentFinite` (the reviewed
`finiteOrigin_of_finiteRotorSupport`, `component_finite_of_finiteRotorSupport`). **The tracer, any base**: the frozen
step `tableStep_eq_Q` and its iterates `tableStepIter_eq_power`; the case equations `tableTraceFrom_zero`,
`tableTraceFrom_closed` (Q e = e₀), `tableTraceFrom_cont` (Q e ≠ e₀); the missing branch impossible,
`tableTraceFrom_not_missing`, so `tableTraceFrom_outcome` (closed or exhausted); step provenance `tableTraceFrom_mem`
(the reviewed shape: n ≤ fuel) and the sharp `tableTraceFrom_mem_lt` (every new visit is `tableVisit F (Qⁿ e)` with n <
fuel); captured tiles `tableTrace_tile`; entry orientation `tableTraceFrom_entry`, `tableTrace_entry`,
`tableOriginTrace_entry`; fuel accounting `tableTraceFrom_length`, `tableTraceFrom_exhausted_spec`,
`tableTrace_exhausted_spec`; **exhaustion keeps the captured partial path**, exactly the first `fuel` directed states
(`tableTraceFrom_prefix`, `tableTrace_exhausted_eq`, `tableTrace_exhausted_path`); closure `tableTraceFrom_closed_spec`,
`tableTrace_closed_iff` (closed iff ∃ n, 0 < n ∧ n ≤ fuel ∧ Qⁿ e₀ = e₀), `tableTrace_period_of_closed` and
`tableTrace_closed_first_return` (the recorded length is the FIRST positive return: no smaller positive iterate returns
to e₀); for every `CurvePeriod` L of the frozen orbit (a proof object only) `tableTraceFrom_period`,
`tableTrace_closed_of_period`, `tableTrace_path_of_period` (a closed trace at any fuel is the first directed period),
`tableTrace_length_of_period`, `tableTrace_nodup_of_period` (no repeated directed state); stability under larger fuel
`tableTraceFrom_stable`, `tableTrace_stable`, `tableTrace_closed_fuel_eq`; extensionality in the decoded field
`tableTile_congr`, `tableTraceFrom_ext`, `tableTrace_ext`.

**A closed origin trace** r (hypothesis `(tableOriginTrace F fuel).outcome = .closed` only): the first directed period,
`tableOriginTrace_path` and `tableOriginTrace_length` for every `lap : Lap σ`; no repeated directed state,
`tableOriginTrace_nodup`; the recorded visits are exactly the entry half-edges of Γ(σ) with their frozen tiles,
`tableOriginTrace_mem`; **the entry/exit conversion**, `tableOriginTrace_halfEdge`: OnGamma σ q iff q is a recorded
state or its in-cell mate (`internal`) is — proved, not assumed; the captured arcs are the registered origin-curve arcs
`arcsOf (tiling σ) (OnGamma σ)`, `tableOriginTrace_arcs`; the pass count equals `visitCount σ` on EVERY cell,
`tableOriginTrace_passCount` — a cell may be passed twice (`tableOriginTrace_passCount_le_two` from the reviewed
`visitCount_le_two`, `tableOriginTrace_passCount_two_iff`) while directed states never repeat; the traced cells are the
cells of Γ(σ), `tableOriginTrace_cells`, `tableOriginTrace_gammaCell`; the count-one list is exactly the cells passed
once, `tableOriginTrace_countOne`, duplicate-free, `traceCountOne_nodup`. `DescribesOrigin σ r` packages all ten facts;
`tableOriginTrace_describes` proves it; the accessors `DescribesOrigin.closed` … `DescribesOrigin.cells` and
`describesOrigin_congr` use it.

**The lap**: `tableLapTable_symbols_apply` holds for ANY recorded result and EVERY cell;
`tableLapTable_symbols_of_not_mem` (blank outside both lists); **full-field equality** `tableLapTable_symbols`: after a
closed origin trace, `tableSymbols (tableLapTable F (tableOriginTrace F fuel)) = lapSymbols (tableSymbols F)` as an
equality of symbol fields, cells outside both lists included (`tableLapTable_symbols_eq` pointwise);
`tableLapTable_congr`. The exchange decisions agree with `Exchanged`: `tableExchanged_iff`, `tableExchanged_iff_counts`
(the reviewed rule `exchanged_iff` on the computed counts), `tableExchangedList_iff`, `tableExchangedList_nodup`.
**Incomplete-lap propagation**: `tableLap_eq_complete`, `tableLap_eq_incomplete`, `tableLap_complete_iff`,
`tableLap_eq_complete_iff`, `tableLap_incomplete_spec` (the exhausted trace, its terminal state `itinerary σ fuel`,
`fuel` visits, exactly the first `fuel` itinerary states), `tableLap_complete_spec`. This is the correctness of the
FROZEN-lap transformation σ ↦ `lapSymbols σ` on finite data; the result table has finite rotor support by
`tableSymbols_finiteRotorSupport`.

**The pipeline**: `tablePipeline_eq_firstIncomplete`, `tablePipeline_eq_of_lap`, `tablePipeline_eq_complete`,
`tablePipeline_eq_secondIncomplete`, `tablePipeline_complete_iff` (complete iff both origin traces close),
`tablePipeline_complete_components`; **on completion** `tablePipeline_complete_spec`:
`DescribesOrigin (tableSymbols F) r₁`, `tableSymbols F₁ = lapSymbols (tableSymbols F)` and
`DescribesOrigin (lapSymbols (tableSymbols F)) r₂` — the two paths, counts and count-one lists describe Γ(σ) and
Γ(lapSymbols σ); the incomplete outcomes retain their partial evidence and use nothing of an incomplete stage as a lap
(`tablePipeline_firstIncomplete_spec`, `tablePipeline_secondIncomplete_spec`); stability `tablePipeline_stable`;
**extensionality** `PipelineEquiv` (same constructor, equal recorded results, equal DECODED next tables) with
`tablePipeline_ext` and `tablePipeline_ext_complete` (a decode-equal table completes with the same two traces, hence the
same paths, counts, lists and arcs, and a next table with the same decoded field); differently indexed tables are never
compared.

## C. Termination

The minimal positive periods are derived INSIDE the proofs, never consumed by a tracer. Generic base:
`tableTrace_exists_fuel` — the component of e₀ is finite by `tableSymbols_componentFinite`, the reviewed
`exists_curvePeriod` gives the minimal period (through `exists_least_nat`), and every fuel beyond it closes;
`tableTrace_eventually_stable` adds constancy. Origin: `tableOriginTrace_exists_fuel` (the reviewed `exists_lap` at
`tableSymbols_finiteOrigin`), `tableOriginTrace_eventually_stable`, `tableOriginTrace_closed_of_lap`. Pipeline:
`tablePipeline_exists_fuel` — N is the larger of the two lap lengths, the second lap from the reviewed
`finiteRotorSupport_lap` (finite rotor support survives the lap) transported through `tableLapTable_symbols`; it does
not depend on the fuel — and `tablePipeline_eventually_stable`. Each prints `∃ N, ∀ (fuel : Nat), N ≤ fuel → …`. The
signatures of `tableTrace`, `tableOriginTrace`, `tableLap` and `tablePipeline` take one `Nat`, the public fuel, and no
`Lap`, `CurvePeriod` or other budget.

## D. Generated-candidate correctness

`candidate_curves (D₀ c hc fuel r₁ F₁ r₂ hp)`, with `hc : c ∈ (blankReplay D₀).candidates` and
`hp : tablePipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂` as the ONLY hypotheses: ∃ j, j % 2 = 1 ∧ c.1 = T_j
∧ `DescribesOrigin (lapIter j blank) r₁` ∧ `tableSymbols F₁ = lapIter (j + 1) blank` ∧
`DescribesOrigin (lapIter (j + 1) blank) r₂` ∧ the two count-one presentations
`∀ x, visitCount (lapIter j blank) x = 1 ↔ x ∈ traceCountOne r₁` and its j + 1 form. The index is derived inside the
proof by the reviewed `blankReplay_candidate_sound_general` (its symbols conjunct only); the timestamp j by the reviewed
actual-history bridge `W_returnTime_symbols` with `tableOfSnapshot_symbols`, the timestamp j + 1 by `lapIter_succ'`.
`candidate_curves_walker` restates the three against the actual walker states `(W blank (returnTime … j)).symbols` and
`(W blank (returnTime … (j + 1))).symbols`; `candidate_curves_exists_fuel` gives sufficient public fuel with the same
conclusion; `candidate_curves_observation` instantiates D₀ with `(exploration R ov fuel₀).positives` (R, ov, fuel₀ only
name the list). **The C2 plug** `candidate_curves_criterion`: for the derived j, for all i, R, o with
`RealisesArcs R blank i`, `RotorOracleCorrect blank blank_blockAligned i R o` and the common visited set as HYPOTHESES,
and exact presentations L of the visited set and LPi of the Π-domain, candidate realisation with oracle correctness at j
is `CriterionLists R o j L (traceCountOne r₁) (traceCountOne r₂) LPi` — the reviewed `candidateCriterion_lists` with L1
:= `traceCountOne r₁` and L2 := `traceCountOne r₂`, the two origin-curve domains C2 needs (the hypotheses `hL1`, `hL2`
of `criterionLists_iff`), now EFFECTIVE (CriterionFinite gave them classically). L and LPi remain assumed presentations.
No external question is asked, no stored-record field is read, and no query type or record is introduced. Physical
realisation is not inferred for arbitrary finite tables; for these blank returns it is the reviewed bridge.

## E. The remaining gaps

Not done (named by the commission and stopped before): companion and fossil enumeration; Π-domain generation;
operational C2 filtering (the rotor, F0, F1 and π comparisons still read R classically); the complete procedure P;
achievement (c); any claim about Λ's cardinality; U1 (an executable presented-record representation); the companion part
of U2; the spatial carrier L4/L5/L7; empirical execution (no Golly run, extraction or validation rerun); residual
elimination; Addendum 4.

**Scope.** M2 was continued within its recorded scope: the blank start and the public step rule remain constants of the
reviewed blank replay that generates the candidates; this milestone adds no input to it, does not change the frozen M6
interface and asserts no class-independent recovery rule. No trajectory or concrete candidate was evaluated: no `#eval`,
no example, and no table, list or snapshot was built or traced; there is no synthetic witness, no Golly run, no
extraction and no validation rerun. C2 has not been operationally applied: no candidate is compared with any record. No
companion or fossil was enumerated and Π was not constructed. No physical one-lap realisation is claimed for arbitrary
tables: the reviewed `one_lap_realisation` needs `FiniteOrigin σ` (proved here for every table) and `H1 σ` (not
available for an arbitrary table). U1 remains open; the origin-curve part of U2 is now effective for finite symbol
tables; its companion part remains open.

## Verification

* **Compile rounds** (scratch `rounds.txt`): probe 0 (13:37:44, `#check` of the core and reviewed names); round 1
  (13:39:46, module 1 with the deliberate `¬ (0 : Nat) = 0` example) reported exactly that error; rounds 2–6
  (13:47:32–13:52:01, one module added each) were silent at the first attempt; tail probes of rounds 3 and 6 each
  reported one error at the inserted line. Placed: `lake build TurmiteLean.Parity.All` (189 jobs, 13:53:40–13:53:44),
  `lake env lean` of each module silent, six tail probes one error each (13:53:54–13:54:00). No `simp`, `unfold`,
  `#eval` or `example`; matches are reduced by `delta` of the new definitions, `rw` and `dsimp only`.
* **Pre-checks** (13:55:06–13:55:53): the generator rule finds 157 names (per module 14 / 53 / 44 / 24 / 17 / 5), no
  docstring line read as a declaration, `#check @` of all 157 silent; no clash with the 5,276 printed signatures or the
  9,311 records of `docs/m6_blank_replay_evidence`; the forbidden-word grep empty; the operational blocks free of the
  forbidden names; no module imports `TurmiteLean.Parity.All`; transitive closures 46 / 57 / 58 / 59 / 60 / 163
  repository modules (24 / 35 / 36 / 37 / 38 / 141 Parity), the last through `BlankReplayObservation` and
  `CriterionFinite`, with 16 adapter- or tracer-like Parity modules, none of whose definitions the six modules use.
* **Dry audit** (13:57:36–13:59:15; nothing written to the repository): generator 5,433 = 5,276 + 157 (insertions only);
  9,558 records = 9,311 + 247 (157 declarations, 90 auxiliaries); no equation, unfolding or simp record; no record of an
  existing name.
* **The verifier, its only run** (`EVIDENCE=docs/m6_curve_tracing_evidence sh scripts/verify_parity.sh`,
  14:06:06–14:07:47): exit 0; last line `verify_parity: PASS`; 0 lines containing warning or error; 166 `Compiled` lines
  (160 + 6); `Proof-source scan passed for 168 Lean files`; `Prepared signatures for 5433`;
  `Kernel dependency audit passed for 9558`;
  `Preserved all 548 baseline named signatures and 1198 kernel dependency records.` Statements, audit and
  `TheoremStatements.lean` byte-identical to the dry run. No failed run, no rerun.
* **Inclusion** (`inclusion_check.py`, exit 0, 14:09:05): the 5,276 prior signatures and 9,311 prior records identical;
  added exactly the 157 (per module as above); 247 new records = the 157 and 90 auxiliaries (14 structure-command
  records and 2 fields of `SymbolTable`, 50 inductive-command records, 7 matcher and sparse case-analysis records, 17
  abstracted proofs of theorems); no equation/simp record; axiom sets 73 none, 53 `[propext]`, 58
  `[propext, Quot.sound]`, 63 `[propext, Classical.choice, Quot.sound]`; every operational definition has exactly its
  expected line (15 none, 12 `[propext]`); its propext-carrying auxiliaries are exactly the generated `.injEq` theorems;
  no abstracted proof belongs to an operational definition. A failure test on a scratch copy (one existing record line
  altered) exited 1.
* **Statement correspondence** (`statement_correspondence_check.py`, ends `sys.exit(0 if ok else 1)`):
  `145 PASS, 0 FAIL`, `exit: 0` (14:13:59) — (a)–(l): operational purity (blocks, signatures, exact audit lines),
  directed closure, paths leaving the cover, duplicate cells versus directed states, incomplete-lap propagation,
  full-field equality after the lap, no chosen period or budget, the adapter, the j/j+1 timestamps and the C2 plug, 55
  reviewed blocks byte-identical (statement and audit line), scope sentences (module headers, this report), no
  evaluation or placeholder. It supplements, and does not replace, the reading above. **Negative controls** (fresh
  scratch roots, the unchanged checker; `statement_correspondence_negative_control.py`): (1) the audit line of
  `tablePipeline` set to `depends on axioms: [propext, Classical.choice, Quot.sound]`: checker exit 1, 1 FAIL; (2) the
  conclusion of `tableLapTable_symbols` replaced by the cover-restricted form
  `∀ x ∈ tableLapCover F (tableOriginTrace F fuel), tableSymbols (tableLapTable F (tableOriginTrace F fuel)) x = lapSymbols (tableSymbols F) x`:
  exit 1, 1 FAIL; (3, optional) `(lap : Lap (tableSymbols F))` added to the signature of `tablePipeline`: exit 1, 2
  FAIL. The repository files' sha256 were unchanged in all three.
* **Refusal rehearsal** (scratch replica, `lake`/`lean` shimmed, 13:57:16–13:57:21): `total: 64 ok, 0 failed` — 63
  refusals, each exit 2, "Nothing was built or written", no build attempt (EVIDENCE unset;
  `docs/m6_blank_replay_evidence` in seven spellings; the 50 earlier archives; an existing directory, file and
  `existing symlink docs/existing_symlink (dangling)`; outside docs; docs itself) and the control (exit 1 at the shim);
  docs-tree snapshot `a0fa0794d355a69d83426745c14d30422098e06a08eb65fd8f260589cca7b650` unchanged.
* **Archives**: the 51 archives' 373 files hashed at 13:56:42 (equal to the orchestrator's list; `shasum -a 256 -c` 373
  OK); after the run (14:08:22) 373 OK, porcelain and `git diff --stat HEAD` over them empty; after the evidence writes
  (14:17:01) again 373 OK. Whole-tree baseline (4,540 files, 14:17:01): 4,537 OK, exactly three differ —
  `TurmiteLean/Parity/All.lean`, `scripts/verify_parity.sh`, `scripts/parity/TheoremStatements.lean`. **Root verifier**
  on a fresh scratch replica (14:14:32–14:16:33): exit 0; 738 declarations; 36 files; 1552 audited; 548 / 1198
  preserved; its three regenerated files byte-identical to the tracked copies (`cmp`).
* **Evidence**: `docs/m6_curve_tracing_evidence/`, 15 files: the verifier's three and its output, the rehearsal log, the
  purity probe, the root-verifier output, both checkers with outputs, the control driver, three control logs.

## Edits to existing files

* `scripts/verify_parity.sh`, exactly four edits before any verification write (13:56:09): the header milestone line now
  ends `m6-c2-criterion, m6-blank-replay and` / `# m6-curve-tracing milestones).`; the header archive list ends
  `docs/m6_c2_criterion_evidence, docs/m6_blank_replay_evidence) or a path`; the 51st `historical` entry
  `'docs/m6_blank_replay_evidence'`; the six modules inserted before `All` in the compile loop. `sh -n` passes; 6
  insertions, 5 deletions; the 51 entries equal the header list in order and the orchestrator's 51 names as a set (the
  orchestrator's list is sorted).
* `TurmiteLean/Parity/All.lean`: six imports appended after `TurmiteLean.Parity.BlankReplayObservation`.
  `scripts/parity/TheoremStatements.lean`: regenerated by the verifier, +157 lines, 0 deletions. No other existing file
  and no existing document was edited.
* **Deviations from the brief**: (1) stronger statements than proposed: `tableLap_incomplete_spec` and both incomplete
  pipeline specs also give the exact retained partial path, `DescribesOrigin` has ten conjuncts (the brief's six plus
  the first-period path for every lap, the half-edge conversion, the duplicate-free count-one list and the cell list),
  `candidate_curves_exists_fuel` also states the conclusion of `candidate_curves` for every sufficient fuel; (2) extra
  declarations (`tableTraceFrom_mem_lt`, `tableTrace_closed_first_return`, `tableTraceFrom_prefix`,
  `tableTrace_exhausted_eq`, `tableOriginTrace_passCount_le_two`, `tablePipeline_eq_of_lap`,
  `tablePipeline_ext_complete`, accessors and others); (3) the terminal state of an exhausted origin trace is stated as
  `itinerary σ fuel` (definitionally Q^fuel of the axis edge, the brief's form); (4) the checker matches the semantic
  predicate `Exchanged` as a whole word (a word boundary on both sides, where the brief's pattern `Exchanged\b` has one
  only), so that the operational `tableExchanged` is not mistaken for it; (5) the optional third control was run; (6)
  the checker reads this report's scope sentences, so the report was placed as a draft before its run and a second time
  in its final form (two placements); between them only the later results, the anchoring paragraph, the last clock rows
  and the citation paragraph were filled in (no scope sentence changed), and the commit was made only after a
  confirmation run of the checker on the final text reproduced the first run's output byte for byte; (7) the one command
  that began with mkdir rather than cd (Provenance).

## Clock

GMT, 2026-11-08, from `date -u` (scratch `clock.txt`).

| event | time |
|---|---|
| commission received (orchestrator); branch created (orchestrator) | ≈ 12:55; 13:06:56 |
| preflight; record written; placed | 13:22:36; 13:23:27; 13:23:32 |
| reading; probe 0; rounds 1–6; placement, build, tail probes; purity probe | 13:23:48–13:37:44; 13:37:44; 13:39:46–13:52:01; 13:53:31–13:54:00; 13:54:32 |
| pre-checks; verifier edits; archive baseline; rehearsal; dry audit and dry runs | 13:55:06–13:55:53; 13:56:09; 13:56:42; 13:57:16–13:57:21; 13:57:36–14:05:26 |
| verifier run (only run) | 14:06:06–14:07:47 |
| archives re-checked; evidence copies; inclusion | 14:08:22; 14:08:52; 14:09:05 |
| report drafted and placed as a draft; correspondence; controls; root `scripts/verify.sh` replica | 14:10–14:13:59; 14:13:59; 14:14:11–14:14:13; 14:14:32–14:16:33 |
| evidence copies, archives, whole tree; final anchoring count (117 Bash commands: 82 beginning with cd to the repository, 34 to the scratch directory, 1 with `mkdir -p` of a scratch subdirectory first, 0 to the scratchpad parent; 117 messages, none with two calls; 18 python3, all -I; 6 git, all git -C; 2 name a protected path as text only) | 14:17:01; 14:17:14 |
| citation check; final report placed; confirmation run; commit (these follow the count) | in the hand-back |

## Attribution and citation check

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable
5.1 session; the commit carries both `Co-Authored-By` trailers (Opus 5.5, then Fable 5.1).

**Citation check** (the scratch citation_check.py, reading this report, the new evidence's printed statements and
outputs, the six modules and the tracked file list): run 2 (14:18:49 GMT), on the text before this paragraph (which
itself contains no backticked span), classified all 388 backticked spans outside fenced code (329 distinct) — 323
identifiers or expressions of the printed statements and sources, 14 repository paths or evidence files, 10 quoted
fragments of the edited verifier, 8 commands, 7 quoted evidence outputs, 7 scratch files, 5 hashes, 4 spans resolved by
#check (SymbolTable.mk, propext), 3 record suffixes, 2 branches, 2 scratch paths, 2 symbolic spans and 1 evidence-script
fragment — 0 unresolved; 1 relative link, resolving. Run 1 (14:18:35) left one span unresolved, the regular-expression
spelling of the whole-word match in deviation (4), rephrased since. The same check is re-run on the final text before
the commit; that run is reported in the hand-back.
