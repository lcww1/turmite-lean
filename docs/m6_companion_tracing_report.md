# Effective companion tracing and fossil Π-domain generation from finite symbol data (correspondence report)

Status: **COMPLETE within its bounded scope** (written 2026-11-08 from about 18:35 GMT). Six new modules, **132 named
declarations (117 theorems, 12 definitions, 1 structure, 2 inductive types)**, kernel-checked by the verifier's only run
(`verify_parity: PASS`). **Every commissioned target closed as stated or in a stronger form**; nothing was weakened (two
statements are more general than the brief's, §Edits). Four operational definitions depend on `propext` only — the ones
that read the decoder through a reviewed reader (`tableExchanged`, `tableTrace`, `tableOriginTrace`, `tablePipeline`) —
and none on `Classical.choice` or `Quot.sound` (§A).

Provenance. Preflight 2026-11-08 17:39:35 GMT: toplevel `/Users/liamwelsh/Claude/turmite-lean`, HEAD
`ccdcb7c1d1877b5bf2386b1180d75a5742c629f7` on `lean/m6-companion-tracing-2026-11-08`, the unfiltered porcelain exactly
17 lines, all `??` (`backups/` and sixteen `docs/postrelease_*`; 1,514 with `--untracked-files=all`; 4,563 tracked
files); the three destinations absent (17:39:43). The brief (312 lines, sha256
`da9a2bc3a32ea180bf8644571e0141167c7bb37fe5f8a6afcd6d2e26e94d54cb`) and the commission (79 lines, sha256
`ee621130e064fc0fa6b6ce607d8c26f1965fada406f1e79040c4211a4f96bf35`) were confirmed by this agent's first commands.
**Branch**: created by the orchestrating session at 17:07:28 GMT from `ccdcb7c1…` (the HEAD of
`lean/m6-curve-tracing-2026-11-08`) with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c …`, after checking
`rev-parse --show-toplevel`, HEAD and the absence of modified tracked files in the same command, because the permission
classifier refuses agents' branch commands; this agent ran no branch command. Verbatim record:
[m6_companion_tracing_instruction_verbatim.md](m6_companion_tracing_instruction_verbatim.md), written in scratch and
placed with one `cp` at 17:41:05, before any other work (`tail -n 79 … | cmp -` empty; the tail's sha256 is the
commission's). **Protected trees**: no command of this agent read, listed or wrote anything in
`/Users/liamwelsh/Claude/vant-hunts` or `/Users/liamwelsh/Claude/Turmites`, entered them or ran anything there; no
manuscript was opened. **Anchoring, on the submitted text** (this run's own transcript, read-only, by the scratch
`wire_count.py`, 18:38:52): 167 Bash commands to 18:38:52 (the count included), exactly one per assistant message; 106 began
with `cd` to the repository and 61 to the scratch directory `…/scratchpad/companion_tracing` (or a replica below
it), none without a leading `cd`, none to the scratchpad parent; 11 git commands, every invocation
`git -C /Users/liamwelsh/Claude/turmite-lean …` (`rev-parse --show-toplevel` checked in the same command immediately
before the `git add` and before the `git commit`, both after the count); 24 commands invoked `python3`, every
invocation `python3 -I` except the fallback text of §Edits (7), which never executed (the counter also flags a
clock note quoting that text); 2 commands name a protected path, as text only (the heredocs of the record and of
this report). No permission refusal occurred.

## A. Computation

**Sites** (`TableSites.lean`, item 1). `traceStates r := r.path.map Visit.state` (the recorded directed states, newest
first) and
`tableSites F r := ((traceStates r).filter (fun s => decide (tracePassCount r s.cell = 1) && tableExchanged F r s.cell)).map (fun s => (s.cell, otherEntry s.cell s.side))`.
Only the computed pass count, the computed exchange decision (the reviewed `tableExchanged`, a decided equality of
rotors from the decoded symbol and the count), and the side of a CAPTURED visit enter; the representative is the
reviewed `otherEntry` of the recorded origin-curve entry — the other member of the entry pair, the entry side of the
cell's OTHER arc. Nothing decides incidence or connectivity.

**The generic entry-based trace** (`TableComponentTrace.lean`, item 2). No new tracer: a representative is traced by
the reviewed `tableTrace F e₀ fuel` over the TOTAL blank-default decoder `tableTiles` (neither the support cover nor any
visited set confines a companion curve; outside the cover the decoded symbol is blank and its tile known).
`DescribesComponent σ e₀ r` is statement-side (a seven-part classical proposition; no operational definition reads it).

**Receipts and collections** (`TableCompanionCollection.lean`, item 2). `structure TableSiteReceipt` (fields
`site : Cell × Side`, `result : ReplayResult`); `tableSiteReceipts F sites fuel := sites.map (fun s => ⟨s, tableTrace F ⟨s.1, s.2⟩ fuel⟩)`
— one receipt per site, in order, with the ONE public fuel; `tableOutcomeClosed` (`true` exactly on `.closed`) and
`tableReceiptsClosed rs := rs.all (fun rc => tableOutcomeClosed rc.result.outcome)`, a Boolean test on recorded
outcomes; `tableCompanionArcs rs := rs.flatMap (fun rc => traceArcs rc.result)` — repetitions KEPT, no arc
deduplicated; `tableCompanionCells rs := dedupCells (rs.flatMap (fun rc => traceCells rc.result))` — cells only.

**The construction** (`TableCompanions.lean`, items 3–4). `inductive TableCompanionOutcome` with the constructors
`originIncomplete trace`, `incomplete trace sites receipts` and `complete trace sites receipts`. `tableCompanions F fuel` matches on
`(tableOriginTrace F fuel).outcome`; only `.closed` generates `tableSites F (tableOriginTrace F fuel)`; then
`match tableReceiptsClosed (tableSiteReceipts …) with | true => .complete … | false => .incomplete …`; the `.exhausted`
and (unreachable) `.missing` arms give `.originIncomplete`. **Fuel convention**: the ONE public `fuel` is the budget of
the origin trace AND of every companion trace, verbatim, as in the reviewed `tablePipeline`; no budget is derived and no
stage consumes a hidden one. **Executed traces**: `originIncomplete` — the origin trace only; `incomplete` and
`complete` — the origin trace and one trace per site. The empty site list completes (`tableReceiptsClosed [] = true`).

**The fossil pipeline** (`TableFossils.lean`, item 5). `inductive TableFossilOutcome` with the constructors
`firstIncomplete`, `secondIncomplete`, `fossilsIncomplete trace₁ next trace₂ sites receipts` and `complete … sites receipts pi`.
`tableFossilPipeline F fuel` runs the reviewed `tablePipeline F fuel` and, on `.complete r₁ F₁ r₂`, generates
`tableSites F₁ r₂` from the CAPTURED second origin trace with the COMPUTED lap table and traces it over F₁ with the same
fuel; the complete arm is guarded by `tableReceiptsClosed`. **Timestamps**: r₁ belongs to σ = `tableSymbols F`; F₁, r₂,
the sites, receipts and fossils to `lapSymbols σ` (the fossils are `OnCompanion (lapSymbols σ)`, traced in that field
before its next lap; no lap of F₁ is computed); the stored parity of the Π domain is σ's (`stageRecord`'s π field).
**The Π list** `tablePiList r₁ r₂ rs := (tableCompanionCells rs).filter (fun x => decide (tracePassCount r₁ x = 0) && decide (tracePassCount r₂ x = 0))`
— two exclusions by the computed pass counts; no cover, visited set or membership decision is read. Executed traces:
`firstIncomplete` the first origin trace; `secondIncomplete` both origin traces; `fossilsIncomplete` and `complete`
both origin traces and one trace per site.

**Operational purity** (`operational_purity.txt`, 18:16:04, final sources): nothing operational depends on
`Classical.choice` or `Quot.sound`. No axioms: `traceStates`, `TableSiteReceipt` (+ `mk`), `tableOutcomeClosed`,
`tableReceiptsClosed`, `tableCompanionArcs`, `tableCompanionCells`, `tablePiList`, the two outcome types with their seven
constructors, and the reused `otherEntry` (its reviewed line). `[propext]` only: `tableSites`, `tableSiteReceipts`,
`tableCompanions`, `tableFossilPipeline` — the reviewed decoder's footprint (the numeral of `blank`), through
`tableExchanged`, `tableTrace` or `tablePipeline`. Statement side: `DescribesComponent`, `FossilEquiv` `[propext]`. The
signatures take only a `SymbolTable`, a `Nat` fuel, a `ReplayResult`, site and receipt lists, a `Cell`, a `Side` or a
`ReplayOutcome`: no record, oracle, index, period, budget vector, history or correctness proof.

## B. Arbitrary finite-field correctness

For EVERY `SymbolTable F`, with σ := `tableSymbols F` (statements as printed in `theorem_statements.txt`).

**Sites, for any recorded result r**: `mem_tableSites` (exact membership and provenance: a recorded state in x, count
1, positive decision, u = `otherEntry x s.side`); `tableSites_entry` (`isEntry ⟨x, u⟩ = true`); `tableSites_count_one`,
`tableSites_exchanged`, `tableSites_covers`; **one representative per attachment CELL** — `tableSites_cells_nodup`
(`(List.map Prod.fst (tableSites F r)).Nodup`), `tableSites_unique_cell`, `tableSites_nodup`; `tableSites_ext`. **For a
closed origin trace** (`hc : (tableOriginTrace F fuel).outcome = .closed`, the only hypothesis): `tableSites_sound`
(`AttachedAt σ x u`) and `tableSites_sound_entry` (an entry half-edge satisfying `AttachedAt σ`, the commission's first
bullet); `tableSites_complete` (every `AttachedAt σ x u'` has a listed (x, u) with `u' = u ∨ u' = (tiling σ x).mate u` — the representative is chosen from the recorded entry, the semantic
attachment may name either half-edge of the other arc); `tableSites_component` and
`tableSites_component_independent` (for a listed (x, u) and any attachment u' at x,
`CurveConnected ⟨x, u⟩ p ↔ CurveConnected ⟨x, u'⟩ p`); `tableSites_onCompanion_iff`
(`OnCompanion σ p ↔ ∃ xu ∈ tableSites F (tableOriginTrace F fuel), CurveConnected ⟨xu.1, xu.2⟩ p`);
`tableSites_nil_iff`. Uniqueness is by cell only: one companion may carry several sites, and nothing identifies them.

**The entry-based closed trace** (`he : isEntry e₀ = true`, `hc : (tableTrace F e₀ fuel).outcome = .closed`; the period
is derived inside each proof by the reviewed `tableTrace_period_of_closed`): exact directed period (the reviewed
`tableTrace_closed_first_return`, `tableTrace_path_of_period`); `tableTrace_closed_nodup`; captured tiles and entry
coverage `tableTrace_closed_mem` (visits = the entry half-edges of the component with their frozen tiles); the
conversion `tableTrace_closed_halfEdge` (`CurveConnected e₀ q ↔ ∃ v ∈ path, v.state = q ∨ v.state = (tiling σ).internal q`);
exact arcs `tableTrace_closed_arcs` (`↔ arcsOf (tiling σ) ((tiling σ).CurveConnected e₀) a`) and cells
`tableTrace_closed_cells`; packaged as `tableTrace_describesComponent`. Without closure (no hypothesis but membership):
`tableTrace_mem_connected`, `tableTrace_arcs_sound`, `tableTrace_cells_sound`.

**Collections** (sites of a closed origin trace at fuel₀, receipts at an independent fuel): **soundness without
closure** — `tableSiteReceipts_sound` (every recorded visit of every receipt is `OnCompanion σ` with its frozen tile),
`tableCompanionArcs_sound`, `tableCompanionCells_sound`: partial unions are sound. **Both directions under closure of
every receipt** (`hall : tableReceiptsClosed … = true`): `tableCompanionArcs_iff`
(`a ∈ tableCompanionArcs rs ↔ arcsOf (tiling σ) (OnCompanion σ) a`), `tableCompanionCells_iff`
(`↔ CompanionCell σ x`), `tableCompanionHalfEdge_iff` (with the entry/exit conversion). **Repetition versus missing
coverage**: `tableSiteReceipts_describes`, `tableSiteReceipts_same_component` (two closed receipts on one component
record the same arcs — a repetition); an unclosed receipt is detected (`tableReceiptsClosed_exists_open`) and is an
explicit exhaustion with exactly `fuel` visits, the first `fuel` states of its orbit (`tableSiteReceipts_open`,
`tableSiteReceipts_exhausted_spec`). Provenance: `tableSiteReceipts_sites` (`= sites`), `tableSiteReceipts_mem_spec`;
the cell deduplication discards no arc: `tableCompanionArcs_cell_mem`, `tableCompanionCells_arc_mem`.

**The construction**: `tableCompanions_complete_spec` (h : `= .complete r sites rs`): `DescribesOrigin σ r`,
`sites = tableSites F r`, `rs = tableSiteReceipts F sites fuel`, the sites sound, complete up to the tile mate and one per
cell, every receipt closed and describing its site's component, and the two collections exactly the companion arcs and
cells. `tableCompanions_incomplete_spec`: `DescribesOrigin σ r`, the same sites and receipts, the sites sound, some receipt
`.exhausted e` with `path.length = fuel`, every recorded visit `OnCompanion σ`, every collected arc a companion arc —
sound, retained, uncertified. `tableCompanions_originIncomplete_spec`: the exhausted origin trace with its terminal state
`itinerary σ fuel` and its first `fuel` itinerary states. `tableCompanions_of_sites_nil`: an empty site list completes
as `.complete (tableOriginTrace F fuel) [] []`, and then no half-edge is `OnCompanion σ`. Equations: `tableCompanions_eq_complete`,
`tableCompanions_eq_incomplete`, `tableCompanions_eq_originIncomplete`; `tableCompanions_complete_iff`, `tableCompanions_complete_components`.

**The fossils** (σ₁ := `lapSymbols σ`): `tableFossilPipeline_complete_spec` (h : `= .complete r₁ F₁ r₂ sites rs pi`):
`DescribesOrigin σ r₁`, `tableSymbols F₁ = lapSymbols σ`, `DescribesOrigin σ₁ r₂`, `sites = tableSites F₁ r₂`,
`rs = tableSiteReceipts F₁ sites fuel`, every site `AttachedAt σ₁`, every receipt closed and describing its component in
`tiling σ₁`, the arcs exactly `arcsOf (tiling σ₁) (OnCompanion σ₁)`, the cells exactly `CompanionCell σ₁`,
`pi = tablePiList r₁ r₂ rs`, `pi.Nodup`, and **`∀ V x, x ∈ pi ↔ (stageRecord σ V).erase.PiDom x`** — both directions,
V arbitrary; separately `tableFossilPipeline_fossilArcs`, `tableFossilPipeline_fossilCells`, `tableFossilPipeline_piDom`, `tableFossilPipeline_pi_nodup`,
`tableFossilPipeline_record_arcs` (the record's arcs0, arcs1, arcsFos are the arcs of r₁, of r₂ and the fossil collection) and
`tableFossilPipeline_pi_parity` (the stored π at a listed cell is `parity (tableSymbols F x)`, σ's, by the field's definition). The Π proof
(`tablePiList_piDom`) unfolds `PiDom` by `show` and identifies each `ArcCells` through `arcCells_arcsOf` (the reviewed
`arcHalfEdges_arcsOf` with `onCompanion_mateClosed` / `onGamma_mateClosed`) and the two exclusions through
`originCell_iff` and `DescribesOrigin.passCount` of r₁ and r₂. Failure branches with their evidence:
`tableFossilPipeline_firstIncomplete_spec`, `tableFossilPipeline_secondIncomplete_spec` (the reviewed pipeline's, with the pipeline
equation), and the new **`tableFossilPipeline_fossilsIncomplete_spec`** (both origin traces described, the lap table
decoding to σ₁, the sites sound, some receipt exhausted with `fuel` visits, every recorded visit `OnCompanion σ₁` with
its tile; no Π list). Agreement with item 3: `tableFossilPipeline_companions`.

**Extensionality on decoded fields** (h : `∀ x, tableSymbols F x = tableSymbols G x`): `tableSites_ext`,
`tableSiteReceipts_ext`, **`tableCompanions_ext`** (outright equality of outcomes: no table occurs in them) and
`tableCompanions_ext_complete` (the same collections, exactly the companion arcs and cells of G);
**`tableFossilPipeline_ext`** (`FossilEquiv`: same constructor, equal results, equal DECODED next tables, equal sites,
receipts and Π lists) and `tableFossilPipeline_ext_complete`. Differently indexed tables are never required equal.

## C. Termination

Periods are derived INSIDE the proofs, never consumed. `tableSitePeriods_bound`: for a FIXED site list, a common bound
M on minimal periods (each component finite by `tableSymbols_componentFinite`, a period by the reviewed
`exists_curvePeriod`, induction on the list); `tableSiteReceipts_closed_of_bound`; `tableSiteReceipts_stable`.
**`tableCompanions_exists_fuel`** (`∃ N, ∀ (fuel : Nat), N ≤ fuel → ∃ r sites rs, tableCompanions F fuel = .complete r sites rs`):
the reviewed `exists_lap` gives a lap; beyond its length the origin trace is STABLE (`tableOriginTrace_stable`), so the site list is
the fixed `tableSites F (tableOriginTrace F lap.length)`; its bound M; N := the larger of that length and M. **`tableFossilPipeline_exists_fuel`**: the
reviewed `tablePipeline_exists_fuel` gives N₁ and a complete run (r₁, F₁, r₂), reproduced at every larger fuel
(`tablePipeline_stable`), which fixes `tableSites F₁ r₂`; its bound M in `tiling (tableSymbols F₁)`; N := max N₁ M. No
bound is taken over a fuel-dependent incomplete list. Stability: `tableCompanions_stable`, `tableCompanions_eventually_stable`,
`tableFossilPipeline_stable`, `tableFossilPipeline_eventually_stable`; for candidates `candidate_fossils_exists_fuel`. The signatures of
`tableSites` (no `Nat`), `tableSiteReceipts`, `tableCompanions` and `tableFossilPipeline` (one `Nat`, the public fuel)
take no `Lap`, `CurvePeriod`, `Fin … → Nat` or index.

## D. Candidate correctness

`candidate_fossils (D₀ c hc fuel r₁ F₁ r₂ sites rs pi hp)` — the ONLY hypotheses `hc : c ∈ (blankReplay D₀).candidates`
and `hp : tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi` — gives ∃ j, j % 2 = 1 ∧
c.1 = T_j ∧ `DescribesOrigin (lapIter j blank) r₁` ∧ `tableSymbols F₁ = lapIter (j + 1) blank` ∧
`DescribesOrigin (lapIter (j + 1) blank) r₂` ∧ the count-one domains at j and j + 1 (`traceCountOne r₁`,
`traceCountOne r₂`) ∧ the fossil arcs at j + 1 (`arcsOf (tiling (lapIter (j + 1) blank)) (OnCompanion (lapIter (j + 1) blank))`)
∧ the same as `(observeArcs blank j).arcsFos` ∧ the fossil cells `CompanionCell (lapIter (j + 1) blank)` ∧
`∀ x, (observeArcs blank j).erase.PiDom x ↔ x ∈ pi` ∧ `pi.Nodup` ∧
`∀ x, visitedIter j blank emptyVisited x = true ↔ x ∈ D₀`. j is derived by the reviewed
`blankReplay_candidate_sound_general`; its symbols conjunct with `tableOfSnapshot_symbols` and `W_returnTime_symbols`
identifies the decoded table with `lapIter j blank`; `lapIter_succ'` gives every j + 1 timestamp; the Π conjunct is
`observeArcs_eq_stageRecord blank j` followed by `tableFossilPipeline_piDom` at V := `visitedIter j blank emptyVisited`;
the visited presentation is the soundness theorem's VISITED conjunct with `W_returnTime_visited` — derived from replay
soundness, not from the geometry generator. `candidate_fossils_walker` restates them against the actual walker states at T_j
and T_{j+1}; `candidate_fossils_observation` takes D₀ := `(exploration R ov fuel₀).positives` (naming the list only). **The C2 plug**
`candidate_fossils_criterion`: for the derived j and all i, R, o with `RealisesArcs R blank i`,
`RotorOracleCorrect blank blank_blockAligned i R o` and `visitedIter j blank emptyVisited = visitedIter i blank emptyVisited`
as HYPOTHESES, `(RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o) ↔ CriterionLists R o j D₀ (traceCountOne r₁) (traceCountOne r₂) pi`
— the reviewed `candidateCriterion_lists` with L := D₀ (its presentation derived by rewriting the visited conjunct with
the equality hV), L1, L2 the computed count-one lists, and LPi := pi the GENERATED Π list; no list presentation remains
assumed. `candidate_fossils_criterion_lists` keeps the reviewed shape for an arbitrary L with its hypothesis (only LPi
replaced). What remains hypothesised: the realisation and oracle correctness at i and the visited-set equality.

## E. The remaining gaps

Not done (named by the commission and stopped before): operational C2 filtering — the rotor, F0, F1 and π comparisons
still read R classically; the complete procedure P; achievement (c); any assertion about Λ's cardinality; parity
recovery; U1 (an executable presented-record representation); the spatial carrier L4/L5/L7; empirical execution (no
Golly run, extraction or validation rerun); residual elimination; Addendum 4; the `arcsAtt` field. **U2**, against the
audit report's wording (a decision of `OnGamma` and `OnCompanion` for a known, finitely supported field): U2 is now
effective for finite symbol tables — the origin-curve, companion, fossil and Π geometry: at any sufficient public fuel
(which exists, §C, and is recognised by the closure tests) the complete constructions give finite lists whose membership
characterises `OnGamma σ` (the reviewed `DescribesOrigin.halfEdge`), `OnCompanion σ` and `CompanionCell σ`
(`tableCompanionHalfEdge_iff`, `tableCompanionCells_iff`), the fossils of `lapSymbols σ` and the Π domain exactly; no
Bool-valued decision function and no fuel search is packaged as a definition (the fuel stays a public input).

**Scope.** M2 was continued within its recorded scope: the blank start and the public step rule remain constants of
the reviewed blank replay that generates the candidates; this milestone adds no input to it, changes no frozen M6
interface and asserts no recovery rule. No trajectory or concrete candidate was evaluated: no `#eval`, no example, and
no table, site list, receipt or snapshot was built or traced; there is no synthetic witness, Golly run, extraction or
validation rerun. C2 has not been operationally applied: `CriterionLists` is a proposition and nothing decides it. No
procedure P, no achievement (c), no claim about Λ's cardinality and no parity recovery: `tableFossilPipeline_pi_parity`
only names the record field whose parity is stored. No physical one-lap realisation is claimed for arbitrary tables:
the reviewed `one_lap_realisation` needs `FiniteOrigin σ` (proved for every table) and `H1 σ` (not available for an
arbitrary table); the results concern frozen geometry. The `arcsAtt` field (the companions of σ itself) is not traced
and not claimed: the general construction `tableCompanions F` enumerates the companions of `tableSymbols F` (item 3),
and inside the fossil pipeline it is the companions of `lapSymbols σ` that are traced, so no companion of σ itself is
enumerated beyond the fossils needed for Π. Nothing is decided classically in any operational definition: no module
opens `Classical`, and every operational footprint is empty or `[propext]`. U1 remains open. No disagreement between
the brief and the commission was found.

## Verification

* **Compile rounds** (scratch `rounds.txt`): round 1 (18:00:09, with the deliberate `¬ (0 : Nat) = 0` example) reported
  it and one real error; rounds 2 and 7 one error each, round 4 one unused-hypothesis warning (§Edits (1)); all fixed;
  rounds 3, 5, 6, 8, 9 (to 18:08:37) silent; tail probes of rounds 6 and 9 one error each at the inserted line. Placed:
  `lake build TurmiteLean.Parity.All` (195 jobs, 18:12:57–18:13:02), each module silent, six tail probes one error each
  (18:13:38); after a one-word rewording of the `TableCandidateFossils.lean` header (18:15:45) rebuilt, silent, probed.
  No `simp`, `unfold`, `#eval` or `example`; matches are reduced by `delta`, `rw` and `dsimp only`.
* **Pre-checks** (to 18:16:05): the generator rule finds 132 names (per module 25 / 20 / 34 / 16 / 31 / 6), no
  docstring line read as a declaration; `#check @` of all 132 silent; no clash with the 5,433 printed signatures of
  `docs/m6_curve_tracing_evidence` or any declaration of a Lean source; the forbidden-word grep finds only
  `RealisesArcs` and `RotorOracleCorrect` (5 each, in `TableCandidateFossils.lean`: 4 in the statements of the two
  criterion theorems, 1 in its header); the operational blocks are free of the brief's forbidden names; no module
  imports `TurmiteLean.Parity.All`; transitive closures 59 / 58 / 61 / 62 / 65 / 168 repository modules, the last through
  `TableCandidateCurves` (none of the oracle-driven layer's definitions is used).
* **Dry audit** (18:18:38–18:18:52; nothing written to the repository): generator 5,565 = 5,433 + 132; 9,792 records =
  9,558 + 234 (the 132 declarations and 102 auxiliaries); no equation, unfolding or simp record; no record of an existing
  name added, removed or changed.
* **The verifier, its only run** (`EVIDENCE=docs/m6_companion_tracing_evidence sh scripts/verify_parity.sh`,
  18:27:06–18:28:46): exit 0; last line `verify_parity: PASS`; 0 lines containing warning or error; 172 `Compiled` lines
  (166 + 6); `Proof-source scan passed for 174 Lean files`; `Prepared signatures for 5565`;
  `Kernel dependency audit passed for 9792`;
  `Preserved all 548 baseline named signatures and 1198 kernel dependency records.` Statements, audit and
  `TheoremStatements.lean` byte-identical to the dry run. No failed run, no rerun.
* **Inclusion** (`inclusion_check.py`, exit 0): the 5,433 prior signatures and 9,558 prior records identical; added
  exactly the 132 (per module as above); 234 new records = the 132 and 102 auxiliaries (14 structure-command records and
  2 fields of `TableSiteReceipt`, 62 inductive-command records, 14 matcher, structural-recursion and sparse case-analysis
  records, 10 abstracted proofs of theorems); no equation/simp record; axiom sets 88 none, 49 `[propext]`, 44
  `[propext, Quot.sound]`, 53 `[propext, Classical.choice, Quot.sound]`; every operational definition has exactly its
  expected line (17 none, 4 `[propext]`), `otherEntry` keeps its reviewed line; the propext-carrying auxiliaries of the
  operational data types are exactly their `.injEq` theorems; no abstracted proof belongs to an operational definition.
  A failure test on a scratch copy (the existing record line of `otherEntry` altered) exited 1.
* **Statement correspondence** (`statement_correspondence_check.py`, ends `sys.exit(0 if ok else 1)`): `129 PASS, 0 FAIL`, `exit: 0` (18:38:03) —
  (a)–(l): operational purity (blocks, signatures, exact audit lines, the reused `otherEntry`), other-arc orientation,
  entry/exit conversion, repeated components, exhausted receipts, global coverage, Π's two cell exclusions, no chosen
  period or budget, the j/j+1 timestamps and the C2 plug, 73 reviewed blocks byte-identical (statement and audit
  line), scope sentences (module headers, this report), no evaluation or placeholder. It supplements, and does not
  replace, the reading above. **Negative controls** (fresh scratch roots, the unchanged checker;
  `statement_correspondence_negative_control.py`): (1) the audit line of `tableFossilPipeline` set to
  `depends on axioms: [propext, Classical.choice, Quot.sound]`: checker exit 1, 1 FAIL; (2) the printed
  `x ∈ pi ↔ (stageRecord (tableSymbols F) V).erase.PiDom x` of `tableFossilPipeline_piDom` made one-directional
  (`→`): exit 1, 1 FAIL; (3) `(L : CurvePeriod (tiling (tableSymbols F)) axisEdge)` added to the signature of
  `tableSites`: exit 1, 2 FAIL; (4) the fossil-arcs conjunct of `candidate_fossils` at `lapIter j blank` instead of
  `lapIter (j + 1) blank`: exit 1, 1 FAIL (18:38:15–18:38:18). The repository files' sha256 were unchanged in all four.
* **Refusal rehearsal** (scratch replica, `lake`/`lean` shimmed, 18:18:12–18:18:16): `total: 65 ok, 0 failed` — 64
  refusals, each exit 2, "Nothing was built or written", no build attempt (EVIDENCE unset;
  `docs/m6_curve_tracing_evidence` in seven spellings; the 51 earlier archives; an existing directory, file and
  `existing symlink docs/existing_symlink (dangling)`; outside docs; docs itself) and the control (exit 1 at the shim);
  docs-tree snapshot `deab2c22b15ef049dd20e79da47d3e29065ae20dc2681e25901da8a6378f9fd8` unchanged.
* **Archives**: the 52 archives' 388 files hashed at 18:17:15 (equal to the orchestrator's list; `shasum -a 256 -c` 388
  OK); after the run (18:29:34) 388 OK, porcelain and `git diff --stat HEAD` over them empty; after the evidence writes (18:38:34) again 388 OK. Whole-tree
  baseline (4,563 files): exactly three differ — `TurmiteLean/Parity/All.lean`, `scripts/verify_parity.sh`,
  `scripts/parity/TheoremStatements.lean`. **Root verifier** on a fresh scratch replica (18:32:02–18:32:47): exit 0; 738
  declarations; 36 files; 1552 audited; 548 / 1198 preserved; its three regenerated files byte-identical to the tracked
  copies (`cmp`).
* **Evidence**: `docs/m6_companion_tracing_evidence/`, 17 files: the verifier's three and its output, the rehearsal log,
  the purity probe, the root-verifier output, both checkers with outputs, the failure test, the control driver and logs.

## Edits to existing files

* `scripts/verify_parity.sh`, exactly four edits before any verification write (18:16:50): the header milestone line now
  ends `m6-c2-criterion, m6-blank-replay,` / `# m6-curve-tracing and m6-companion-tracing milestones).`; the header
  archive list ends `docs/m6_c2_criterion_evidence, docs/m6_blank_replay_evidence,` / `# docs/m6_curve_tracing_evidence) or a path`;
  the 52nd `historical` entry `'docs/m6_curve_tracing_evidence'`; the six modules inserted before `All` in the compile
  loop. `sh -n` passes; 6 insertions, 5 deletions; the 52 entries equal the header list in order and the orchestrator's
  52 names as a set.
* `TurmiteLean/Parity/All.lean`: six imports appended after `TurmiteLean.Parity.TableCandidateCurves`.
  `scripts/parity/TheoremStatements.lean`: regenerated by the verifier, +132 lines, 0 deletions. No other existing file
  and no existing document was edited.
* **Deviations from the brief**: (1) more general than proposed: `tableSiteReceipts_describes` and
  `tableSiteReceipts_same_component` are stated for the sites of ANY recorded result, without the closed-origin
  hypothesis `hc` (unused: the entry orientation of a site holds for every result; keeping it would have left an
  unused-variable warning); (2) stronger: `tableCompanions_originIncomplete_spec` also gives the terminal state and the
  exact partial path, the fossil failure specs also give the pipeline equation, `tableSites_sound_entry` and
  `tableSites_component_independent` state the first and fourth bullets of item 1 directly; (3) extra declarations
  (`mem_traceStates`, four list lemmas, `tableExchanged_ext`, `otherEntry_ne_of_entry`, the receipt lemmas of §B–§C,
  `tableCompanions_ext_complete`, `tablePiList_piDom`, `tableFossilPipeline_fossilsIncomplete_components`), all
  clash-checked; (4) the checker matches the semantic predicates
  `Exchanged` and `CompanionCell` as whole words, so that the operational `tableExchanged` and `tableCompanionCells` are
  not mistaken for them, and reads the constructors' fields from the sources (the printer lists no constructor); (5)
  both recommended controls were run; (6) the checker reads this report's scope sentences, so the report was placed as
  a draft before its run and then in its final form (placed twice, the first time one line over the 340-line bound); between them the later results, the anchoring counts,
  the last clock rows and the citation paragraph were filled in, and some sentences outside §E were shortened or made
  explicit (abbreviated declaration names expanded, two clock rows merged; no scope sentence changed); a confirmation run of the checker on the final text preceded the commit; (7) one submitted command
  carried, as text, a fallback
  `|| python3 build_modules.py` without `-I` after the `python3 -I` run of the same scratch script; the `-I` run
  succeeded, so the fallback never executed (scratch `clock.txt`, 18:12:16).

## Clock

GMT, 2026-11-08, from `date -u` (scratch `clock.txt`, `rounds.txt`).

| event | time |
|---|---|
| commission received (orchestrator); branch created (orchestrator) | ≈ 17:03; 17:07:28 |
| preflight; record written and placed | 17:39:35–17:39:43; 17:41:05 |
| reading; rounds 1–9 and probes; placement, build, tail probes; purity probe | 17:41:18–17:58:32; 18:00:09–18:08:58; 18:12:41–18:15:48; 18:16:04 |
| pre-checks; verifier edits; archive baseline; rehearsal; dry audit and dry runs | to 18:16:05; 18:16:50; 18:17:15; 18:18:12–18:18:16; 18:18:38–18:26 |
| verifier run (only run); archives re-checked; evidence copies; inclusion and its failure test | 18:27:06–18:28:46; 18:29:34; 18:29:50; to 18:31:10 |
| root `scripts/verify.sh` replica; whole-tree check; report placed as a draft; correspondence; controls | 18:32:02–18:32:47; 18:33; 18:37; 18:38:03; 18:38:15–18:38:18 |
| evidence copies, archives; final anchoring count | 18:38:34–18:39:21; 18:38:52 (counts in the provenance paragraph) |
| citation check; final report placed; confirmation run; commit (these follow the count) | in the hand-back |

## Attribution and citation check

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable
5.1 session; the commit carries both `Co-Authored-By` trailers (Opus 5.5, then Fable 5.1).

**Citation check** (the scratch citation_check.py, reading this report, the new evidence's printed statements and outputs,
the six modules and the tracked file list): run 2 (18:41:20 GMT), on the text before this paragraph (which itself
contains no backticked span), classified all 444 backticked spans outside fenced code (368 distinct) — 376
identifiers or expressions of the printed statements and sources, 15 repository paths or evidence files, 9 scratch
files, 8 quoted evidence outputs, 7 commands, 7 quoted fragments of the edited verifier, 6 record suffixes, 5 hashes,
5 spans resolved by #check (propext), 2 branches, 2 symbolic spans, 1 evidence-script fragment and 1 scratch path —
0 unresolved; 1 relative link, resolving. Run 1 (18:40:37) left ten spans unresolved (eight abbreviated declaration
names and one proof-internal name, expanded or rephrased since, and the scratch-script name build_modules, added to
the allowed words); runs 3–5 (18:41:47–18:43:05), on successive final texts, reproduced run 2; the last run is in the
hand-back.
