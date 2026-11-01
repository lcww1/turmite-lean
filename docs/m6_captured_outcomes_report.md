# Captured stage outcomes in the finite packet-driven iteration — the captured trace and its runner, projections read from the stored outcomes, refinement and correspondence with the reviewed iteration, the transferred guarantees, and the record corrected — correspondence report

Status: **COMPLETE within its bounded scope** (written 2026-11-01 13:35–13:44 GMT). A bounded correction milestone. Three new modules, **264 named declarations (223 theorems, 38 definitions, 1 inductive type, 2 structures)**: `TurmiteLean/Parity/CapturedIteration.lean` (item 1 and the erasure core of item 3: the captured trace, the runner and its unfolding, every branch of a stage, receipts with provenance, the structural projections and counts, the erasure and `erase_runCaptured`, the agreement of every structural projection, the chain of produced records, unused tails and the graft law — 99 theorems, 23 definitions, 1 inductive type, 1 structure), `TurmiteLean/Parity/CapturedProjections.lean` (item 2 and the projection correspondences of item 3: the account, the observation, the failed stage, the logical footprints, the per-stage views, the translated segments, the phase accounts, retention and provenance, the bounds, the empty list, one and two packets, and the tail and graft laws of the account and observation — 75 theorems, 15 definitions, 1 structure) and `TurmiteLean/Parity/CapturedTransfer.lean` (item 4: the transferred guarantees — 49 theorems). **No existing operational definition and no existing theorem statement was changed**: all 3,998 prior named signatures are present and identical in the regenerated statements file, and all 7,444 prior kernel dependency records are present. The only edits to existing Lean files are three imports appended to `All.lean` and COMMENT-ONLY corrections in `PacketIteration.lean` and `IterationAccounting.lean` (mechanically checked: with comments stripped and whitespace normalised the two files are identical to their 14caaf7 versions). **Not claimed**: executable extraction; machine-level evaluation counts or runtime costs — the audit of §3 is an audit of the definitions' kernel terms, not of compiled code; any change of the reviewed adapter translation; an a-priori budget bound (the existing bound's limitation is kept exactly); packet existence; automatic budgets; infinite iteration; joint caches or vectors; residual elimination; Addendum 4.

Branch `lean/m6-captured-outcomes-2026-11-01`, created at 12:39 GMT from `14caaf7038cc2f4c6031ed8591d55ad837a1c178` (confirmed as HEAD on branch `lean/m6-packet-iteration-2026-11-01` at 12:38 GMT, title "Finite packet-driven iteration of the reviewed M6 pipeline: …"; the unfiltered `git status --porcelain` showed exactly 17 lines, all `??` and all under `backups/` or `docs/postrelease_*` — the author's pre-existing untracked material, untouched and uncommitted; `docs/m6_captured_outcomes_evidence` did not exist; no upstream is configured). The commission is recorded verbatim, with the clock time 12:39 GMT, in [m6_captured_outcomes_instruction_verbatim.md](m6_captured_outcomes_instruction_verbatim.md), written before any Lean. `vant-hunts` and `Turmites` were not accessed at all (no command, Git included, was run in, or read from, either). Every frozen M6 document, plan, tool, run output, transcript and hash list is preserved; no commit was amended; nothing was pushed.

## 1. Stored outcome data

**The captured trace** (`CapturedTrace : Handoff → Type`, `CapturedIteration.lean`) has three constructors:

* `nil h` — the packet list is exhausted at `h`;
* `stop h pk out hout hn rest` — the stage at `h` on `pk` produced the STORED outcome `out : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis)`, with its provenance `hout : h.stage pk = out` (§2) and the proof `hn : out.handoffResult h.rotor h.vis = none` that the STORED outcome hands nothing on; `rest` is the unconsumed suffix;
* `step h pk out hout h' hs t` — the stage produced the stored outcome `out` (with `hout`), `hs : out.handoffResult h.rotor h.vis = some h'` says that `h'` is the reviewed hand-off OF THE STORED OUTCOME, and `t : CapturedTrace h'` continues from `h'`.

Every attempted stage — the failed one included — therefore carries the actual `StageOutcome` value and whatever it holds: its branch, its failure information (`StageOutcome.shapeFailure`, `StageOutcome.pipelineStop`), its captures (`Capture6` … `Capture11` with their events) and, on completion, its decoded inputs, its run and its assembly.

**The runner** (`runCaptured : (h : Handoff) → List InputPacket → CapturedTrace h`) is defined by structural recursion on the finite packet list and NOT through `runPackets`:

```lean
noncomputable def runCaptured : (h : Handoff) → List InputPacket → CapturedTrace h
  | h, [] => .nil h
  | h, pk :: rest =>
    match hout : h.stage pk with
    | out =>
      match hres : out.handoffResult h.rotor h.vis with
      | none => .stop h pk out hout hres rest
      | some h' => .step h pk out hout h' hres (runCaptured h' rest)
```

The stage outcome is bound ONCE, the reviewed `handoffResult` is computed from the BOUND value, the bound value is stored in the `stop` or `step` constructor, and the recursion on the remaining packets happens only in the branch with a produced hand-off. The elaborated kernel term shows the single binding (`#print runCaptured._f` with `pp.match false`): `runCaptured.match_3 h (fun x => CapturedTrace h) (h.stage pk) fun out hout => runCaptured.match_1 (fun x => CapturedTrace h) (StageOutcome.handoffResult h.rotor h.vis out) (fun hres => CapturedTrace.stop h pk out hout hres rest) fun h' hres => CapturedTrace.step h pk out hout h' hres (x.1 h')`, where `runCaptured.match_3 h motive x h_1 := (fun x => h_1 x) x ⋯` applies the continuation to the discriminant once. Unfolding lemmas: `runCaptured_nil`, `runCaptured_cons_none`, `runCaptured_cons_some` (the stored outcome is `h.stage pk`, its stored provenance `rfl`), `runCaptured_cons`.

**Every branch.** A packet-shape failure at any of the six phases (`runCaptured_cons_shapeFailure`), a pipeline stop at any of the three gates (`runCaptured_cons_pipelineStop`) and a completed outcome whose assembly is not `assembled` (`runCaptured_cons_not_assembled`) stop the run with that outcome stored; a completed and assembled outcome advances to the reviewed `handoff` of its own payload with the reviewed adapters of the current hand-off's oracles (`runCaptured_cons_assembled`); the empty list gives `nil` (`runCaptured_nil`, and `runCaptured_nil_spec` in `CapturedProjections.lean`). Conversely the stored outcome of every stop is one of the three failure kinds (`CapturedTrace.stop_cases`, through the new general `StageOutcome.handoffResult_none_iff`), and the receipt of the failed stage says the same (`CapturedTrace.failure_cases`, `CapturedTrace.failure_handoffResult`).

**Counts kept distinct.** `CapturedTrace.attempted`, `CapturedTrace.advances`, `CapturedTrace.unconsumed` (and `stopped`, `handoffs`, `records`, `produced`, `final`, `lastHandoff`, `stages`, `failedAt`, `reached`), as in the reviewed trace: `CapturedTrace.attempted_eq` (attempted = advances + `stopped.toNat`), `CapturedTrace.advances_le_attempted`, `CapturedTrace.receipts_length`, `CapturedTrace.stages_length`, `CapturedTrace.handoffs_length`, `CapturedTrace.records_length`, `CapturedTrace.produced_length`, `CapturedTrace.unconsumed_of_not_stopped`, `CapturedTrace.failure_isSome`; for runs `runCaptured_attempted_add_unconsumed`, `runCaptured_attempted_le`, `runCaptured_unconsumed_eq_drop`, `runCaptured_receipts_packets` (the receipts' packets are the attempted prefix), `runCaptured_not_stopped`.

**Receipts.** `StageReceipt` (fields `start`, `packet`, `outcome` and the provenance `provenance : start.stage packet = outcome`); `CapturedTrace.receipts` (every attempted stage, in order, failed one included), `CapturedTrace.failure` (the failed stage's receipt), `CapturedTrace.firstReceipt`; `StageReceipt.stage` (hand-off and packet), `StageReceipt.observed` (record, presentation and the forgotten stored outcome, as a dependent pair); `StageReceipt.eq_stage`, `CapturedTrace.failure_mem`, `CapturedTrace.receipts_of_not_stopped`, `CapturedTrace.reached_receipts` (the k-th stored outcome ran at the hand-off reached after k advances) and the indexed runner form `runCaptured_receipt_getElem` (the k-th stored outcome of `runCaptured h pks` ran at `reached k` on `pks[k]`, and is the reviewed stage there). The brief's `outcomes`/`firstOutcome` are realised as `receipts`/`firstReceipt` (each receipt carries the hand-off, the packet, the stored outcome and its provenance).

**Payload, presentation, nested hand-off.** `CapturedTrace.step_fields`: the stored outcome of every step is `.completed s c res (.assembled src P hok)` with `StageOutcome.payload` equal to `some P` (a pattern-matching read of the stored assembly), the produced hand-off is `handoff h.state h.presentation P hok h.rotor h.vis` — state `targetState …`, presentation `nextPresentation P` (which presents it), oracles `rotorAdapter h.state h.rotor h'.state` and `visAdapter h.state h.vis h'.state` (nested). `CapturedTrace.payloads` lists the stored payloads (`CapturedTrace.payloads_length`), and `CapturedTrace.payloads_presentations` shows the produced presentations are their `nextPresentation`s. The chain of produced records transfers through the erasure: `CapturedTrace.reached_chain`, `CapturedTrace.final_chain`, `CapturedTrace.final_state_chain`, `CapturedTrace.handoffs_chain`, `CapturedTrace.final_rotor_chain`, `CapturedTrace.final_vis_chain`, `CapturedTrace.handoff_rotor_chain`, `CapturedTrace.handoff_vis_chain`, `CapturedTrace.reached_zero`, `CapturedTrace.reached_isSome`, `CapturedTrace.reached_advances`, `CapturedTrace.reached_succ_handoffs`, `CapturedTrace.reached_state_chain`.

## 2. Execution-provenance equations

Each `stop` and `step` stores `hout : h.stage pk = out`; each `StageReceipt` stores `provenance : start.stage packet = outcome`; each `CapturedView` (§3) stores the same equation for its stage. **What they are**: records of the runner's own computation — the runner stores `h.stage pk` itself with `rfl` (`runCaptured_cons_none`, `runCaptured_cons_some`) — identifying the stored value with the reviewed `stageRun` at that hand-off and packet (`Handoff.stage h pk` IS `stageRun h.state h.presentation h.rotor h.vis pk`, by `rfl`). Because the equation is a field, it holds in EVERY captured trace, not only in outputs of the runner (`CapturedTrace.receipts_provenance`, `CapturedTrace.receipts_eq_stages`). **What they are not**: semantic correctness assumptions. They involve no σ₀, no return index, no history and no correctness predicate; they say nothing about whether the outcome is the right one for a trajectory — only that it is the value the reviewed stage function has at the stored hand-off and packet.

**Where they are used** — only in proofs and statements, never to compute a value: (i) lawfulness and answer provenance of a stored footprint (`stored_footprint_lawful`, `stored_footprint_agrees_self`, `stored_footprint_agrees_chain`), which supply the lawfulness proofs that the reviewed translation `underlyingEvents`/`chainUnderlyingEvents` takes as arguments; (ii) erasure: `Handoff.next_eq_of_captured (hout : h.stage pk = out) : h.next pk = out.handoffResult h.rotor h.vis`, a proof transport turning the stored equations into the reviewed trace's transition equations; (iii) the correspondence theorems of §4 and the provenance-based facts of §3 (`stored_phases_of_decoded`, `CapturedTrace.receipts_accounting`, `CapturedTrace.folds_from_empty`, `stored_segment_eq_chainStageSegment`). The audit of §3 shows that these equations, and the constants their statements mention, occur only in proof and type positions of the projections.

## 3. Projections that read captured values

Every value-producing projection of the new layer reads the outcomes STORED in the trace — their footprints (`StageOutcome.footprint`, itself a read of the stored captures' events), their forgotten forms (`StageOutcome.forget`), their capture fields — and applies the reviewed adapter translation (`underlyingEvents`, `chainUnderlyingEvents`, `chainUnderlyingSegments`) to the stored logical footprints. The old `chainStageSegment` is not used operationally; it appears only in correspondence statements (`stored_segment_eq_chainStageSegment`, `CapturedTrace.segment_eq_chainStageSegment`, `CapturedTrace.segments_erase`).

| definition | its source text references (by reading the source) | data-level leaves outside the new modules (audit; structural constants omitted, see below) |
|---|---|---|
| `CapturedTrace.accountL`, `CapturedTrace.account` | the stored `out.footprint`, `underlyingEvents h.state h.rotor h.vis h'.state` of the continuation's `accountL`, `++`, `Subtype.mk`; proofs `stored_footprint_lawful`, `underlyingEvents_lawful`, `List.mem_append` | `StageOutcome.footprint`, `underlyingEvents`, `Subtype.mk`, `Subtype.val`, `List.nil`, `Handoff.state`/`presentation`/`rotor`/`vis` |
| `CapturedTrace.executed` | the stored `out.forget`, `ExecutedStages.exhausted`/`stopped`/`advanced`, `h'.state`, `h'.presentation` | `StageOutcome.forget`, `ExecutedStages.exhausted`/`stopped`/`advanced`, `Handoff.state`, `Handoff.presentation` |
| `CapturedTrace.observe` | `PacketObservation.mk` of `CapturedTrace.executed` and `CapturedTrace.account` | the union of the two rows above and `PacketObservation.mk` |
| `ExecutedStages.stageList` | patterns of `ExecutedStages`, `Sigma.mk`, pairs, lists | `ExecutedStages` constructors/`brecOn`/`casesOn`, `Sigma.mk`, `Prod.mk`, `List.cons`/`nil` |
| `CapturedTrace.receipts`, `CapturedTrace.failure`, `CapturedTrace.firstReceipt` | the stored `out` and `hout` as `StageReceipt.mk`; `List.head?` | `List.cons`/`nil`, `Option.some`/`none`, `List.head?` (and `StageReceipt.mk`, a new-module constructor) |
| `CapturedTrace.footprints` | `t.receipts.map (fun r => r.outcome.footprint)` | `StageOutcome.footprint`, `List.map`, `StageReceipt` field reads |
| `StageReceipt.stage`, `StageReceipt.observed` | field reads; `r.start.observed`, `r.outcome.forget`, `Sigma.mk` | `Prod.mk`; `Handoff.observed`, `StageOutcome.forget`, `Sigma.mk` |
| `CapturedTrace.views`, `CapturedView.shift`, `CapturedView.toStageView`, `CapturedView.receipt` | the stored `out`, `hout` as `CapturedView.mk`; `List.map (CapturedView.shift h.state h'.state)`; proof `stored_footprint_lawful`; `StageView.mk` | `List.map`/`cons`/`nil`, `Handoff.state`, `StageView.mk`, field reads |
| `CapturedTrace.segments` | `chainUnderlyingEvents h.state h.rotor h.vis v.chain v.outcome.footprint v.lawful` over the views | `chainUnderlyingEvents`, `StageOutcome.footprint`, `List.map`, `Handoff` fields, field reads |
| `StageOutcome.phases` | per constructor, the stored capture fields: `Capture6.events`, `Capture7.c6`/`prepEvents7`, `Capture8.c7`/`run7` with `Node7Result.events`, `Capture10.c8`/`run9`/`out10` with `Node9Output.transcript`/`Node10Output.transcript` mapped by `Event.query`, `Capture11.c10`/`prepEvents11`, the stored `res.events` | exactly those capture-field reads, `Node7Result.events`, `Node9Output.transcript`, `Node10Output.transcript`, `Node11Result.events`, `Event.query`, `List.map`/`cons`/`nil`, `StageOutcome.casesOn` |
| `CapturedTrace.phaseSegments` | `chainUnderlyingSegments h.state h.rotor h.vis v.chain v.outcome.phases _` over the views; proof `StageOutcome.mem_footprint_of_phase` | `chainUnderlyingSegments` and the `StageOutcome.phases` leaves |
| `CapturedTrace.footprintTotal` | the stored `out.footprint.length` | `StageOutcome.footprint`, `List.length` |
| `CapturedTrace.stageBound` | the stored `out.reviewedBound` | `StageOutcome.reviewedBound` — see the exception below |
| `CapturedTrace.payloads`, `StageOutcome.payload` | the stored `out.payload.toList`; patterns of `StageOutcome.completed`/`TargetOutput.assembled` | `Option.toList`/`some`/`none`, `StageOutcome.rec`, `TargetOutput.rec`, `StageOutcome.completed` |
| `CapturedTrace.attempted`, `advances`, `unconsumed`, `stopped`, `handoffs`, `records`, `produced`, `final`, `lastHandoff`, `stages`, `failedAt`, `reached`, `appendRest`, `graft` | constructor patterns, recursion, list/option/nat constructors, `Handoff.state`/`observed`, `List.map`, `List.getLast?`, `++` | only those (no outcome is read, no stage evaluated) |
| `CapturedTrace.erase` | `PacketTrace.nil`/`stop`/`step`; PROOFS `Handoff.next_eq_of_captured hout` and `.trans` | `PacketTrace.nil`, `PacketTrace.stop`, `PacketTrace.step` — no pipeline constant (proof transport only) |
| `runCaptured` (the runner) | `h.stage pk` (once), `out.handoffResult h.rotor h.vis`, the constructors, recursion | `Handoff.stage`, `StageOutcome.handoffResult` — the runner evaluates the stage once per attempted packet, as it must |

Data-level `Handoff.state`/`presentation`/`rotor`/`vis` leaves are the index and oracle arguments with which the reviewed read functions and translations are applied (e.g. `@StageOutcome.footprint h.state h.presentation _ out`, `underlyingEvents h.state h.rotor h.vis …`): reads of the stored hand-off, not evaluations of a stage. Omitted from the third column for readability (all present in the full output below): `Eq.ndrec`, `PProd.mk`, `PProd.proj_0`, `PUnit.unit` (the structural-recursion and indexed-family case-analysis plumbing: `Eq.ndrec` is the cast along the index equation inside the matchers of the indexed family `CapturedTrace`, computationally the identity), `HAdd.hAdd`, `OfNat.ofNat`, `instAddNat`, `instHAdd`, `instOfNatNat`, `HAppend.hAppend`, `List.instAppend`, `instHAppendOfAppend`, primitive projections `X.proj_i`, and the new modules' own matchers, `brecOn`/`casesOn`/`rec` and constructors (expanded or listed separately by the audit).

**The one documented exception — the bound.** `CapturedTrace.stageBound` reads the STORED outcomes, but its per-stage term is the reviewed `StageOutcome.reviewedBound`, whose decoded branch is the reviewed formula `StageInputs.bound`; the audit's tier 2 shows that formula's data-level constants: `siteListOf`, `StageInputs.items7` (`node7Items`), `StageInputs.sites9` (`node9Sites`), `StageInputs.run10` (`node10Run`), `StageInputs.items11` (`node11Items`), `budgetTotal`, `eventBudgetX`, `Node10Output.domain`. The bound therefore re-evaluates domain-generating pipeline functions on the stored decoded inputs: it is NOT among the projections claimed to read only captured values, and it is not an observation or an account. It is defined because item 4 asks to preserve the existing bound and its precise limitation; `CapturedTrace.footprintTotal` (the stored footprint lengths) is the captured-value bound, and `CapturedTrace.account_length_le_footprintTotal` uses only it. No new bound was generated (the commission's restriction).

**The audit.** A scratch Lean meta-program, kept outside the repository and run from it with `lake env lean <scratch file>` from the repository root at 13:28:56–13:29:01 GMT, after the last edit of the three modules; the script and its output are copied into the evidence directory as `dependency_audit.lean` and `dependency_audit_output.txt` (the `.lean` file there is not part of the build). For each of the 38 value-producing definitions it traverses the definition's VALUE with `Meta.transform`, skipping (not descending into) every subterm that is a proof (`Meta.isProof`), a type or a type former (`Meta.isTypeFormer`), and records every constant (and primitive projection) met in a DATA position; constants of the three new modules (matchers, `_f` bodies, `brecOn`, `casesOn`, structure projections) are expanded the same way to a fixed point; constants outside the new modules are the data-level leaves. **Tier 2** expands every project leaf again through the data positions of project definitions, transitively, stopping at and reporting any constant of the pipeline-stage pattern (`stageRun` and `stage7`/`stageW7`/`stage9`/`stage11`/`stageW11`, `Handoff.stage`, `Handoff.next`, `runPackets*`, `chainStageSegment`, `StageOutcome.assembly`, `StageOutcome.handoffResult`, `handoffOf`, `handoff`, `assemble`, `capture6`–`capture11`, `node6*`–`node11*`, `foldDX*`, `compressedFold*`, `stageRunInputs` (named in the brief; no constant of that name exists in the project), `scheduleD`, `siteListOf`, `foldSites`, `StageInputs.*`, `twoStagePackets*`, `secondHandoff`, and the old accounting projections `PacketTrace.account`/`accountL`/`executed`/`observe`/`segments`/`footprintTotal`/`stageBound`). It also checks COMPLETENESS (every non-auxiliary definition of the new modules is in the audited list) and asserts mechanically: no pipeline-stage constant in a data position of any audited definition except `runCaptured`, and no tier-2 pipeline hit except for `runCaptured` and `CapturedTrace.stageBound`. Result: **AUDIT PASS**. For contrast it prints, per definition, the union of `Expr.getUsedConstants` over the same expanded values (types and proofs included), its pipeline-stage members, the theorems cited in proof positions and the pipeline-stage constants named in their statements — e.g. for `CapturedTrace.accountL` the full set contains `Handoff.stage` and `StageOutcome.handoffResult` (in the TYPES of the stored fields) and the theorem `stored_footprint_lawful`, whose statement names `Handoff.stage`; for `CapturedTrace.erase` it contains `Handoff.next`, `Handoff.stage`, `StageOutcome.handoffResult` and `Handoff.next_eq_of_captured` — all in type or proof positions. The reviewed translation leaves themselves reach no pipeline constant: tier 2 of `underlyingEvents` (59 project constants), `chainUnderlyingEvents` (68), `chainUnderlyingSegments` (71), `StageOutcome.footprint` (54) and `StageOutcome.forget` (14) lists only adapter lookups of stored records (`rotorAdapterQ`, `visAdapterQ`, `visited2Q`, `visited2`, `visitedLookup`, `rotorLookup2`, `materialRotor2`, …), query/request plumbing and reads of stored outputs (`Node9Output.transcript`, `SiteReceipt.combined`, …).

**What the audit does and does not show.** It shows which constants the projections' kernel terms apply in data positions; it does not infer anything from the equality theorems, and it says nothing about compiled code, evaluation counts or costs. The stored outcomes are themselves the values `h.stage pk` produced by the runner — the projections read them, the runner computed them. The compiler-generated `_unsafe_rec` auxiliaries of the computable structural recursions (as for 54 auxiliaries already in the prior audit) are not definitions written in the source; the source contains none of the forbidden keywords. Lean accepts all projections except those calling the noncomputable reviewed translation or bound (`accountL`, `account`, `observe`, `segments`, `phaseSegments`, `stageBound`) as computable definitions, while `stageRun` and `runCaptured` are noncomputable — consistent with the audit, but not its basis.

<details><summary>The audit script (dependency_audit.lean)</summary>

```lean
import Lean
import TurmiteLean.Parity.CapturedTransfer

/-!
Data-level dependency audit of the value-producing definitions of the captured-outcomes layer.

For each audited definition, the VALUE of the definition is traversed with `Meta.transform`; a subterm is skipped
(not descended into) when it is a proof (`Meta.isProof`), a type or a type former (`Meta.isTypeFormer`, which
subsumes `isType`); every other constant met is recorded as occurring in a DATA position, as is every primitive
structure projection (`Expr.proj`). Constants declared in the three new modules (the definitions themselves, their
match/recursion auxiliaries, the recursors and constructors of the new types) are expanded the same way, to a fixed
point; the constants reached outside the new modules are the data-level leaves.

Tier 2: every data-level leaf that is a project constant (prefix `TurmiteLean`) is expanded again through the data
positions of project definitions, transitively, stopping at (and reporting) any constant that matches the
pipeline-stage pattern below; this shows what the leaves themselves evaluate.

For contrast, the union of `Expr.getUsedConstants` over the values of the same expanded new-module definitions
(types and proofs included) is printed as well, with its pipeline-stage members, the theorems it cites in proof
positions, and the pipeline-stage constants named in those theorems' statements.
-/

open Lean Meta Elab Command

def newModules : Array Name :=
  #[`TurmiteLean.Parity.CapturedIteration, `TurmiteLean.Parity.CapturedProjections,
    `TurmiteLean.Parity.CapturedTransfer]

def moduleOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]?
  | none => none

def isNewConst (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => newModules.contains m
  | none => false

def shortName (n : Name) : String :=
  let s := n.toString
  if s.startsWith "TurmiteLean.Parity." then (s.drop "TurmiteLean.Parity.".length).toString else s

/-- The pipeline-stage pattern (short names in `TurmiteLean.Parity`). -/
def isPipelineConst (n : Name) : Bool :=
  let s := n.toString
  if !s.startsWith "TurmiteLean.Parity." then false else
  let t := shortName n
  let exact := ["stageRun", "stage7", "stageW7", "stage9", "stage11", "stageW11", "Handoff.stage", "Handoff.next",
    "runPackets", "chainStageSegment", "StageOutcome.assembly", "StageOutcome.handoffResult", "handoffOf", "handoff",
    "assemble", "stageRunInputs", "scheduleD", "siteListOf", "foldSites", "twoStagePackets", "twoStagePacketsOf",
    "secondHandoff", "PacketTrace.account", "PacketTrace.accountL", "PacketTrace.executed", "PacketTrace.observe",
    "PacketTrace.segments", "PacketTrace.footprintTotal", "PacketTrace.stageBound"]
  exact.contains t ||
    (t.startsWith "capture" && t.length ≤ "capture11".length) ||
    t.startsWith "node6" || t.startsWith "node7" || t.startsWith "node8" || t.startsWith "node9" ||
    t.startsWith "node10" || t.startsWith "node11" || t.startsWith "foldDX" || t.startsWith "compressedFold" ||
    t.startsWith "StageInputs." || t.startsWith "stageRun" || t.startsWith "runPackets"

/-- Constants (and primitive projections) occurring in data positions of `e`. -/
def dataConsts (e : Expr) : MetaM (Array Name) := do
  let acc ← IO.mkRef (#[] : Array Name)
  let _ ← Meta.transform e (pre := fun e => do
    if (← Meta.isProof e) then return .done e
    if (← Meta.isTypeFormer e) then return .done e
    match e with
    | .const n _ =>
      acc.modify (·.push n)
      return .done e
    | .proj s i _ =>
      acc.modify (·.push (s ++ Name.mkSimple s!"proj_{i}"))
      return .continue
    | _ => return .continue)
  acc.get

structure AuditResult where
  expanded : NameSet := {}
  leaves : NameSet := {}
  newNonDefs : NameSet := {}

/-- Expand the constants of the new modules to a fixed point; collect the leaves outside them. -/
partial def auditClosure (env : Environment) (root : Name) : MetaM AuditResult := do
  let mut work : Array Name := #[root]
  let mut res : AuditResult := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if res.expanded.contains n || res.leaves.contains n || res.newNonDefs.contains n then continue
    if isNewConst env n then
      match env.find? n with
      | some (.defnInfo d) =>
        res := { res with expanded := res.expanded.insert n }
        for c in (← dataConsts d.value) do work := work.push c
      | some _ =>
        -- constructors, recursors, inductive types and structures of the new modules (no value to expand)
        res := { res with newNonDefs := res.newNonDefs.insert n }
      | none =>
        res := { res with leaves := res.leaves.insert n }
    else
      res := { res with leaves := res.leaves.insert n }
  return res

/-- Tier 2: transitive data-level closure through project definitions, stopping at pipeline constants. -/
partial def tier2 (env : Environment) (roots : Array Name) : MetaM (NameSet × NameSet) := do
  let mut work := roots
  let mut seen : NameSet := {}
  let mut hits : NameSet := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    if isPipelineConst n then
      hits := hits.insert n
      continue
    if !(n.toString.startsWith "TurmiteLean") then continue
    match env.find? n with
    | some (.defnInfo d) =>
      for c in (← dataConsts d.value) do work := work.push c
    | _ => pure ()
  return (seen, hits)

def sortedNames (s : NameSet) : Array String :=
  (s.toArray.map shortName).qsort (· < ·)

def audited : Array Name := #[
  -- CapturedIteration
  `TurmiteLean.Parity.runCaptured, `TurmiteLean.Parity.CapturedTrace.erase,
  `TurmiteLean.Parity.StageOutcome.payload, `TurmiteLean.Parity.StageReceipt.stage,
  `TurmiteLean.Parity.StageReceipt.observed, `TurmiteLean.Parity.CapturedTrace.attempted,
  `TurmiteLean.Parity.CapturedTrace.advances, `TurmiteLean.Parity.CapturedTrace.unconsumed,
  `TurmiteLean.Parity.CapturedTrace.stopped, `TurmiteLean.Parity.CapturedTrace.handoffs,
  `TurmiteLean.Parity.CapturedTrace.records, `TurmiteLean.Parity.CapturedTrace.produced,
  `TurmiteLean.Parity.CapturedTrace.final, `TurmiteLean.Parity.CapturedTrace.lastHandoff,
  `TurmiteLean.Parity.CapturedTrace.stages, `TurmiteLean.Parity.CapturedTrace.failedAt,
  `TurmiteLean.Parity.CapturedTrace.reached, `TurmiteLean.Parity.CapturedTrace.receipts,
  `TurmiteLean.Parity.CapturedTrace.failure, `TurmiteLean.Parity.CapturedTrace.firstReceipt,
  `TurmiteLean.Parity.CapturedTrace.payloads, `TurmiteLean.Parity.CapturedTrace.appendRest,
  `TurmiteLean.Parity.CapturedTrace.graft,
  -- CapturedProjections
  `TurmiteLean.Parity.CapturedTrace.accountL, `TurmiteLean.Parity.CapturedTrace.account,
  `TurmiteLean.Parity.CapturedTrace.executed, `TurmiteLean.Parity.CapturedTrace.observe,
  `TurmiteLean.Parity.ExecutedStages.stageList, `TurmiteLean.Parity.CapturedTrace.footprints,
  `TurmiteLean.Parity.CapturedView.shift, `TurmiteLean.Parity.CapturedView.toStageView,
  `TurmiteLean.Parity.CapturedView.receipt, `TurmiteLean.Parity.CapturedTrace.views,
  `TurmiteLean.Parity.CapturedTrace.segments, `TurmiteLean.Parity.StageOutcome.phases,
  `TurmiteLean.Parity.CapturedTrace.phaseSegments, `TurmiteLean.Parity.CapturedTrace.footprintTotal,
  `TurmiteLean.Parity.CapturedTrace.stageBound]

/-- Definitions allowed to evaluate a pipeline stage at the data level (the runner itself). -/
def tier1Allowed : Array Name := #[`TurmiteLean.Parity.runCaptured]

/-- Definitions whose leaves are allowed to evaluate pipeline-stage functions transitively: the runner, and the
reviewed per-stage bound (`StageOutcome.reviewedBound` → `StageInputs.bound`), documented in the report. -/
def tier2Allowed : Array Name := #[`TurmiteLean.Parity.runCaptured, `TurmiteLean.Parity.CapturedTrace.stageBound]

run_meta do
  let env ← getEnv
  -- every audited name is a definition of the new modules
  for n in audited do
    match env.find? n with
    | some (.defnInfo _) => unless isNewConst env n do throwError "not a new-module definition: {n}"
    | _ => throwError "not a definition: {n}"
  -- completeness: every non-auxiliary definition of the new modules is audited (auxiliaries: names whose last
  -- component starts with `_` or `match_`, recursion/case-analysis/no-confusion auxiliaries of the new types,
  -- auxiliaries of theorems, private splitters; structure projections are listed separately)
  let mut unaudited : Array Name := #[]
  let mut projections : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if isNewConst env n then
      if let .defnInfo _ := ci then
        let last := match n with | .str _ s => s | _ => ""
        let parentIsThm := match n with
          | .str p _ => (match env.find? p with | some (.thmInfo _) => true | _ => false)
          | _ => false
        let aux := last.startsWith "_" || last.startsWith "match_" || last == "splitter" ||
          ["brecOn", "go", "below", "casesOn", "ctorElim", "ctorElimType", "ctorIdx", "noConfusion",
            "noConfusionType", "elim", "recOn"].contains last || n.isInternal
        if env.isProjectionFn n then projections := projections.push n
        else if !aux && !parentIsThm && !audited.contains n then unaudited := unaudited.push n
  IO.println s!"== completeness: non-auxiliary definitions of the new modules not in the audited list: {unaudited.map shortName}"
  IO.println s!"   structure projections of the new structures (field reads, not audited separately): {((projections.map shortName).qsort (· < ·))}"
  unless unaudited.isEmpty do throwError "unaudited definitions: {unaudited}"
  let mut problems : Array String := #[]
  for n in audited do
    let some (.defnInfo d) := env.find? n | unreachable!
    let _ := d
    let res ← auditClosure env n
    -- the full constant set of the same expanded definitions, types and proofs included
    let mut used : NameSet := {}
    for e in res.expanded.toArray do
      if let some (.defnInfo de) := env.find? e then
        for c in de.value.getUsedConstants do used := used.insert c
    let usedOutside := used.toArray.filter fun c => !isNewConst env c || (match env.find? c with
      | some (.thmInfo _) => true | _ => false)
    let usedSet : NameSet := usedOutside.foldl (fun s c => s.insert c) {}
    let usedPipeline := usedOutside.filter isPipelineConst
    let thms := usedOutside.filter fun c => match env.find? c with | some (.thmInfo _) => true | _ => false
    let mut thmPipeline : NameSet := {}
    for t in thms do
      if let some ci := env.find? t then
        for c in ci.type.getUsedConstants do
          if isPipelineConst c then thmPipeline := thmPipeline.insert c
    let pipelineData := res.leaves.toArray.filter isPipelineConst
    let (seen2, hits) ← tier2 env (res.leaves.toArray.filter fun c => c.toString.startsWith "TurmiteLean")
    let seen2Project := seen2.toArray.filter fun c => c.toString.startsWith "TurmiteLean"
    IO.println s!"== {shortName n}"
    IO.println s!"   data-level leaves outside the new modules ({res.leaves.size}): {sortedNames res.leaves}"
    IO.println s!"   new-module definitions expanded ({res.expanded.size}): {sortedNames res.expanded}"
    IO.println s!"   new-module constructors/recursors/types met ({res.newNonDefs.size}): {sortedNames res.newNonDefs}"
    IO.println s!"   pipeline-stage constants at the data level: {(pipelineData.map shortName).qsort (· < ·)}"
    IO.println s!"   tier 2, project constants reached through the leaves: {seen2Project.size}; pipeline-stage hits: {sortedNames hits}"
    IO.println s!"   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems ({usedSet.size}): {sortedNames usedSet}"
    IO.println s!"   contrast, pipeline-stage constants among them (type or proof positions only, see above): {(usedPipeline.map shortName).qsort (· < ·)}"
    IO.println s!"   contrast, theorems cited in proof positions: {(thms.map shortName).qsort (· < ·)}; pipeline-stage constants named in their statements: {sortedNames thmPipeline}"
    if !pipelineData.isEmpty && !tier1Allowed.contains n then
      problems := problems.push s!"{n}: pipeline constants at the data level {pipelineData}"
    if !hits.isEmpty && !tier2Allowed.contains n then
      problems := problems.push s!"{n}: pipeline constants reached transitively {sortedNames hits}"
  -- what the two bound leaves evaluate, one level each
  for b in [`TurmiteLean.Parity.StageOutcome.reviewedBound, `TurmiteLean.Parity.StageInputs.bound] do
    if let some (.defnInfo db) := env.find? b then
      let cs := (← dataConsts db.value).foldl (fun s c => s.insert c) ({} : NameSet)
      IO.println s!"== bound leaf {shortName b}: data-level constants of its value: {sortedNames cs}"
  -- the reviewed translation and read-only leaves, transitively
  for b in [`TurmiteLean.Parity.underlyingEvents, `TurmiteLean.Parity.chainUnderlyingEvents,
      `TurmiteLean.Parity.chainUnderlyingSegments, `TurmiteLean.Parity.StageOutcome.footprint,
      `TurmiteLean.Parity.StageOutcome.forget] do
    let (seenB, hitsB) ← tier2 env #[b]
    let proj := seenB.toArray.filter fun c => c.toString.startsWith "TurmiteLean"
    let projSet : NameSet := proj.foldl (fun s c => s.insert c) {}
    IO.println s!"== translation/read leaf {shortName b}: project constants reached in data positions ({projSet.size}): {sortedNames projSet}; pipeline-stage hits: {sortedNames hitsB}"
  if problems.isEmpty then
    IO.println s!"AUDIT PASS: {audited.size} definitions; no pipeline-stage constant in a data position of any \
      projection (runCaptured excepted, which evaluates the stage once per packet); tier-2 hits only where \
      documented (runCaptured; CapturedTrace.stageBound through StageOutcome.reviewedBound)."
  else
    for p in problems do IO.println s!"PROBLEM: {p}"
    throwError "audit failed"
```

</details>

<details><summary>Its full output (dependency_audit_output.txt)</summary>

```text
== completeness: non-auxiliary definitions of the new modules not in the audited list: #[]
   structure projections of the new structures (field reads, not audited separately): #[CapturedView.chain, CapturedView.index, CapturedView.outcome, CapturedView.packet, CapturedView.start, StageReceipt.outcome, StageReceipt.packet, StageReceipt.start]
== runCaptured
   data-level leaves outside the new modules (10): #[Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, List.brecOn, List.casesOn, Option.casesOn, PProd.proj_0, StageOutcome.handoffResult]
   new-module definitions expanded (5): #[runCaptured, runCaptured._f, runCaptured.match_1, runCaptured.match_3, runCaptured.match_5]
   new-module constructors/recursors/types met (3): #[CapturedTrace.nil, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[Handoff.stage, StageOutcome.handoffResult]
   tier 2, project constants reached through the leaves: 10; pipeline-stage hits: #[Handoff.stage, StageOutcome.handoffResult]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (23): #[Eq, Eq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.below, List.brecOn, List.casesOn, List.cons, List.nil, Option, Option.casesOn, Option.none, Option.some, PProd, StageInputs, StageOutcome, StageOutcome.handoffResult]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.erase
   data-level leaves outside the new modules (7): #[Eq.ndrec, PProd.mk, PProd.proj_0, PUnit.unit, PacketTrace.nil, PacketTrace.step, PacketTrace.stop]
   new-module definitions expanded (6): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.erase, CapturedTrace.erase._f]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 3; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (32): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, Eq.trans, HEq, HEq.refl, Handoff, Handoff.next, Handoff.next_eq_of_captured, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, PacketTrace, PacketTrace.nil, PacketTrace.step, PacketTrace.stop, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.next, Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, Eq.trans, Handoff.next_eq_of_captured, eq_of_heq]; pipeline-stage constants named in their statements: #[Handoff.next, Handoff.stage, StageOutcome.handoffResult]
== StageOutcome.payload
   data-level leaves outside the new modules (5): #[Option.none, Option.some, StageOutcome.completed, StageOutcome.rec, TargetOutput.rec]
   new-module definitions expanded (4): #[StageOutcome.payload, StageOutcome.payload._sparseCasesOn_1, StageOutcome.payload._sparseCasesOn_2, StageOutcome.payload.match_1]
   new-module constructors/recursors/types met (0): #[]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 3; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (46): #[Bool, Bool.false, Bool.true, Capture10, Capture11, Capture6, Capture7, Capture8, Eq, Eq.refl, List, Nat, Nat.hasNotBit, Nat.land, Nat.ne_of_beq_eq_false, Nat.shiftRight, Node11Result, OfNat.ofNat, Option, Option.none, Option.some, StageOutcome, StageOutcome.completed, StageOutcome.ctorIdx, StageOutcome.mismatch11, StageOutcome.mismatch5, StageOutcome.mismatch7, StageOutcome.mismatch9, StageOutcome.mismatchW11, StageOutcome.mismatchW7, StageOutcome.rec, StageOutcome.stopped11, StageOutcome.stopped7, StageOutcome.stopped8, StoredArcState, TargetOutput, TargetOutput.assembled, TargetOutput.ctorIdx, TargetOutput.incomplete, TargetOutput.malformed, TargetOutput.noPayload, TargetOutput.rec, TargetPayload, TurmiteLean.Cell, instOfNatNat, targetAvailable]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[]
   contrast, theorems cited in proof positions: #[Nat.ne_of_beq_eq_false]; pipeline-stage constants named in their statements: #[]
== StageReceipt.stage
   data-level leaves outside the new modules (3): #[Prod.mk, StageReceipt.proj_0, StageReceipt.proj_1]
   new-module definitions expanded (3): #[StageReceipt.packet, StageReceipt.stage, StageReceipt.start]
   new-module constructors/recursors/types met (0): #[]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 2; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (3): #[Handoff, InputPacket, Prod.mk]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[]
   contrast, theorems cited in proof positions: #[]; pipeline-stage constants named in their statements: #[]
== StageReceipt.observed
   data-level leaves outside the new modules (7): #[Handoff.observed, Handoff.presentation, Handoff.state, Sigma.mk, StageOutcome.forget, StageReceipt.proj_0, StageReceipt.proj_2]
   new-module definitions expanded (3): #[StageReceipt.observed, StageReceipt.outcome, StageReceipt.start]
   new-module constructors/recursors/types met (0): #[]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 21; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (16): #[Handoff.observed, Handoff.presentation, Handoff.rotor, Handoff.state, Handoff.vis, List, Prod, Prod.fst, Prod.snd, Sigma.mk, StageInputs, StageOutcome, StageOutcome.forget, StoredArcState, TurmiteLean.Cell, Unit]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[]
   contrast, theorems cited in proof positions: #[]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.attempted
   data-level leaves outside the new modules (9): #[Eq.ndrec, HAdd.hAdd, OfNat.ofNat, PProd.mk, PProd.proj_0, PUnit.unit, instAddNat, instHAdd, instOfNatNat]
   new-module definitions expanded (6): #[CapturedTrace.attempted, CapturedTrace.attempted._f, CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (31): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HAdd.hAdd, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Nat, OfNat.ofNat, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq, instAddNat, instHAdd, instOfNatNat]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.advances
   data-level leaves outside the new modules (9): #[Eq.ndrec, HAdd.hAdd, OfNat.ofNat, PProd.mk, PProd.proj_0, PUnit.unit, instAddNat, instHAdd, instOfNatNat]
   new-module definitions expanded (6): #[CapturedTrace.advances, CapturedTrace.advances._f, CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (31): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HAdd.hAdd, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Nat, OfNat.ofNat, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq, instAddNat, instHAdd, instOfNatNat]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.unconsumed
   data-level leaves outside the new modules (5): #[Eq.ndrec, List.nil, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (6): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.unconsumed, CapturedTrace.unconsumed._f]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (26): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.nil, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.stopped
   data-level leaves outside the new modules (6): #[Bool.false, Bool.true, Eq.ndrec, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (6): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.stopped, CapturedTrace.stopped._f]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (28): #[Bool, Bool.false, Bool.true, Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.handoffs
   data-level leaves outside the new modules (6): #[Eq.ndrec, List.cons, List.nil, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (6): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.handoffs, CapturedTrace.handoffs._f]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (27): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.nil, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.records
   data-level leaves outside the new modules (8): #[Eq.ndrec, Handoff.state, List.cons, List.map, List.nil, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (7): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.handoffs, CapturedTrace.handoffs._f, CapturedTrace.records]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 2; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (29): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.map, List.nil, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, StoredArcState, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.produced
   data-level leaves outside the new modules (8): #[Eq.ndrec, Handoff.observed, List.cons, List.map, List.nil, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (7): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.handoffs, CapturedTrace.handoffs._f, CapturedTrace.produced]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 5; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (32): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.observed, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.map, List.nil, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, Prod, StageInputs, StageOutcome, StageOutcome.handoffResult, StoredArcState, TurmiteLean.Cell, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.final
   data-level leaves outside the new modules (4): #[Eq.ndrec, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (6): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.final, CapturedTrace.final._f]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (25): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.lastHandoff
   data-level leaves outside the new modules (7): #[Eq.ndrec, List.cons, List.getLast?, List.nil, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (7): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.handoffs, CapturedTrace.handoffs._f, CapturedTrace.lastHandoff]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (28): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.getLast?, List.nil, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.stages
   data-level leaves outside the new modules (7): #[Eq.ndrec, List.cons, List.nil, PProd.mk, PProd.proj_0, PUnit.unit, Prod.mk]
   new-module definitions expanded (6): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.stages, CapturedTrace.stages._f]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (29): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.nil, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, Prod, Prod.mk, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.failedAt
   data-level leaves outside the new modules (7): #[Eq.ndrec, Option.none, Option.some, PProd.mk, PProd.proj_0, PUnit.unit, Prod.mk]
   new-module definitions expanded (6): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.failedAt, CapturedTrace.failedAt._f]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (27): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, Prod, Prod.mk, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.reached
   data-level leaves outside the new modules (7): #[Eq.ndrec, Nat.casesOn, Option.none, Option.some, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (6): #[CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.reached, CapturedTrace.reached._f, CapturedTrace.reached.match_1]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (30): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Nat, Nat.casesOn, Nat.succ, OfNat.ofNat, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq, instOfNatNat]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.receipts
   data-level leaves outside the new modules (6): #[Eq.ndrec, List.cons, List.nil, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (6): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.receipts, CapturedTrace.receipts._f]
   new-module constructors/recursors/types met (5): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop, StageReceipt.mk]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (27): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.nil, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.failure
   data-level leaves outside the new modules (6): #[Eq.ndrec, Option.none, Option.some, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (6): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.failure, CapturedTrace.failure._f]
   new-module constructors/recursors/types met (5): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop, StageReceipt.mk]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (25): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.firstReceipt
   data-level leaves outside the new modules (7): #[Eq.ndrec, List.cons, List.head?, List.nil, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (7): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.firstReceipt, CapturedTrace.receipts, CapturedTrace.receipts._f]
   new-module constructors/recursors/types met (5): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop, StageReceipt.mk]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (28): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.head?, List.nil, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.payloads
   data-level leaves outside the new modules (16): #[Eq.ndrec, HAppend.hAppend, Handoff.presentation, Handoff.state, List.instAppend, List.nil, Option.none, Option.some, Option.toList, PProd.mk, PProd.proj_0, PUnit.unit, StageOutcome.completed, StageOutcome.rec, TargetOutput.rec, instHAppendOfAppend]
   new-module definitions expanded (10): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.payloads, CapturedTrace.payloads._f, StageOutcome.payload, StageOutcome.payload._sparseCasesOn_1, StageOutcome.payload._sparseCasesOn_2, StageOutcome.payload.match_1]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 7; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (69): #[Bool, Bool.false, Bool.true, Capture10, Capture11, Capture6, Capture7, Capture8, Eq, Eq.ndrec, Eq.refl, Eq.symm, HAppend.hAppend, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.instAppend, List.nil, Nat, Nat.hasNotBit, Nat.land, Nat.ne_of_beq_eq_false, Nat.shiftRight, Node11Result, OfNat.ofNat, Option, Option.none, Option.some, Option.toList, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.completed, StageOutcome.ctorIdx, StageOutcome.handoffResult, StageOutcome.mismatch11, StageOutcome.mismatch5, StageOutcome.mismatch7, StageOutcome.mismatch9, StageOutcome.mismatchW11, StageOutcome.mismatchW7, StageOutcome.rec, StageOutcome.stopped11, StageOutcome.stopped7, StageOutcome.stopped8, StoredArcState, TargetOutput, TargetOutput.assembled, TargetOutput.ctorIdx, TargetOutput.incomplete, TargetOutput.malformed, TargetOutput.noPayload, TargetOutput.rec, TargetPayload, TurmiteLean.Cell, eq_of_heq, instHAppendOfAppend, instOfNatNat, targetAvailable]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, Nat.ne_of_beq_eq_false, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.appendRest
   data-level leaves outside the new modules (7): #[Eq.ndrec, HAppend.hAppend, List.instAppend, PProd.mk, PProd.proj_0, PUnit.unit, instHAppendOfAppend]
   new-module definitions expanded (6): #[CapturedTrace.appendRest, CapturedTrace.appendRest._f, CapturedTrace.appendRest.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (28): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HAppend.hAppend, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.instAppend, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq, instHAppendOfAppend]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.graft
   data-level leaves outside the new modules (4): #[Eq.ndrec, PProd.mk, PProd.proj_0, PUnit.unit]
   new-module definitions expanded (6): #[CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.graft, CapturedTrace.graft._f, CapturedTrace.graft.match_1]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 0; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (25): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.accountL
   data-level leaves outside the new modules (16): #[Eq.ndrec, HAppend.hAppend, Handoff.presentation, Handoff.rotor, Handoff.state, Handoff.vis, List.instAppend, List.nil, PProd.mk, PProd.proj_0, PUnit.unit, StageOutcome.footprint, Subtype.mk, Subtype.val, instHAppendOfAppend, underlyingEvents]
   new-module definitions expanded (6): #[CapturedTrace.accountL, CapturedTrace.accountL._f, CapturedTrace.accountL.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 120; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (53): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, Event, Event.Lawful, False.elim, HAppend.hAppend, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, Iff.mp, InputPacket, List, List.Mem, List.Mem.casesOn, List.Mem.head, List.Mem.tail, List.cons, List.ctorIdx, List.instAppend, List.instMembership, List.mem_append, List.nil, Membership.mem, Option, Option.none, Option.some, Or, Or.casesOn, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.footprint, StageOutcome.handoffResult, Subtype, Subtype.mk, Subtype.property, Subtype.val, eq_of_heq, instHAppendOfAppend, noConfusion_of_Nat, stored_footprint_lawful, underlyingEvents, underlyingEvents_lawful]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, Iff.mp, List.mem_append, Subtype.property, eq_of_heq, noConfusion_of_Nat, stored_footprint_lawful, underlyingEvents_lawful]; pipeline-stage constants named in their statements: #[Handoff.stage]
== CapturedTrace.account
   data-level leaves outside the new modules (16): #[Eq.ndrec, HAppend.hAppend, Handoff.presentation, Handoff.rotor, Handoff.state, Handoff.vis, List.instAppend, List.nil, PProd.mk, PProd.proj_0, PUnit.unit, StageOutcome.footprint, Subtype.mk, Subtype.val, instHAppendOfAppend, underlyingEvents]
   new-module definitions expanded (7): #[CapturedTrace.account, CapturedTrace.accountL, CapturedTrace.accountL._f, CapturedTrace.accountL.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 120; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (53): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, Event, Event.Lawful, False.elim, HAppend.hAppend, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, Iff.mp, InputPacket, List, List.Mem, List.Mem.casesOn, List.Mem.head, List.Mem.tail, List.cons, List.ctorIdx, List.instAppend, List.instMembership, List.mem_append, List.nil, Membership.mem, Option, Option.none, Option.some, Or, Or.casesOn, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.footprint, StageOutcome.handoffResult, Subtype, Subtype.mk, Subtype.property, Subtype.val, eq_of_heq, instHAppendOfAppend, noConfusion_of_Nat, stored_footprint_lawful, underlyingEvents, underlyingEvents_lawful]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, Iff.mp, List.mem_append, Subtype.property, eq_of_heq, noConfusion_of_Nat, stored_footprint_lawful, underlyingEvents_lawful]; pipeline-stage constants named in their statements: #[Handoff.stage]
== CapturedTrace.executed
   data-level leaves outside the new modules (10): #[Eq.ndrec, ExecutedStages.advanced, ExecutedStages.exhausted, ExecutedStages.stopped, Handoff.presentation, Handoff.state, PProd.mk, PProd.proj_0, PUnit.unit, StageOutcome.forget]
   new-module definitions expanded (6): #[CapturedTrace.accountL.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.executed, CapturedTrace.executed._f]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 21; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (30): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, ExecutedStages, ExecutedStages.advanced, ExecutedStages.exhausted, ExecutedStages.stopped, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.forget, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.observe
   data-level leaves outside the new modules (21): #[Eq.ndrec, ExecutedStages.advanced, ExecutedStages.exhausted, ExecutedStages.stopped, HAppend.hAppend, Handoff.presentation, Handoff.rotor, Handoff.state, Handoff.vis, List.instAppend, List.nil, PProd.mk, PProd.proj_0, PUnit.unit, PacketObservation.mk, StageOutcome.footprint, StageOutcome.forget, Subtype.mk, Subtype.val, instHAppendOfAppend, underlyingEvents]
   new-module definitions expanded (10): #[CapturedTrace.account, CapturedTrace.accountL, CapturedTrace.accountL._f, CapturedTrace.accountL.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.executed, CapturedTrace.executed._f, CapturedTrace.observe]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 135; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (59): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, Event, Event.Lawful, ExecutedStages, ExecutedStages.advanced, ExecutedStages.exhausted, ExecutedStages.stopped, False.elim, HAppend.hAppend, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, Iff.mp, InputPacket, List, List.Mem, List.Mem.casesOn, List.Mem.head, List.Mem.tail, List.cons, List.ctorIdx, List.instAppend, List.instMembership, List.mem_append, List.nil, Membership.mem, Option, Option.none, Option.some, Or, Or.casesOn, PProd, PProd.mk, PUnit, PUnit.unit, PacketObservation.mk, StageInputs, StageOutcome, StageOutcome.footprint, StageOutcome.forget, StageOutcome.handoffResult, Subtype, Subtype.mk, Subtype.property, Subtype.val, eq_of_heq, instHAppendOfAppend, noConfusion_of_Nat, stored_footprint_lawful, underlyingEvents, underlyingEvents_lawful]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, Iff.mp, List.mem_append, Subtype.property, eq_of_heq, noConfusion_of_Nat, stored_footprint_lawful, underlyingEvents_lawful]; pipeline-stage constants named in their statements: #[Handoff.stage]
== ExecutedStages.stageList
   data-level leaves outside the new modules (11): #[Eq.ndrec, ExecutedStages.advanced, ExecutedStages.brecOn, ExecutedStages.casesOn, ExecutedStages.exhausted, ExecutedStages.stopped, List.cons, List.nil, PProd.proj_0, Prod.mk, Sigma.mk]
   new-module definitions expanded (3): #[ExecutedStages.stageList, ExecutedStages.stageList._f, ExecutedStages.stageList.match_1]
   new-module constructors/recursors/types met (0): #[]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 7; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (28): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, ExecutedStages, ExecutedStages.advanced, ExecutedStages.below, ExecutedStages.brecOn, ExecutedStages.casesOn, ExecutedStages.exhausted, ExecutedStages.stopped, HEq, HEq.refl, List, List.cons, List.nil, PProd, Prod, Prod.fst, Prod.mk, Prod.snd, Sigma, Sigma.mk, StageOutcome, StoredArcState, TurmiteLean.Cell, Unit, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.footprints
   data-level leaves outside the new modules (12): #[Eq.ndrec, Handoff.presentation, Handoff.state, List.cons, List.map, List.nil, PProd.mk, PProd.proj_0, PUnit.unit, StageOutcome.footprint, StageReceipt.proj_0, StageReceipt.proj_2]
   new-module definitions expanded (9): #[CapturedTrace.attempted.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.footprints, CapturedTrace.receipts, CapturedTrace.receipts._f, StageReceipt.outcome, StageReceipt.start]
   new-module constructors/recursors/types met (5): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop, StageReceipt.mk]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 60; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (30): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, Event, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.map, List.nil, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.footprint, StageOutcome.handoffResult, eq_of_heq]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedView.shift
   data-level leaves outside the new modules (11): #[CapturedView.proj_0, CapturedView.proj_1, CapturedView.proj_2, CapturedView.proj_3, CapturedView.proj_4, HAdd.hAdd, List.cons, OfNat.ofNat, instAddNat, instHAdd, instOfNatNat]
   new-module definitions expanded (6): #[CapturedView.chain, CapturedView.index, CapturedView.outcome, CapturedView.packet, CapturedView.shift, CapturedView.start]
   new-module constructors/recursors/types met (1): #[CapturedView.mk]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 5; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (10): #[CapturedView.lawful, CapturedView.provenance, HAdd.hAdd, List.cons, Nat, OfNat.ofNat, StoredArcState, instAddNat, instHAdd, instOfNatNat]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[]
   contrast, theorems cited in proof positions: #[CapturedView.lawful, CapturedView.provenance]; pipeline-stage constants named in their statements: #[Handoff.stage]
== CapturedView.toStageView
   data-level leaves outside the new modules (5): #[CapturedView.proj_0, CapturedView.proj_1, CapturedView.proj_2, CapturedView.proj_3, StageView.mk]
   new-module definitions expanded (5): #[CapturedView.chain, CapturedView.index, CapturedView.packet, CapturedView.start, CapturedView.toStageView]
   new-module constructors/recursors/types met (0): #[]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 5; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (2): #[StageView.mk, StoredArcState]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[]
   contrast, theorems cited in proof positions: #[]; pipeline-stage constants named in their statements: #[]
== CapturedView.receipt
   data-level leaves outside the new modules (3): #[CapturedView.proj_2, CapturedView.proj_3, CapturedView.proj_4]
   new-module definitions expanded (4): #[CapturedView.outcome, CapturedView.packet, CapturedView.receipt, CapturedView.start]
   new-module constructors/recursors/types met (1): #[StageReceipt.mk]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 3; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (2): #[CapturedView.provenance, StoredArcState]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[]
   contrast, theorems cited in proof positions: #[CapturedView.provenance]; pipeline-stage constants named in their statements: #[Handoff.stage]
== CapturedTrace.views
   data-level leaves outside the new modules (18): #[CapturedView.proj_0, CapturedView.proj_1, CapturedView.proj_2, CapturedView.proj_3, CapturedView.proj_4, Eq.ndrec, HAdd.hAdd, Handoff.state, List.cons, List.map, List.nil, OfNat.ofNat, PProd.mk, PProd.proj_0, PUnit.unit, instAddNat, instHAdd, instOfNatNat]
   new-module definitions expanded (12): #[CapturedTrace.accountL.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.views, CapturedTrace.views._f, CapturedView.chain, CapturedView.index, CapturedView.outcome, CapturedView.packet, CapturedView.shift, CapturedView.start]
   new-module constructors/recursors/types met (5): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop, CapturedView.mk]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 7; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (38): #[CapturedView.lawful, CapturedView.provenance, Eq, Eq.ndrec, Eq.refl, Eq.symm, HAdd.hAdd, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.map, List.nil, Nat, OfNat.ofNat, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, StoredArcState, eq_of_heq, instAddNat, instHAdd, instOfNatNat, stored_footprint_lawful]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[CapturedView.lawful, CapturedView.provenance, Eq.symm, eq_of_heq, stored_footprint_lawful]; pipeline-stage constants named in their statements: #[Handoff.stage]
== CapturedTrace.segments
   data-level leaves outside the new modules (23): #[CapturedView.proj_0, CapturedView.proj_1, CapturedView.proj_2, CapturedView.proj_3, CapturedView.proj_4, Eq.ndrec, HAdd.hAdd, Handoff.presentation, Handoff.rotor, Handoff.state, Handoff.vis, List.cons, List.map, List.nil, OfNat.ofNat, PProd.mk, PProd.proj_0, PUnit.unit, StageOutcome.footprint, chainUnderlyingEvents, instAddNat, instHAdd, instOfNatNat]
   new-module definitions expanded (13): #[CapturedTrace.accountL.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.segments, CapturedTrace.views, CapturedTrace.views._f, CapturedView.chain, CapturedView.index, CapturedView.outcome, CapturedView.packet, CapturedView.shift, CapturedView.start]
   new-module constructors/recursors/types met (5): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop, CapturedView.mk]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 134; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (42): #[CapturedTrace.segments._proof_1, CapturedView.lawful, CapturedView.provenance, Eq, Eq.ndrec, Eq.refl, Eq.symm, Event, HAdd.hAdd, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.map, List.nil, Nat, OfNat.ofNat, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.footprint, StageOutcome.handoffResult, StoredArcState, chainUnderlyingEvents, eq_of_heq, instAddNat, instHAdd, instOfNatNat, stored_footprint_lawful]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[CapturedTrace.segments._proof_1, CapturedView.lawful, CapturedView.provenance, Eq.symm, eq_of_heq, stored_footprint_lawful]; pipeline-stage constants named in their statements: #[Handoff.stage]
== StageOutcome.phases
   data-level leaves outside the new modules (19): #[Capture10.c8, Capture10.out10, Capture10.run9, Capture11.c10, Capture11.prepEvents11, Capture6.events, Capture7.c6, Capture7.prepEvents7, Capture8.c7, Capture8.run7, Event.query, List.cons, List.map, List.nil, Node10Output.transcript, Node11Result.events, Node7Result.events, Node9Output.transcript, StageOutcome.casesOn]
   new-module definitions expanded (2): #[StageOutcome.phases, StageOutcome.phases.match_1]
   new-module constructors/recursors/types met (0): #[]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 48; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (43): #[Capture10, Capture10.c8, Capture10.out10, Capture10.run9, Capture11, Capture11.c10, Capture11.prepEvents11, Capture6, Capture6.events, Capture7, Capture7.c6, Capture7.prepEvents7, Capture8, Capture8.c7, Capture8.run7, Event, Event.query, List, List.cons, List.map, List.nil, Nat, Node10Output.transcript, Node11Result, Node11Result.events, Node7Result.events, Node9Output.transcript, Query, StageOutcome, StageOutcome.casesOn, StageOutcome.completed, StageOutcome.mismatch11, StageOutcome.mismatch5, StageOutcome.mismatch7, StageOutcome.mismatch9, StageOutcome.mismatchW11, StageOutcome.mismatchW7, StageOutcome.stopped11, StageOutcome.stopped7, StageOutcome.stopped8, StoredArcState, TargetOutput, TurmiteLean.Cell]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[]
   contrast, theorems cited in proof positions: #[]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.phaseSegments
   data-level leaves outside the new modules (38): #[Capture10.c8, Capture10.out10, Capture10.run9, Capture11.c10, Capture11.prepEvents11, Capture6.events, Capture7.c6, Capture7.prepEvents7, Capture8.c7, Capture8.run7, CapturedView.proj_0, CapturedView.proj_1, CapturedView.proj_2, CapturedView.proj_3, CapturedView.proj_4, Eq.ndrec, Event.query, HAdd.hAdd, Handoff.presentation, Handoff.rotor, Handoff.state, Handoff.vis, List.cons, List.map, List.nil, Node10Output.transcript, Node11Result.events, Node7Result.events, Node9Output.transcript, OfNat.ofNat, PProd.mk, PProd.proj_0, PUnit.unit, StageOutcome.casesOn, chainUnderlyingSegments, instAddNat, instHAdd, instOfNatNat]
   new-module definitions expanded (15): #[CapturedTrace.accountL.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.phaseSegments, CapturedTrace.views, CapturedTrace.views._f, CapturedView.chain, CapturedView.index, CapturedView.outcome, CapturedView.packet, CapturedView.shift, CapturedView.start, StageOutcome.phases, StageOutcome.phases.match_1]
   new-module constructors/recursors/types met (5): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop, CapturedView.mk]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 131; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (76): #[Capture10, Capture10.c8, Capture10.out10, Capture10.run9, Capture11, Capture11.c10, Capture11.prepEvents11, Capture6, Capture6.events, Capture7, Capture7.c6, Capture7.prepEvents7, Capture8, Capture8.c7, Capture8.run7, CapturedTrace.phaseSegments._proof_1, CapturedView.lawful, CapturedView.provenance, Eq, Eq.ndrec, Eq.refl, Eq.symm, Event, Event.query, HAdd.hAdd, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.cons, List.map, List.nil, Nat, Node10Output.transcript, Node11Result, Node11Result.events, Node7Result.events, Node9Output.transcript, OfNat.ofNat, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, Query, StageInputs, StageOutcome, StageOutcome.casesOn, StageOutcome.completed, StageOutcome.handoffResult, StageOutcome.mismatch11, StageOutcome.mismatch5, StageOutcome.mismatch7, StageOutcome.mismatch9, StageOutcome.mismatchW11, StageOutcome.mismatchW7, StageOutcome.stopped11, StageOutcome.stopped7, StageOutcome.stopped8, StoredArcState, TargetOutput, TurmiteLean.Cell, chainUnderlyingSegments, eq_of_heq, instAddNat, instHAdd, instOfNatNat, stored_footprint_lawful]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[CapturedTrace.phaseSegments._proof_1, CapturedView.lawful, CapturedView.provenance, Eq.symm, eq_of_heq, stored_footprint_lawful]; pipeline-stage constants named in their statements: #[Handoff.stage]
== CapturedTrace.footprintTotal
   data-level leaves outside the new modules (13): #[Eq.ndrec, HAdd.hAdd, Handoff.presentation, Handoff.state, List.length, OfNat.ofNat, PProd.mk, PProd.proj_0, PUnit.unit, StageOutcome.footprint, instAddNat, instHAdd, instOfNatNat]
   new-module definitions expanded (6): #[CapturedTrace.accountL.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.footprintTotal, CapturedTrace.footprintTotal._f]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 58; pipeline-stage hits: #[]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (34): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, Event, HAdd.hAdd, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, List.length, Nat, OfNat.ofNat, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.footprint, StageOutcome.handoffResult, eq_of_heq, instAddNat, instHAdd, instOfNatNat]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== CapturedTrace.stageBound
   data-level leaves outside the new modules (14): #[Eq.ndrec, HAdd.hAdd, Handoff.presentation, Handoff.rotor, Handoff.state, Handoff.vis, OfNat.ofNat, PProd.mk, PProd.proj_0, PUnit.unit, StageOutcome.reviewedBound, instAddNat, instHAdd, instOfNatNat]
   new-module definitions expanded (6): #[CapturedTrace.accountL.match_1, CapturedTrace.brecOn, CapturedTrace.brecOn.go, CapturedTrace.casesOn, CapturedTrace.stageBound, CapturedTrace.stageBound._f]
   new-module constructors/recursors/types met (4): #[CapturedTrace.nil, CapturedTrace.rec, CapturedTrace.step, CapturedTrace.stop]
   pipeline-stage constants at the data level: #[]
   tier 2, project constants reached through the leaves: 67; pipeline-stage hits: #[StageInputs.bound]
   contrast, getUsedConstants of the expanded values (types and proofs included), outside the new modules or theorems (32): #[Eq, Eq.ndrec, Eq.refl, Eq.symm, HAdd.hAdd, HEq, HEq.refl, Handoff, Handoff.presentation, Handoff.rotor, Handoff.stage, Handoff.state, Handoff.vis, InputPacket, List, Nat, OfNat.ofNat, Option, Option.none, Option.some, PProd, PProd.mk, PUnit, PUnit.unit, StageInputs, StageOutcome, StageOutcome.handoffResult, StageOutcome.reviewedBound, eq_of_heq, instAddNat, instHAdd, instOfNatNat]
   contrast, pipeline-stage constants among them (type or proof positions only, see above): #[Handoff.stage, StageOutcome.handoffResult]
   contrast, theorems cited in proof positions: #[Eq.symm, eq_of_heq]; pipeline-stage constants named in their statements: #[]
== bound leaf StageOutcome.reviewedBound: data-level constants of its value: #[List.length, StageInputs.bound, StageOutcome.decoded, StageOutcome.footprint, StageOutcome.reviewedBound.match_1]
== bound leaf StageInputs.bound: data-level constants of its value: #[HAdd.hAdd, List.length, Node10Output.domain, StageInputs.b, StageInputs.b9, StageInputs.items11, StageInputs.items7, StageInputs.run10, StageInputs.sites9, budgetTotal, eventBudgetX, instAddNat, instHAdd, siteListOf]
== translation/read leaf underlyingEvents: project constants reached in data positions (59): #[Event.casesOn, Event.input, Event.query, Event.rec, ObservableState.N, ObservableState.mk, ObservableState.proj_8, OracleAnswer.rotor, OracleAnswer.vis, OracleRequest.casesOn, OracleRequest.rec, OracleRequest.rotor, OracleRequest.vis, Query.casesOn, Query.rec, Query.rotor, Query.vis, StoredArcState.N, StoredArcState.c0, StoredArcState.c1, StoredArcState.erase, StoredArcState.materialRotor, StoredArcState.materialRotor1, StoredArcState.materialRotor2, StoredArcState.proj_1, StoredArcState.proj_5, StoredArcState.proj_8, StoredArcState.proj_9, StoredArcState.recoverTile, StoredArcState.π, TurmiteLean.Corner.casesOn, TurmiteLean.Corner.rec, TurmiteLean.Rotor.casesOn, TurmiteLean.Rotor.left, TurmiteLean.Rotor.rec, TurmiteLean.Rotor.right, TurmiteLean.Tile.casesOn, TurmiteLean.Tile.neSw, TurmiteLean.Tile.nwSe, TurmiteLean.Tile.rec, TurmiteLean.Tile.switchRotor, TurmiteLean.instReprRotor.repr.match_1, TurmiteLean.oddColour, cornerTile, cornerTile.match_1, evalRequest.match_1, evalRequestQ, requestOfQuery, requestOfQuery.match_1, rotorAdapterQ, rotorOfTile, rotorOfTile.match_1, tileFrom, underlyingEvents, underlyingEvents._f, underlyingEvents.match_1, underlyingOf, visAdapterQ, visited2Q]; pipeline-stage hits: #[]
== translation/read leaf chainUnderlyingEvents: project constants reached in data positions (68): #[Event.casesOn, Event.input, Event.query, Event.rec, ObservableState.N, ObservableState.mk, ObservableState.proj_8, OracleAnswer.rotor, OracleAnswer.vis, OracleRequest.casesOn, OracleRequest.rec, OracleRequest.rotor, OracleRequest.vis, Query.casesOn, Query.rec, Query.rotor, Query.vis, StoredArcState.N, StoredArcState.c0, StoredArcState.c1, StoredArcState.erase, StoredArcState.materialRotor, StoredArcState.materialRotor1, StoredArcState.materialRotor2, StoredArcState.proj_1, StoredArcState.proj_5, StoredArcState.proj_8, StoredArcState.proj_9, StoredArcState.recoverTile, StoredArcState.rotorLookup2, StoredArcState.π, TurmiteLean.Corner.casesOn, TurmiteLean.Corner.rec, TurmiteLean.Rotor.casesOn, TurmiteLean.Rotor.left, TurmiteLean.Rotor.rec, TurmiteLean.Rotor.right, TurmiteLean.Tile.casesOn, TurmiteLean.Tile.neSw, TurmiteLean.Tile.nwSe, TurmiteLean.Tile.rec, TurmiteLean.Tile.switchRotor, TurmiteLean.instReprRotor.repr.match_1, TurmiteLean.oddColour, chainTranslateEvents, chainTranslateEvents._f, chainTranslateEvents.match_1, chainUnderlyingEvents, cornerTile, cornerTile.match_1, evalRequest.match_1, evalRequestQ, requestOfQuery, requestOfQuery.match_1, rotorAdapter, rotorAdapterQ, rotorOfTile, rotorOfTile.match_1, tileFrom, underlyingEvents, underlyingEvents._f, underlyingEvents.match_1, underlyingOf, visAdapter, visAdapterQ, visited2, visited2Q, visitedLookup]; pipeline-stage hits: #[]
== translation/read leaf chainUnderlyingSegments: project constants reached in data positions (71): #[Event.casesOn, Event.input, Event.query, Event.rec, ObservableState.N, ObservableState.mk, ObservableState.proj_8, OracleAnswer.rotor, OracleAnswer.vis, OracleRequest.casesOn, OracleRequest.rec, OracleRequest.rotor, OracleRequest.vis, Query.casesOn, Query.rec, Query.rotor, Query.vis, StoredArcState.N, StoredArcState.c0, StoredArcState.c1, StoredArcState.erase, StoredArcState.materialRotor, StoredArcState.materialRotor1, StoredArcState.materialRotor2, StoredArcState.proj_1, StoredArcState.proj_5, StoredArcState.proj_8, StoredArcState.proj_9, StoredArcState.recoverTile, StoredArcState.rotorLookup2, StoredArcState.π, TurmiteLean.Corner.casesOn, TurmiteLean.Corner.rec, TurmiteLean.Rotor.casesOn, TurmiteLean.Rotor.left, TurmiteLean.Rotor.rec, TurmiteLean.Rotor.right, TurmiteLean.Tile.casesOn, TurmiteLean.Tile.neSw, TurmiteLean.Tile.nwSe, TurmiteLean.Tile.rec, TurmiteLean.Tile.switchRotor, TurmiteLean.instReprRotor.repr.match_1, TurmiteLean.oddColour, chainTranslateEvents, chainTranslateEvents._f, chainTranslateEvents.match_1, chainUnderlyingEvents, chainUnderlyingSegments, chainUnderlyingSegments._f, chainUnderlyingSegments.match_1, cornerTile, cornerTile.match_1, evalRequest.match_1, evalRequestQ, requestOfQuery, requestOfQuery.match_1, rotorAdapter, rotorAdapterQ, rotorOfTile, rotorOfTile.match_1, tileFrom, underlyingEvents, underlyingEvents._f, underlyingEvents.match_1, underlyingOf, visAdapter, visAdapterQ, visited2, visited2Q, visitedLookup]; pipeline-stage hits: #[]
== translation/read leaf StageOutcome.footprint: project constants reached in data positions (54): #[Capture10.c8, Capture10.events, Capture10.out10, Capture10.proj_0, Capture10.proj_1, Capture10.proj_2, Capture10.run9, Capture11.c10, Capture11.events, Capture11.prepEvents11, Capture11.proj_0, Capture11.proj_2, Capture6.events, Capture6.node6, Capture6.proj_0, Capture7.c6, Capture7.events, Capture7.prepEvents7, Capture7.proj_0, Capture7.proj_2, Capture8.c7, Capture8.events, Capture8.proj_0, Capture8.proj_1, Capture8.run7, CompResult.proj_2, CompResult.transcript, Event.query, Node10Output.casesOn, Node10Output.prep.match_1, Node10Output.rec, Node10Output.transcript, Node11Result.casesOn, Node11Result.events, Node11Result.prep.match_1, Node11Result.rec, Node7Result.casesOn, Node7Result.events, Node7Result.events.match_1, Node7Result.rec, Node9Output.casesOn, Node9Output.rec, Node9Output.receipts, Node9Output.src.match_1, Node9Output.transcript, SiteReceipt.combined, SiteReceipt.combined._f, SiteReceipt.combined.match_1, SiteReceipt.proj_3, SiteReceipt.result, StageOutcome.casesOn, StageOutcome.footprint, StageOutcome.footprint.match_1, StageOutcome.rec]; pipeline-stage hits: #[]
== translation/read leaf StageOutcome.forget: project constants reached in data positions (14): #[StageOutcome.casesOn, StageOutcome.completed, StageOutcome.footprint.match_1, StageOutcome.forget, StageOutcome.mismatch11, StageOutcome.mismatch5, StageOutcome.mismatch7, StageOutcome.mismatch9, StageOutcome.mismatchW11, StageOutcome.mismatchW7, StageOutcome.rec, StageOutcome.stopped11, StageOutcome.stopped7, StageOutcome.stopped8]; pipeline-stage hits: #[]
AUDIT PASS: 38 definitions; no pipeline-stage constant in a data position of any projection (runCaptured excepted, which evaluates the stage once per packet); tier-2 hits only where documented (runCaptured; CapturedTrace.stageBound through StageOutcome.reviewedBound).
```

</details>

## 4. Correspondence with the original pure-function model

**Erasure.** `CapturedTrace.erase : CapturedTrace h → PacketTrace h` keeps every hand-off, packet, produced hand-off and unconsumed suffix and builds the reviewed transition equations from the stored ones: `stop h pk out hout hn rest ↦ PacketTrace.stop h pk ((Handoff.next_eq_of_captured hout).trans hn) rest`, `step h pk out hout h' hs t ↦ PacketTrace.step h pk h' ((Handoff.next_eq_of_captured hout).trans hs) t.erase`. It transports proofs only; no stage is evaluated (the audit: data-level leaves `PacketTrace.nil`/`stop`/`step` and nothing else). **`erase_runCaptured`**: `(runCaptured h pks).erase = runPackets h pks`, for every hand-off and every finite packet list (induction on the list with the hand-off generalised; the stored proofs are irrelevant).

**Agreement, for every captured trace `t`** (statements `t.P = t.erase.P`):

* attempted and advance counts, stopping and unconsumed suffixes: `CapturedTrace.attempted_erase`, `CapturedTrace.advances_erase`, `CapturedTrace.stopped_erase`, `CapturedTrace.unconsumed_erase`;
* produced hand-offs, records, presentations and the final hand-off: `CapturedTrace.handoffs_erase`, `CapturedTrace.records_erase`, `CapturedTrace.produced_erase` (record and presentation pairs), `CapturedTrace.presentations_erase`, `CapturedTrace.lastHandoff_erase`, `CapturedTrace.final_erase`, `CapturedTrace.reached_erase`, `CapturedTrace.reached_eq_erase`, `CapturedTrace.stages_erase`, `CapturedTrace.failedAt_erase`, `CapturedTrace.erase_nil`;
* **every captured stage outcome and its provenance**: `CapturedTrace.receipts_stages` (the receipts' stages are the stages), `CapturedTrace.receipts_eq_stages` (`t.receipts = t.erase.stages.map (fun s => ⟨s.1, s.2, s.1.stage s.2, rfl⟩)` — every stored outcome IS the reviewed stage at the erased trace's executed stage), `CapturedTrace.receipts_provenance`, `CapturedTrace.failure_erase`, `CapturedTrace.receipts_observed_erase` (the stored outcomes' oracle-free data are the reviewed outcomes forgotten), and for runs `runCaptured_receipts` (`= (runPackets h pks).stages.map …`) and `runCaptured_receipt_getElem`;
* executed observations: `CapturedTrace.executed_erase`, `CapturedTrace.observe_erase`, with `CapturedTrace.receipts_observed`, `CapturedTrace.failure_observed`, `CapturedTrace.firstReceipt_observed`, `CapturedTrace.executed_advances`, `CapturedTrace.executed_attempted`, `CapturedTrace.executed_produced`, `CapturedTrace.executed_stopped`;
* logical and translated segments and the composed account: `CapturedTrace.footprints_erase` (logical footprints = the reviewed stages' footprints), `CapturedTrace.views_toStageView` (the captured views are the reviewed `StageView`s), `CapturedTrace.segment_eq_chainStageSegment` and `stored_segment_eq_chainStageSegment` (each captured segment is the reviewed `chainStageSegment` of its stage), `CapturedTrace.segments_erase`, `CapturedTrace.account_erase`, `CapturedTrace.account_eq_flatten_segments` (the captured account is the concatenation of the captured segments), `CapturedTrace.segment_eq_chainUnderlying` (the k-th segment is the k-th stored footprint translated through the first k produced records), `CapturedTrace.phaseSegments_flatten`, `CapturedTrace.footprintTotal_erase`, `CapturedTrace.stageBound_erase`;
* runner forms: `runCaptured_account_eq`, `runCaptured_observe_eq`, `runCaptured_executed_eq`, `runCaptured_reached_eq`, `runCaptured_handoffs_eq`, `runCaptured_records_eq`, `runCaptured_final_eq`, `runCaptured_segments_eq` (in `CapturedTransfer.lean`).

**Phase accounts.** `StageOutcome.phases` reads, from the stored captures of an outcome, the events of each reviewed phase the stage actually reached, in order — `[]` after a node-(5) mismatch; companion geometry after a node-(7) stop or context mismatch; then the node-(7) preparation, node-(7) fold, fossil geometry, visitedness, node-(11) preparation and node-(11) fold as far as the outcome got (`StageOutcome.phases_length_le`: at most seven). `StageOutcome.phases_flatten` (they concatenate to the stored footprint), `StageOutcome.phases_forget`, `StageOutcome.mem_footprint_of_phase`; for a stored outcome that decoded its packet the phases ARE the reviewed seven of its decoded inputs (`stored_phases_of_decoded`, `CapturedView.phases_of_decoded`, through the provenance and the reviewed `stageRun_completed_inv`); translated phase by phase through the chain (`CapturedTrace.phaseSegments`, `CapturedView.segment_phases`, mirroring the reviewed `chainStageSegment_phases`); every stored outcome, failed ones included, satisfies the reviewed `StageAccounting` (`CapturedTrace.receipts_accounting`).

**Retention, order, inputs, questions before failure.** `CapturedTrace.account_stop` (a stop's account is the stored failed footprint — every question asked before the failure), `CapturedTrace.account_inputs` (the account's inputs are the stored footprints' inputs, in order), `CapturedTrace.account_input_retained`, `CapturedTrace.account_query_retained` (every logical question of every stored footprint is retained in translated form), `CapturedTrace.account_input_source` (each input is one stored stage's own `PacketInputSource`), `CapturedTrace.folds_from_empty`, `CapturedTrace.mem_account_of_segment`; query order and repetitions are those of the reviewed translation (the captured segments are `chainUnderlyingEvents` of the stored footprints, so the reviewed `chainUnderlyingEvents_append` and `chainUnderlying_repeat` apply verbatim).

**One packet, two packets, every branch, the empty list.** `runCaptured_nil_spec`, `runCaptured_nil_initial` (the starting hand-off, zero attempts and advances, nothing unconsumed, no receipt, no failure, no event, the empty observation); `runCaptured_single` (one receipt storing `h.stage pk`, one attempt, the hand-offs `(h.next pk).toList`, the account the stored footprint, the observation the reviewed one); `runCaptured_two_cases` (the three branches with the stored outcomes named — `stageRun R D o ov pk1` and `stageRun H.state H.presentation H.rotor H.vis pk2`), `runCaptured_two_account` (= the reviewed `twoStagePackets` footprint), `runCaptured_two_handoffs` (the reviewed first hand-off and `secondHandoff`), `runCaptured_two_state`, `runCaptured_two_observe` (`toTwoStage` = the reviewed two-stage observation), `runCaptured_two_first`, `runCaptured_two_receipts_stopped` and `runCaptured_two_receipts_continued` (the stored outcomes ARE the reviewed two-stage outcomes, on both branches); the failure branches of §1.

**Unused tails and continuation.** `CapturedTrace.appendRest` and `runCaptured_append_of_stopped` (after a stop the run on `l₁ ++ l₂` is the run on `l₁` with `l₂` appended to the unconsumed suffix — the stored outcomes are unchanged: `CapturedTrace.appendRest_receipts`, `runCaptured_append_stopped_receipts`, `CapturedTrace.appendRest_failure`, `CapturedTrace.appendRest_account`, `CapturedTrace.appendRest_executed`, `CapturedTrace.appendRest_observe`, `CapturedTrace.appendRest_views`, `runCaptured_append_stopped_observe`, `runCaptured_suffix_not_inspected`; the unused tail's only metadata, stated separately: `CapturedTrace.appendRest_unconsumed`, `runCaptured_append_stopped_unconsumed`; `CapturedTrace.erase_appendRest`). `CapturedTrace.graft` and `runCaptured_append_of_complete` (proved directly by induction: after a prefix that did not stop, the run on `l₁ ++ l₂` is the prefix's captured trace with the captured run on `l₂` FROM THE PREFIX'S ACTUAL FINAL HAND-OFF grafted at its leaf), **`CapturedTrace.graft_receipts` and `runCaptured_append_receipts`** (the continuation retains the prefix's stored outcomes), `CapturedTrace.graft_account` and `runCaptured_account_append` (the prefix's account followed by the continuation's account translated through the prefix's records), `CapturedTrace.graft_failure`, `CapturedTrace.graft_attempted`, `CapturedTrace.graft_advances`, `CapturedTrace.graft_handoffs`, `CapturedTrace.graft_records`, `CapturedTrace.graft_stages`, `CapturedTrace.graft_final`, `CapturedTrace.graft_stopped`, `CapturedTrace.graft_unconsumed`, `CapturedTrace.graft_reached`, and `runCaptured_reached_prefix`, `runCaptured_receipts_prefix`, `runCaptured_handoffs_prefix`. No `erase_graft` is stated: `t.erase.final = t.final` holds only propositionally (`CapturedTrace.final_erase`), so commuting erasure with grafting needs a cast; the runner-level laws (proved directly) together with the projection correspondences cover what such a statement would say.

## 5. Guarantees transferred without changed semantic premises

Each corollary is about the captured runner's own projections; its reviewed source theorem is applied to the erased trace, and every premise of that theorem is DERIVED from the captured premise through the correspondence — `runCaptured_premise` (an agreement premise on the captured account is the premise on the reviewed account, via `runCaptured_account_eq`) and `runCaptured_stages_premise` (a per-stage premise at the captured run's reached hand-offs is the premise at the reviewed run's, via `runCaptured_reached_eq`). No equality or transport premise is assumed. `StageSoundAt`, `StageCompleteAt` and `HandoffAtReturn` are the reviewed predicates, unchanged, at the original σ₀ and the absolute indices i + 2k.

* **Lawful original-domain access and answer provenance**: `runCaptured_account_lawful`, `runCaptured_account_agrees_self`, `CapturedTrace.account_agrees_self` (from `PacketTrace.account_agrees_self`), `CapturedTrace.segment_agrees_self`.
* **The nested-call evaluator**: `CapturedTrace.segment_eq_eval` and `CapturedTrace.account_queries_eq_eval` — the questions of each captured segment are the reviewed `chainEvalRequests` transcript on the requests of the STORED footprint's logical questions (the reviewed `chainUnderlyingEvents_eq_eval`, its provenance premise derived by `stored_footprint_agrees_chain` from the stored provenance and the transferred `CapturedTrace.views_spec`); `runCaptured_account_queries_eq_eval_reviewed` is the reviewed statement for the captured runner.
* **Footprint determinism from agreement on the first execution's account**: `runCaptured_det` — premise `∀ q, Event.query q ∈ (runCaptured (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂` (on the FIRST execution's CAPTURED account), conclusion `(runCaptured (Handoff.initial R D o₂ ov₂) pks).observe = (runCaptured (Handoff.initial R D o ov) pks).observe` (through `runPackets_det`). Corollaries: `runCaptured_det_account`, `runCaptured_det_executed`, `runCaptured_det_receipts` (the stored outcomes' oracle-free data, stage by stage, failures included), `runCaptured_det_failure`, `runCaptured_det_advances`, `runCaptured_det_attempted`, `runCaptured_det_stopped`, `runCaptured_det_produced`, `runCaptured_det_records`, `runCaptured_det_unconsumed`, `runCaptured_det_views` (view data), `runCaptured_det_segments`, and `runCaptured_stage_det_chain` (for every captured view of the first execution, the second has the view at the same index, chain and packet at the terminal hand-off of the same chain over its own oracles, with equal oracle-free stored data — `stored_observed_eq_of_chain` — and equal translated stored footprints).
* **Independently decoded input transport**: `runCaptured_stage_det_inputs` (in the reviewed chain coordinates, through `runPackets_stage_det_inputs`: when the first execution's k-th stage decodes `s`, the second's decodes `s.transportAlong (chainRotor R o₂ v.chain) (chainVis R ov₂ v.chain) hu'`, with `hu'` derived, and the second execution's captured view sits at that hand-off) and `runCaptured_stored_det_inputs` (the same for the STORED decoded inputs, stated as an equation of dependent pairs (hand-off, `outcome.decoded`) — the only cast-free way to compare decoded values typed at propositionally equal hand-offs; through `stored_decoded_eq`).
* **Observable data versus closures**: `runCaptured_det_closures` — under the same premise, if the original rotor oracles differ at a cell outside the material of R and of every produced record, the two captured executions have equal observations and DIFFERENT final hand-offs; equality of observable data is not equality of retained oracle closures (`runPackets_det_closures`).
* **Successful-prefix actual-history soundness**: `runCaptured_sound` with exactly the reviewed premise shape — `RealisesArcs R₀ σ₀ i`, `hb : BlockAligned σ₀`, `i % 2 = 1`, `ReflInvariant σ₀`, `PresentsOld R₀ D`, `RotorOracleCorrect σ₀ hb i R₀ o`, `VisOracleCorrect σ₀ hb i R₀.erase ov` and `∀ k (hk : k < pks.length) h, (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h → StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)` — concluding `HandoffAtReturn σ₀ hb (i + 2 * k)` at every reached hand-off, `HandoffAtReturn σ₀ hb (i + 2 * (k + 1))` at every produced hand-off, `RealisesArcs` of every produced record, `ChainRealises σ₀ i R₀` of every produced prefix and `HandoffAtReturn σ₀ hb (i + 2 * advances)` at the final hand-off — all about `runCaptured`'s projections (through `runPackets_sound`); `runCaptured_final_sound`, `runCaptured_sound_prefix` (a later failed stage does not affect the earlier prefix, with the captured prefix law), `runCaptured_logical_timestamps` (every question of the stored footprint of the view at index k carries the T_{i+2k} answer), `runCaptured_segment_timestamps`, `runCaptured_account_timestamps` (on the captured segments).
* **Conditional completion at i + 2n**: `runCaptured_complete` with exactly the reviewed `StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)` premise at the captured run's reached hand-offs, concluding `stopped = false`, `advances = attempted = pks.length`, `unconsumed = []`, `records.length = pks.length`, the final record realising T_{i+2·pks.length}, `HandoffAtReturn` there, `final.state = chainRecord R₀ records` and `ChainRealises σ₀ i R₀ records` (through `runPackets_complete`); `runCaptured_complete_receipts` (one stored outcome per packet, each completed and assembled), `runCaptured_complete_stages`, `runCaptured_complete_nil` (n = 0).
* **The bound's limitation, kept**: `CapturedTrace.account_length_le_footprintTotal`, `CapturedTrace.footprintTotal_le_stageBound`, `CapturedTrace.account_length_le_stageBound`, `CapturedTrace.footprintTotal_eq_sum`, `CapturedTrace.stageBound_eq_sum`, and `StageOutcome.reviewedBound_of_undecoded` — a stage that has not decoded its packet contributes its actual (stored) footprint length; this is not an a-priori budget bound and no budget is generated.

## 6. Remaining limitations

* **No executable extraction, no evaluation counts, no runtime costs.** The audit concerns the kernel terms of the definitions; it does not establish how many times compiled code evaluates anything, nor any cost. The runner and the reviewed stage are noncomputable.
* **What the stored outcomes still depend on.** Each stored outcome is the value of the reviewed `stageRun` at the hand-off actually reached — computed by the runner, then only read by the projections; when the account and segments are formed, the reviewed translation evaluates the retained oracle closures of the hand-offs (the nested adapters) at the questions it translates, exactly as in the reviewed layer. The views' and segments' lawfulness arguments come from the stored provenance (a proof).
* **The bound** `CapturedTrace.stageBound` evaluates the reviewed `StageInputs.bound` formula, which regenerates the stage's domains from the stored decoded inputs (§3); only `CapturedTrace.footprintTotal` is a pure read. The limitation of the existing bound is kept exactly; no a-priori bound for partial stages exists or was invented.
* **Dependent-type limits of the statements.** Decoded inputs of two executions live at propositionally equal but distinct hand-off types; input transport is stated in the reviewed chain coordinates or as an equation of dependent pairs (`runCaptured_stored_det_inputs`), never with casts. No `erase_graft` is stated (§4).
* **Not begun, by instruction**: packet-existence proofs, automatic budgets, infinite iteration, joint caches or vectors, executable extraction, residual elimination, Addendum 4.

## 7. Edits to existing files

* `TurmiteLean/Parity/All.lean`: three imports appended at the end (`CapturedIteration`, `CapturedProjections`, `CapturedTransfer`).
* `scripts/verify_parity.sh`: the milestone name `m6-captured-outcomes` in the header; `docs/m6_packet_iteration_evidence` protected in the header's archive list and in the `historical` list (now 38 entries, the new one last); the three modules in the compile loop before `All`. `scripts/parity/TheoremStatements.lean` was regenerated by the verifier (+264 `#check` lines, no other change).
* **Comment-only corrections** (item 5): `TurmiteLean/Parity/PacketIteration.lean` (30 lines added, 14 removed) and `TurmiteLean/Parity/IterationAccounting.lean` (19 added, 9 removed) — the header passages, the `PacketTrace` docstring and the docstrings of `PacketTrace.accountL`, `PacketTrace.account_stop`, `PacketTrace.executed`, `runPackets_append_of_complete`, `PacketTrace.segment_eq_stage` and `PacketTrace.account_graft` that described the trace as retaining stage results, the segment as a "captured" footprint, or a pure-function law as "not running" the prefix "again"; a labelled review-correction paragraph and a pointer to the new modules in both headers. "Captured results" in the observation docstrings (the `Capture*` fields) is kept and clarified. Mechanical check: with all comments stripped and whitespace normalised, both files are identical to their 14caaf7 versions (43,761 and 21,402 characters); both compile with no output; the inclusion check proves every statement unchanged. The changed lines (`git diff -U0 -- <the two files> | grep -E '^[+-]' | grep -vE '^(\+\+\+|---)'`, 72 lines, every one inside a `/-! … -/` or `/-- … -/` comment):

<details><summary>The comment diff</summary>

```text
-  chain and is the hand-off reached after k advances (`PacketTrace.views_spec`), so the segment is the ACTUAL
-  stage's captured footprint translated through the chain of preceding records (`PacketTrace.segment_eq_stage`);
-  for a run its packet is the k-th packet (`runPackets_views_packet`). Nothing is run again to build it.
+  chain and is the hand-off reached after k advances (`PacketTrace.views_spec`), so the segment equals the
+  footprint of the stage at the hand-off actually reached, translated through the chain of preceding records
+  (`PacketTrace.segment_eq_stage`); for a run its packet is the k-th packet (`runPackets_views_packet`). The
+  segment is DEFINED by `chainStageSegment`, which evaluates `stageRun` at the chain's terminal record and oracles:
+  no stage outcome is stored or read (see the review correction below).
-  prefix's chain of records — the prefix is not run again.
+  prefix's chain of records — an equation between pure-function values.
-  failed ones included, satisfies the reviewed `StageAccounting` (`PacketTrace.views_accounting`), and a stop keeps
-  the failed stage's whole footprint (`PacketTrace.account_stop`); query order
+  failed ones included, satisfies the reviewed `StageAccounting` (`PacketTrace.views_accounting`), and the account of
+  a stop is the failed stage's whole footprint (`PacketTrace.account_stop`); query order
+
+**Review correction (2026-11-01).** The value-producing definitions of this module evaluate the reviewed stage
+again: `PacketTrace.segments` through `chainStageSegment` (which calls `stageRun`), `PacketTrace.footprintTotal`
+and `PacketTrace.stageBound` through `h.stage pk`. The theorems about them are theorems about these pure functions;
+the earlier wording that the segment is a "captured" footprint and that "nothing is run again" is withdrawn. The
+segments, phase accounts and bounds read from stored outcomes are in `CapturedProjections.lean`, with their
+correspondence to this module's definitions.
-/-- **The segment of a view is the ACTUAL stage's captured footprint translated through the chain of the records
-produced before it** (that chain is the first `index` produced records), from the starting record and oracles. -/
+/-- **The segment of a view is the footprint of the stage at the view's hand-off — evaluated by `Handoff.stage`, not
+stored — translated through the chain of the records produced before it** (that chain is the first `index`
+produced records), from the starting record and oracles. -/
-`chainUnderlyingEvents`. The prefix is not run again. -/
+`chainUnderlyingEvents` (an equation between pure-function values). -/
-whose assembly is not `assembled` (`Handoff.next_none_iff`) — retaining the failed stage and every earlier result
-(`PacketTrace`). The operational definitions take no start σ₀, no actual history, no semantic correctness
-certificate and no supplied-input callback: their only inputs are a hand-off and a list of packets.
+whose assembly is not `assembled` (`Handoff.next_none_iff`) — recording the failed stage's hand-off and packet and
+every earlier hand-off, packet and transition equation (`PacketTrace`; no `StageOutcome` value is stored, see the
+review correction below). The operational definitions take no start σ₀, no actual history, no semantic
+correctness certificate and no supplied-input callback: their only inputs are a hand-off and a list of packets.
-  single-level `underlyingEvents` through the produced hand-off's adapters. Its segment form, laws, provenance and
-  bounds are in `IterationAccounting.lean`.
+  single-level `underlyingEvents` through the produced hand-off's adapters; each footprint is evaluated as
+  `(h.stage pk).footprint` from the stage's hand-off and packet. Its segment form, laws, provenance and bounds are
+  in `IterationAccounting.lean`.
-  type. Its determinism is in `IterationDeterminism.lean`.
+  type. Each forgotten outcome is `(h.stage pk).forget`, evaluated from the stage's hand-off and packet; "captured
+  results" are the `Capture*` fields of that outcome. Its determinism is in `IterationDeterminism.lean`.
-  grafted at its leaf; the prefix is not run again, and the projections add up (`PacketTrace.graft_attempted`,
+  grafted at its leaf — an equation between pure-function values, which by itself establishes nothing about what
+  an evaluation computes — and the projections add up (`PacketTrace.graft_attempted`,
+
+**Review correction (2026-11-01).** `PacketTrace` stores hand-offs, packets and transition equations, but no
+`StageOutcome` value: `PacketTrace.accountL` and `PacketTrace.executed` evaluate `h.stage pk` again for every
+stage, and the theorems about them are theorems about these pure functions. The refinement that stores the outcome
+of every attempted stage, with its provenance equation, and reads the observation and the accounting from the
+stored outcomes is in `CapturedIteration.lean`, `CapturedProjections.lean` and `CapturedTransfer.lean`.
-its reviewed hand-off is retained) and the iteration continues from `h'`. Every earlier stage is retained by the
-enclosing `step`s; the failed stage is `h.stage pk` of the `stop`. -/
+its reviewed hand-off is retained) and the iteration continues from `h'`. Every earlier stage's hand-off and packet
+are retained by the enclosing `step`s. No stage outcome is stored: the failed stage's outcome is `h.stage pk`,
+evaluated again from the `stop`'s hand-off and packet (the refinement that stores it is `CapturedTrace`). -/
-no event. -/
+no event. Each footprint is evaluated as `(h.stage pk).footprint` (the stored-outcome form is
+`CapturedTrace.accountL`). -/
-/-- A stop retains the failed stage's whole footprint — every question asked before the failure. -/
+/-- The account of a stop IS the failed stage's whole footprint — every question asked before the failure —
+evaluated as `(h.stage pk).footprint`; no outcome is stored in the trace (see `CapturedTrace.account_stop`). -/
-/-- The executed stages of a trace: every outcome forgotten, every produced record and presentation kept. -/
+/-- The executed stages of a trace: every outcome forgotten, every produced record and presentation kept. Each
+outcome is `h.stage pk`, evaluated again (the stored-outcome form is `CapturedTrace.executed`). -/
-run on `l₂` FROM THE PREFIX'S FINAL HAND-OFF grafted at its leaf. The prefix is not run again: its final hand-off,
-with its retained nested oracles, is where the continuation starts. -/
+run on `l₂` FROM THE PREFIX'S FINAL HAND-OFF grafted at its leaf. As an equation between pure-function values it
+says nothing about evaluation; its content is that the continuation starts at the prefix's final hand-off, with
+its retained nested oracles (the captured form, which keeps the prefix's stored outcomes, is
+`runCaptured_append_of_complete`). -/
```

</details>

* `docs/m6_packet_iteration_report.md`: §11 appended (the labelled review correction); no existing line changed.
* No other existing file was edited.

## 8. Attribution

This milestone was written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable 5.1 session; its commit ends with the trailers `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>` and `Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>`, in that order. The attribution of the previous milestone (commit `14caaf7`) is already accurate; there is no discrepancy to record.

## 9. Assumptions by theorem

| Statement | Hypotheses | Notes |
|---|---|---|
| every definition (`CapturedTrace`, `runCaptured`, `StageReceipt`, `CapturedView`, `StageOutcome.payload`, `StageOutcome.phases`, `ExecutedStages.stageList`, the `CapturedTrace.*` and `CapturedView.*` projections, `CapturedTrace.erase`, `appendRest`, `graft`) | — | no σ₀, history, certificate or callback; the runner's only inputs are a hand-off and a packet list |
| `Handoff.next_eq_of_captured` | a provenance equation | proof transport |
| `StageOutcome.handoffResult_none_iff`, `CapturedTrace.stop_cases`, `CapturedTrace.step_fields` | an outcome (whose `handoffResult` is `none` / `some h'`) | structural |
| unfolding and branch lemmas (`runCaptured_cons_*`), counts, erasure correspondences, receipts, chain law, tails and graft laws of `CapturedIteration.lean` | none beyond their statements (a branch hypothesis; a prefix that did not stop for the graft laws) | operational |
| projection theorems of `CapturedProjections.lean` | none beyond their statements (`stored_phases_of_decoded`, `CapturedView.phases_of_decoded`, `CapturedView.segment_phases`: a decoded stored stage; `CapturedTrace.graft_account`: a prefix that did not stop; `runCaptured_two_receipts_*`: the branch of `twoStagePackets`) | lawfulness and provenance from the stored equations |
| `CapturedTrace.account_agrees_self`, `CapturedTrace.segment_eq_eval`, `CapturedTrace.account_queries_eq_eval` | none | provenance derived |
| `runCaptured_det` and corollaries (`_account`, `_executed`, `_receipts`, `_failure`, `_advances`, `_attempted`, `_stopped`, `_produced`, `_records`, `_unconsumed`, `_views`, `_segments`) | agreement of the second original pair with every question of the FIRST execution's CAPTURED account | no equal intermediate records or oracle functions, decoded inputs, `hin` analogue or unqueried cells |
| `runCaptured_stage_det_chain` | as above; a captured view of the first execution | |
| `runCaptured_stage_det_inputs` | as above; the first execution's k-th stage decodes `s` (chain coordinates) | |
| `runCaptured_stored_det_inputs` | as above; the stored (hand-off, decoded) pair of the view is (chain hand-off, `some s`) | |
| `runCaptured_det_closures` | as above; the original rotor oracles differ at a cell outside the material of R and every produced record | equal observations, different final closures |
| `runCaptured_sound`, `runCaptured_final_sound`, `runCaptured_logical_timestamps`, `runCaptured_segment_timestamps`, `runCaptured_account_timestamps` | `RealisesArcs R₀ σ₀ i`, `BlockAligned`, odd i, `ReflInvariant`, `PresentsOld R₀ D`, both oracle premises at T_i; `StageSoundAt` at every hand-off the CAPTURED run reaches (index i + 2k) | the reviewed predicates, unchanged |
| `runCaptured_sound_prefix` | the base hypotheses; `StageSoundAt` at the hand-offs the captured PREFIX reaches | nothing about later packets |
| `runCaptured_complete`, `runCaptured_complete_receipts`, `runCaptured_complete_stages` | the base hypotheses; `StageCompleteAt` at every hand-off the captured run reaches | n advances, T_{i+2n} |
| `runCaptured_complete_nil` | `RealisesArcs R₀ σ₀ i`, `BlockAligned`, odd i, `PresentsOld`, both oracle premises | n = 0 |

## 10. Verification evidence (`docs/m6_captured_outcomes_evidence/`)

* **Clock** (all from `date -u`): HEAD, branch and unfiltered tree confirmed 12:38 GMT; branch created and commission recorded verbatim 12:39; reading of the reviewed modules 12:39–12:50; a scratch prototype of the runner and its unfolding 12:50–12:52 (outside the repository); `CapturedIteration` drafted and compiled in scratch 13:04, moved and built 13:05; `CapturedProjections` 13:11–13:12 (one failing scratch round); `CapturedTransfer` 13:17–13:20 (two failing scratch rounds); indexed receipt lemmas 13:19–13:20 (scratch prototype first); dependency audit 13:22, refined 13:23; comment corrections 13:24–13:26 (rebuilt warning-free 13:26); two more correspondence lemmas 13:26; `All.lean` and `scripts/verify_parity.sh` edited 13:27; `TurmiteLean.Parity.All` built 13:27; `#check` probe of every new name 13:27; final dependency audit 13:28:56–13:29:01; archive snapshot 13:29:10; refusal rehearsal 13:29:31–13:29:41; **verifier run 13:29:50–13:31:04 GMT (PASS, the only run)**; outputs filed 13:31; inclusion checks 13:31:43; archive after-check 13:32:06; `scripts/verify.sh` on a scratch replica 13:32:15–13:33:25; evidence copies 13:33–13:34; this report 13:35–13:44.
* **Verifier** (`verify_parity_output.txt`, exit 0, no warning or error line): root library and Parity sub-root built; **118 Parity modules compiled individually** (115 + 3); **120 sources scanned**, no proof placeholder; signatures for **4,262** named declarations (3,998 before; the **264** added are exactly the three new modules' declarations; **0 prior signatures missing, 0 changed**; no statements line contains `error` or `warning`); kernel dependency audit passed for **8,009** records (7,444 before, **every prior record present**; the **565** new records use only `propext`, `Classical.choice`, `Quot.sound` — 557 all three, 4 `propext` only, 4 none; 551 are the new declarations and their generated auxiliaries, and 14 are equation lemmas of EXISTING definitions generated in `CapturedProjections.lean` by the `simp` call of `StageOutcome.phases_flatten` — `StageOutcome.footprint.eq_1` … `StageOutcome.footprint.eq_10`, `Capture7.events.eq_1`, `Capture8.events.eq_1`, `Capture10.events.eq_1`, `Capture11.events.eq_1` — new constants, not changed records); all 548 baseline signatures and 1,198 baseline kernel records preserved. `inclusion_check.py` and `inclusion_check_output.txt` hold the inclusion checks (reading repository files only).
* **Refusal rehearsal** (`refusal_rehearsal_log.txt`, 13:29:31–13:29:41, before any verification write), on a scratch replica with `lake` and `lean` shimmed to fail: all **49** refusals exit 2 with no build attempt — EVIDENCE unset; the newly protected `docs/m6_packet_iteration_evidence` as a plain path, with a trailing slash, through dot segments, as an absolute path, through a symlink alias, as a descendant through the alias and as a direct descendant; each of the 37 earlier archives; an existing directory; an existing file; a path outside `docs/`; `docs` itself — the replica's `docs` tree unchanged; the control passes the guard and is stopped by the shim (directory created in the replica only): **total 50 ok, 0 failed**; the repository's destination did not exist until the real run.
* **All thirty-eight protected archives are byte-identical**: SHA-256 of every file (**225 files**: the 219 of the 37 earlier archives and the 6 of `docs/m6_packet_iteration_evidence`) equal before and after the verifier run (`cmp` of the two lists); `git status --porcelain --` and `git diff --stat HEAD --` over the 38 archives are empty.
* **The existing `scripts/verify.sh`** on a scratch replica passes (`existing_verify_sh_output.txt`, exit 0, no warnings; **738** named project declarations, **36** files scanned, **1,552** audited declarations); its regenerated `docs/theorem_statements.txt` and `docs/kernel_axiom_audit.txt` are byte-identical to the tracked copies (`cmp`).
* **Pre-run checks**: no new declaration name contains `?` or `'`; the forbidden-term scan of the three new modules is empty; every one of the 264 new names was `#check`ed in a scratch file under `.lake/` (0 errors, 264 signatures); each new and each edited module compiles with no output under `lake env lean`; no comment line starts with a declaration keyword (word-boundary check; one header line of `CapturedIteration.lean` begins with the word "definition", which the statement generator's rule — keyword followed by whitespace — does not read as a declaration, as the exact count 4,262 confirms); the comment-only check of §7.
* **Dependency audit** (§3; `dependency_audit.lean`, `dependency_audit_output.txt`): AUDIT PASS on the final code.
* `toolchain.txt`: Lean 4.34.1 (commit 5045d0056413266e57c625dcd7c365b10e377c52), Lake 5.0.0-src+5045d00.
* Every result is a generic Lean theorem; no validation, simulation, trajectory replay, empirical witness, binary-dump inspection, statistic recomputation, benchmark, trajectory extension or token creation occurred; no `InputPacket` value is written anywhere in the new modules (the only packet-list literals are `[]`, `[pk]`, `[pk2]` and `[pk1, pk2]` over packet variables).

## 11. Development notes and design decisions

* **Build-fix rounds, reported honestly**: three failing compile rounds, all of drafts in the scratch directory (repository files were written only after a clean scratch compile, and no placeholder was used at any time — no `sorry` in any draft). `CapturedIteration`: none (the scratch prototype of the runner needed a second `split`, since the variable-pattern `match hout : h.stage pk with | out` is itself a matcher). `CapturedProjections`: one — a `rw` with the provenance against a goal already unfolded to `stageRun` in `CapturedTrace.folds_from_empty` (replaced by `congrArg StageOutcome.decoded r.provenance` and `Eq.trans`), two unused pattern variables, two goals left by `rw` in `runCaptured_two_cases` (`Handoff.initial` must be unfolded: explicit `rfl`), and a variable eliminated by `cases` in `runCaptured_two_receipts_continued`. `CapturedTransfer`: two — round 1: six determinism corollaries left with goals equal only after unfolding `Handoff.initial` in implicit indices (explicit `rfl`), and in `runCaptured_stage_det_chain` rewrites through `toStageView` projections and a root written `R o₂ ov₂` against `(Handoff.initial R D o₂ ov₂).state` (equations restated with exact types); round 2: one more `rfl`, an unused implicit `hb` in `runCaptured_stages_premise` (removed), and a `rw` pattern mismatch in `runCaptured_segment_timestamps` (an exact-typed equation, then `rw [← e]` in the goal). Later additions (indexed receipt lemmas, `runCaptured_append_receipts`, `CapturedTrace.receipts_observed_erase`, `CapturedTrace.presentations_erase`) compiled first time. The verifier ran once and passed. The inclusion-check script failed once on its own regular expression (kernel record names with a prime, e.g. the existing `CompResult.ext'`), was corrected and rerun; the audit script was run three times (initial, refined output, final).
* **The stored outcome is a constructor field, the provenance a Prop field**, so every captured trace — not only runner outputs — carries outcomes equal to the reviewed stage at their hand-offs; the runner binds the outcome once with `match hout : h.stage pk with | out`.
* **Receipts** (`StageReceipt`) realise the brief's `outcomes`/`firstOutcome`: each carries the hand-off, the packet, the stored outcome and its provenance; their oracle-free data are a dependent pair (`StageReceipt.observed`), which is what determinism can compare.
* **Views carry the stored outcome** (`CapturedView`, indexed by the root record, with the lawfulness of the stored footprint at the chain's terminal record), so the captured segments are literally the reviewed `chainUnderlyingEvents` of the stored footprints over the views — the reviewed `PacketTrace.segments` with `chainStageSegment` replaced by the stored footprint. The brief's alternative (a root-recursive `segmentsL` of lawful subtypes) was considered and not used; the correspondence is then `CapturedTrace.views_toStageView` with `stored_segment_eq_chainStageSegment`.
* **Phase accounts at the value level** (`StageOutcome.phases`), read from the capture fields, because the commission lists phase accounts among the constructions from stored outcomes; their identity with the reviewed seven phases is a theorem (`stored_phases_of_decoded`).
* **The bound** is kept, with the exception of §3 recorded rather than hidden; `CapturedTrace.footprintTotal` is the pure captured bound.
* **No `erase_graft`** (it needs a cast along `CapturedTrace.final_erase`); the graft law is proved directly for the captured runner.
* **Scope**: the correction only — stopped there. Not begun, by instruction: packet-existence proofs, automatic budgets, infinite iteration, joint caches or vectors, executable extraction, residual elimination, Addendum 4.

## 12. Citation check

By script (a scratch `citation_check.py`, outside the repository) over the 666 distinct backticked tokens of this report and of the appended §11 of `m6_packet_iteration_report.md`, code blocks excluded: every backticked bare identifier that names a project declaration resolves to a declaration of the regenerated statements file or of `docs/theorem_statements.txt`, or to a constructor or field of a project type (the first run flagged the short forms `graft_attempted` … `graft_reached`, now written in full, and `stageRunInputs`, now annotated as named in the brief's pattern but absent from the project). The 160 remaining backticked bare identifiers are: core-library and meta-programming names (33, e.g. `List.map`, `Sigma.mk`, `Eq.ndrec`, `Meta.transform`, `Expr.getUsedConstants`, `propext`, `Classical.choice`, `Quot.sound`); constructors and recursors generated for project types (7: `CapturedView.mk`, `StageReceipt.mk`, `PacketObservation.mk`, `StageView.mk`, `StageOutcome.casesOn`, `StageOutcome.rec`, `TargetOutput.rec`); file names and the extension `.lean` (16); field accesses on variables (12, e.g. `out.footprint`, `r.start.observed`); short forms of declarations cited in full elsewhere, structure fields, constructor names, variables, tactics and the words `error`, `warning` and `sorry` of the checks (71), including the brief's names deliberately not used — `outcomes`, `firstOutcome`, `segmentsL`, `erase_graft` — `stageRunInputs`, and the two short forms quoted in this paragraph; suffix forms of listed families (14, e.g. `_account`, `_unsafe_rec`); module and directory names (7).
