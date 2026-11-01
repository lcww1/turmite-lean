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
