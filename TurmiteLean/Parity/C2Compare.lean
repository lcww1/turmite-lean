import TurmiteLean.Parity.C2Core
import TurmiteLean.Parity.Observation
import TurmiteLean.Parity.BlankReplayObservation

/-!
# The C2 comparison, part 3: the public wrapper over a captured observation and the fossil pipeline

Items 3 and 4 of the m6-c2-comparison commission.

`C2Outcome` keeps incomplete inputs distinct from rejection. Four constructors are INCOMPLETE and carry their captured
evidence: `observationIncomplete` (the observation itself is exhausted: an explicit incomplete INPUT, not a failed
comparison, and no geometry is run), and the three failure branches of the reviewed fossil pipeline,
`firstIncomplete`, `secondIncomplete` and `fossilsIncomplete`, each with exactly the pipeline's partial traces, lap
table, sites and receipts (the reviewed `tableFossilPipeline_*Incomplete_spec` theorems describe that evidence). Two
constructors are DEFINITIVE, `accepted` and `rejected`, each with the source geometry (both traces, the computed lap
table, the sites, the receipts and the generated Π list) and the comparison evidence `C2Evidence` (the four verdicts
and the ordered read account), which identifies the finite checks performed.

`c2Compare R obs F fuel` matches the captured observation first (exhausted: `observationIncomplete`, nothing else
runs); it then runs the reviewed `tableFossilPipeline` on the candidate's finite symbol table with the public fuel and
propagates its failure branches verbatim; only complete geometry reaches the finite core, which is instantiated on
the record's own reads `c2ReadsOf R` (never on a supplied read shape) with the observation's CAPTURED rotor values.
Its inputs are the record, the captured observation, a symbol table and the public fuel: no oracle, index,
certificate, history, period, proof, candidate time or crossing-parity row. `c2Observe` composes it with the reviewed
observer `observation`, the only consumer of the two oracles.

Proved here: the six branch equations; the outcome's observation and transcript are the captured ones
(`c2Compare_observation`, `c2Compare_transcript`, `c2Observe_transcript`), so the comparison adds no external
question and regenerates no transcript; incomplete outcomes carry no comparison read (`c2Compare_reads_of_incomplete`);
incompleteness and definiteness exactly (`c2Compare_incomplete_iff`, `c2Compare_definitive_iff`), exclusivity and the
outcome specs; sufficient geometry fuel and stability from the reviewed pipeline theorems (`c2Compare_exists_fuel`,
`c2Compare_stable`, `c2Compare_eventually_stable`; no hidden budget, and an exhausted observation is definitive at no
fuel); and footprint determinism derived from agreement on the observer's first external transcript, in the
commission's order (`c2Observe_det_chain`): equal observations, then the equal explorations they carry and the equal
generated candidate data, then equal geometry, then equal comparisons.

Scope. The adopted M2 construction is continued within its recorded scope. M1 is used only in its established sense
of individual pointwise stored-field or domain reads: the decisions `R.F0 x`, `R.F1 x` and `R.erase.PiDom x`, and the
guarded read `R.π ⟨x, h⟩` inside that domain, all inside `c2ReadsOf`. This remains a mathematical operational model
until U1 is resolved: the public R-dependent wrapper is not claimed executable merely because its list processing is
computable. Everything is symbolic: no trajectory or concrete candidate is evaluated, and no synthetic witness, Golly
run, extraction or validation rerun is involved. The comparison adds no external question and regenerates no
transcript. The correctness theorems are conditional on input authenticity; the checker is not an authenticity test
for arbitrary R. Not done here: no fold of the checker over the candidate population, no candidate labels, no Λ, no
procedure P, no achievement (c), no determination or non-determination claim on R, no parity recovery, no residual
elimination, no Addendum 4, no `arcsAtt` integration and no complete stored-record construction.
-/

namespace TurmiteLean.Parity

/-! ## The outcome and the wrapper -/

/-- **The comparison outcome.** Incomplete inputs stay explicit and carry their captured evidence; a definitive outcome
carries the source geometry and the comparison evidence. -/
inductive C2Outcome where
  /-- The captured observation is exhausted: an incomplete input; no geometry is computed and nothing is compared. -/
  | observationIncomplete (obs : Observation) (F : SymbolTable)
  /-- The first origin trace did not close: its partial trace is retained; nothing is compared. -/
  | firstIncomplete (obs : Observation) (F : SymbolTable) (trace₁ : ReplayResult)
  /-- The second origin trace did not close: both traces and the lap table are retained; nothing is compared. -/
  | secondIncomplete (obs : Observation) (F : SymbolTable) (trace₁ : ReplayResult) (next : SymbolTable)
      (trace₂ : ReplayResult)
  /-- Some fossil receipt is open: everything computed is retained, no Π list is formed; nothing is compared. -/
  | fossilsIncomplete (obs : Observation) (F : SymbolTable) (trace₁ : ReplayResult) (next : SymbolTable)
      (trace₂ : ReplayResult) (sites : List (Cell × Side)) (receipts : List TableSiteReceipt)
  /-- Complete geometry, compared and accepted. -/
  | accepted (obs : Observation) (F : SymbolTable) (trace₁ : ReplayResult) (next : SymbolTable)
      (trace₂ : ReplayResult) (sites : List (Cell × Side)) (receipts : List TableSiteReceipt) (pi : List Cell)
      (evidence : C2Evidence)
  /-- Complete geometry, compared and rejected. -/
  | rejected (obs : Observation) (F : SymbolTable) (trace₁ : ReplayResult) (next : SymbolTable)
      (trace₂ : ReplayResult) (sites : List (Cell × Side)) (receipts : List TableSiteReceipt) (pi : List Cell)
      (evidence : C2Evidence)

/-- The captured observation, in every outcome. -/
def C2Outcome.observation : C2Outcome → Observation
  | .observationIncomplete obs _ => obs
  | .firstIncomplete obs _ _ => obs
  | .secondIncomplete obs _ _ _ _ => obs
  | .fossilsIncomplete obs _ _ _ _ _ _ => obs
  | .accepted obs _ _ _ _ _ _ _ _ => obs
  | .rejected obs _ _ _ _ _ _ _ _ => obs

/-- The stored-record reads performed: none in an incomplete outcome, the evidence's account otherwise. -/
def C2Outcome.reads : C2Outcome → List C2Read
  | .observationIncomplete _ _ => []
  | .firstIncomplete _ _ _ => []
  | .secondIncomplete _ _ _ _ _ => []
  | .fossilsIncomplete _ _ _ _ _ _ _ => []
  | .accepted _ _ _ _ _ _ _ _ ev => ev.reads
  | .rejected _ _ _ _ _ _ _ _ ev => ev.reads

/-- The external transcript of an outcome: the captured observation's own, projected, never regenerated. -/
def C2Outcome.transcript (out : C2Outcome) : List Query := out.observation.transcript

/-- An incomplete outcome: nothing was compared. -/
def C2Outcome.IsIncomplete : C2Outcome → Prop
  | .observationIncomplete _ _ => True
  | .firstIncomplete _ _ _ => True
  | .secondIncomplete _ _ _ _ _ => True
  | .fossilsIncomplete _ _ _ _ _ _ _ => True
  | .accepted _ _ _ _ _ _ _ _ _ => False
  | .rejected _ _ _ _ _ _ _ _ _ => False

/-- A compared-and-accepted outcome. -/
def C2Outcome.IsAccepted : C2Outcome → Prop
  | .accepted _ _ _ _ _ _ _ _ _ => True
  | .observationIncomplete _ _ => False
  | .firstIncomplete _ _ _ => False
  | .secondIncomplete _ _ _ _ _ => False
  | .fossilsIncomplete _ _ _ _ _ _ _ => False
  | .rejected _ _ _ _ _ _ _ _ _ => False

/-- A compared-and-rejected outcome. -/
def C2Outcome.IsRejected : C2Outcome → Prop
  | .rejected _ _ _ _ _ _ _ _ _ => True
  | .observationIncomplete _ _ => False
  | .firstIncomplete _ _ _ => False
  | .secondIncomplete _ _ _ _ _ => False
  | .fossilsIncomplete _ _ _ _ _ _ _ => False
  | .accepted _ _ _ _ _ _ _ _ _ => False

/-- **The public wrapper.** The captured observation first: an exhausted observation is an incomplete INPUT and runs no
geometry. Then the reviewed fossil pipeline on the candidate's finite symbols with the public fuel, its failure
branches propagated with their evidence. Only complete geometry is compared, through the finite core instantiated on
the record's own reads `c2ReadsOf R` and the observation's captured rotor values. -/
noncomputable def c2Compare (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) : C2Outcome :=
  match obs with
  | .exhausted _ => .observationIncomplete obs F
  | .completed _ rotors _ =>
    match tableFossilPipeline F fuel with
    | .firstIncomplete r₁ => .firstIncomplete obs F r₁
    | .secondIncomplete r₁ F₁ r₂ => .secondIncomplete obs F r₁ F₁ r₂
    | .fossilsIncomplete r₁ F₁ r₂ sites rs => .fossilsIncomplete obs F r₁ F₁ r₂ sites rs
    | .complete r₁ F₁ r₂ sites rs pi =>
      match (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted with
      | true => .accepted obs F r₁ F₁ r₂ sites rs pi (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi)
      | false => .rejected obs F r₁ F₁ r₂ sites rs pi (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi)

/-- **The composition with the reviewed observer**: the observation is captured by the reviewed `observation` (the
only consumer of the oracles `o` and `ov`), then compared. -/
noncomputable def c2Observe (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (F : SymbolTable) (fuel : Nat) : C2Outcome :=
  c2Compare R (observation R o ov fuel₀) F fuel

/-! ## The outcome predicates -/

/-- An incomplete outcome carries no comparison read. -/
theorem C2Outcome.reads_of_isIncomplete (out : C2Outcome) (h : out.IsIncomplete) : out.reads = [] := by
  cases out <;> first | rfl | exact False.elim h

/-- No outcome is both accepted and rejected. -/
theorem C2Outcome.not_accepted_and_rejected (out : C2Outcome) : ¬ (out.IsAccepted ∧ out.IsRejected) := by
  intro ⟨ha, hr⟩
  cases out <;> first | exact ha | exact hr

/-- Incomplete exactly when neither accepted nor rejected. -/
theorem C2Outcome.isIncomplete_iff (out : C2Outcome) : out.IsIncomplete ↔ ¬ (out.IsAccepted ∨ out.IsRejected) := by
  cases out
  all_goals first
    | exact ⟨fun _ h => h.elim id id, fun _ => trivial⟩
    | exact ⟨fun h => False.elim h, fun h => h (Or.inl trivial)⟩
    | exact ⟨fun h => False.elim h, fun h => h (Or.inr trivial)⟩

/-! ## The six branch equations -/

/-- An exhausted observation is an incomplete input: no geometry is run and nothing is compared. -/
theorem c2Compare_of_exhausted (R : StoredArcState) (s : ExploreState) (F : SymbolTable) (fuel : Nat) :
    c2Compare R (.exhausted s) F fuel = .observationIncomplete (.exhausted s) F :=
  rfl

theorem c2Compare_of_firstIncomplete (R : StoredArcState) (s : ExploreState) (rotors : List (Cell × Rotor))
    (qs : List Query) (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult)
    (hp : tableFossilPipeline F fuel = .firstIncomplete r₁) :
    c2Compare R (.completed s rotors qs) F fuel = .firstIncomplete (.completed s rotors qs) F r₁ := by
  delta c2Compare
  dsimp only
  rw [hp]

theorem c2Compare_of_secondIncomplete (R : StoredArcState) (s : ExploreState) (rotors : List (Cell × Rotor))
    (qs : List Query) (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (hp : tableFossilPipeline F fuel = .secondIncomplete r₁ F₁ r₂) :
    c2Compare R (.completed s rotors qs) F fuel = .secondIncomplete (.completed s rotors qs) F r₁ F₁ r₂ := by
  delta c2Compare
  dsimp only
  rw [hp]

theorem c2Compare_of_fossilsIncomplete (R : StoredArcState) (s : ExploreState) (rotors : List (Cell × Rotor))
    (qs : List Query) (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt)
    (hp : tableFossilPipeline F fuel = .fossilsIncomplete r₁ F₁ r₂ sites rs) :
    c2Compare R (.completed s rotors qs) F fuel =
      .fossilsIncomplete (.completed s rotors qs) F r₁ F₁ r₂ sites rs := by
  delta c2Compare
  dsimp only
  rw [hp]

theorem c2Compare_of_complete_accepted (R : StoredArcState) (s : ExploreState) (rotors : List (Cell × Rotor))
    (qs : List Query) (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi)
    (ha : (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted = true) :
    c2Compare R (.completed s rotors qs) F fuel =
      .accepted (.completed s rotors qs) F r₁ F₁ r₂ sites rs pi (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi) := by
  delta c2Compare
  dsimp only
  rw [hp]
  dsimp only
  rw [ha]

theorem c2Compare_of_complete_rejected (R : StoredArcState) (s : ExploreState) (rotors : List (Cell × Rotor))
    (qs : List Query) (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi)
    (ha : (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted = false) :
    c2Compare R (.completed s rotors qs) F fuel =
      .rejected (.completed s rotors qs) F r₁ F₁ r₂ sites rs pi (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi) := by
  delta c2Compare
  dsimp only
  rw [hp]
  dsimp only
  rw [ha]

/-! ## The captured observation and transcript are preserved -/

/-- The outcome's observation is the captured one, in every branch. -/
theorem c2Compare_observation (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) :
    (c2Compare R obs F fuel).observation = obs := by
  cases obs with
  | exhausted s => rfl
  | completed s rotors qs =>
    cases hp : tableFossilPipeline F fuel with
    | firstIncomplete r₁ =>
      rw [c2Compare_of_firstIncomplete R s rotors qs F fuel r₁ hp]
      rfl
    | secondIncomplete r₁ F₁ r₂ =>
      rw [c2Compare_of_secondIncomplete R s rotors qs F fuel r₁ F₁ r₂ hp]
      rfl
    | fossilsIncomplete r₁ F₁ r₂ sites rs =>
      rw [c2Compare_of_fossilsIncomplete R s rotors qs F fuel r₁ F₁ r₂ sites rs hp]
      rfl
    | complete r₁ F₁ r₂ sites rs pi =>
      cases ha : (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted with
      | true =>
        rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha]
        rfl
      | false =>
        rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha]
        rfl

/-- **The comparison adds no external question**: the outcome's transcript is the captured observation's own. -/
theorem c2Compare_transcript (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) :
    (c2Compare R obs F fuel).transcript = obs.transcript := by
  show (c2Compare R obs F fuel).observation.transcript = obs.transcript
  rw [c2Compare_observation]

/-- **Incomplete branches perform no comparison reads.** -/
theorem c2Compare_reads_of_incomplete (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat)
    (h : (c2Compare R obs F fuel).IsIncomplete) : (c2Compare R obs F fuel).reads = [] :=
  C2Outcome.reads_of_isIncomplete _ h

/-! ## Incomplete versus definitive -/

/-- **Definitive exactly on a complete observation with complete geometry.** -/
theorem c2Compare_definitive_iff (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) :
    ((c2Compare R obs F fuel).IsAccepted ∨ (c2Compare R obs F fuel).IsRejected) ↔
      obs.IsComplete ∧ ∃ r₁ F₁ r₂ sites rs pi, tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi := by
  cases obs with
  | exhausted s =>
    exact ⟨fun h => h.elim (fun a => False.elim a) (fun b => False.elim b), fun h => False.elim h.1⟩
  | completed s rotors qs =>
    cases hp : tableFossilPipeline F fuel with
    | firstIncomplete r₁ =>
      rw [c2Compare_of_firstIncomplete R s rotors qs F fuel r₁ hp]
      exact ⟨fun h => h.elim (fun a => False.elim a) (fun b => False.elim b),
        fun ⟨_, _, _, _, _, _, _, h⟩ => nomatch h⟩
    | secondIncomplete r₁ F₁ r₂ =>
      rw [c2Compare_of_secondIncomplete R s rotors qs F fuel r₁ F₁ r₂ hp]
      exact ⟨fun h => h.elim (fun a => False.elim a) (fun b => False.elim b),
        fun ⟨_, _, _, _, _, _, _, h⟩ => nomatch h⟩
    | fossilsIncomplete r₁ F₁ r₂ sites rs =>
      rw [c2Compare_of_fossilsIncomplete R s rotors qs F fuel r₁ F₁ r₂ sites rs hp]
      exact ⟨fun h => h.elim (fun a => False.elim a) (fun b => False.elim b),
        fun ⟨_, _, _, _, _, _, _, h⟩ => nomatch h⟩
    | complete r₁ F₁ r₂ sites rs pi =>
      cases ha : (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted with
      | true =>
        rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha]
        exact ⟨fun _ => ⟨trivial, r₁, F₁, r₂, sites, rs, pi, rfl⟩, fun _ => Or.inl trivial⟩
      | false =>
        rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha]
        exact ⟨fun _ => ⟨trivial, r₁, F₁, r₂, sites, rs, pi, rfl⟩, fun _ => Or.inr trivial⟩

/-- **Incomplete exactly on an exhausted observation or incomplete geometry.** -/
theorem c2Compare_incomplete_iff (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) :
    (c2Compare R obs F fuel).IsIncomplete ↔
      ¬ obs.IsComplete ∨ ∀ r₁ F₁ r₂ sites rs pi, tableFossilPipeline F fuel ≠ .complete r₁ F₁ r₂ sites rs pi := by
  rw [C2Outcome.isIncomplete_iff, c2Compare_definitive_iff]
  constructor
  · intro h
    by_cases hc : obs.IsComplete
    · exact Or.inr (fun r₁ F₁ r₂ sites rs pi hp => h ⟨hc, r₁, F₁, r₂, sites, rs, pi, hp⟩)
    · exact Or.inl hc
  · rintro (h | h) ⟨hc, r₁, F₁, r₂, sites, rs, pi, hp⟩
    · exact h hc
    · exact h r₁ F₁ r₂ sites rs pi hp

/-- **Accepted and rejected are exclusive.** -/
theorem c2Compare_exclusive (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat) :
    ¬ ((c2Compare R obs F fuel).IsAccepted ∧ (c2Compare R obs F fuel).IsRejected) :=
  C2Outcome.not_accepted_and_rejected _

/-- **An exhausted observation is definitive at no fuel**: it is an incomplete input, never a failed comparison. -/
theorem c2Compare_exhausted_incomplete (R : StoredArcState) (s : ExploreState) (F : SymbolTable) (fuel : Nat) :
    (c2Compare R (.exhausted s) F fuel).IsIncomplete ∧
      ¬ ((c2Compare R (.exhausted s) F fuel).IsAccepted ∨ (c2Compare R (.exhausted s) F fuel).IsRejected) :=
  ⟨trivial, fun h => h.elim (fun a => False.elim a) (fun b => False.elim b)⟩

/-! ## The outcome specs -/

/-- **An accepted outcome**: the captured observation, the given table, a completed observation whose captured rotors
the core compared, the complete geometry of the pipeline, and an accepting evidence. -/
theorem c2Compare_accepted_spec (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat)
    {obs' : Observation} {F' : SymbolTable} {r₁ : ReplayResult} {F₁ : SymbolTable} {r₂ : ReplayResult}
    {sites : List (Cell × Side)} {rs : List TableSiteReceipt} {pi : List Cell} {ev : C2Evidence}
    (h : c2Compare R obs F fuel = .accepted obs' F' r₁ F₁ r₂ sites rs pi ev) :
    obs' = obs ∧ F' = F ∧
      (∃ s rotors qs, obs = .completed s rotors qs ∧ ev = c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi) ∧
      tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi ∧ ev.accepted = true := by
  cases obs with
  | exhausted s => exact nomatch h
  | completed s rotors qs =>
    cases hp : tableFossilPipeline F fuel with
    | firstIncomplete r₁' =>
      rw [c2Compare_of_firstIncomplete R s rotors qs F fuel r₁' hp] at h
      exact nomatch h
    | secondIncomplete r₁' F₁' r₂' =>
      rw [c2Compare_of_secondIncomplete R s rotors qs F fuel r₁' F₁' r₂' hp] at h
      exact nomatch h
    | fossilsIncomplete r₁' F₁' r₂' sites' rs' =>
      rw [c2Compare_of_fossilsIncomplete R s rotors qs F fuel r₁' F₁' r₂' sites' rs' hp] at h
      exact nomatch h
    | complete r₁' F₁' r₂' sites' rs' pi' =>
      cases ha : (c2Core (c2ReadsOf R) rotors F r₁' F₁' r₂' pi').accepted with
      | true =>
        rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := C2Outcome.accepted.inj h
        exact ⟨rfl, rfl, ⟨s, rotors, qs, rfl, rfl⟩, rfl, ha⟩
      | false =>
        rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        exact nomatch h

/-- **A rejected outcome**: as for acceptance, with a rejecting evidence. -/
theorem c2Compare_rejected_spec (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat)
    {obs' : Observation} {F' : SymbolTable} {r₁ : ReplayResult} {F₁ : SymbolTable} {r₂ : ReplayResult}
    {sites : List (Cell × Side)} {rs : List TableSiteReceipt} {pi : List Cell} {ev : C2Evidence}
    (h : c2Compare R obs F fuel = .rejected obs' F' r₁ F₁ r₂ sites rs pi ev) :
    obs' = obs ∧ F' = F ∧
      (∃ s rotors qs, obs = .completed s rotors qs ∧ ev = c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi) ∧
      tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi ∧ ev.accepted = false := by
  cases obs with
  | exhausted s => exact nomatch h
  | completed s rotors qs =>
    cases hp : tableFossilPipeline F fuel with
    | firstIncomplete r₁' =>
      rw [c2Compare_of_firstIncomplete R s rotors qs F fuel r₁' hp] at h
      exact nomatch h
    | secondIncomplete r₁' F₁' r₂' =>
      rw [c2Compare_of_secondIncomplete R s rotors qs F fuel r₁' F₁' r₂' hp] at h
      exact nomatch h
    | fossilsIncomplete r₁' F₁' r₂' sites' rs' =>
      rw [c2Compare_of_fossilsIncomplete R s rotors qs F fuel r₁' F₁' r₂' sites' rs' hp] at h
      exact nomatch h
    | complete r₁' F₁' r₂' sites' rs' pi' =>
      cases ha : (c2Core (c2ReadsOf R) rotors F r₁' F₁' r₂' pi').accepted with
      | true =>
        rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        exact nomatch h
      | false =>
        rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := C2Outcome.rejected.inj h
        exact ⟨rfl, rfl, ⟨s, rotors, qs, rfl, rfl⟩, rfl, ha⟩

/-- An `observationIncomplete` outcome: the captured observation is exhausted. -/
theorem c2Compare_observationIncomplete_spec (R : StoredArcState) (obs : Observation) (F : SymbolTable)
    (fuel : Nat) {obs' : Observation} {F' : SymbolTable}
    (h : c2Compare R obs F fuel = .observationIncomplete obs' F') : obs' = obs ∧ F' = F ∧ ¬ obs.IsComplete := by
  cases obs with
  | exhausted s =>
    obtain ⟨rfl, rfl⟩ := C2Outcome.observationIncomplete.inj h
    exact ⟨rfl, rfl, fun hc => hc⟩
  | completed s rotors qs =>
    cases hp : tableFossilPipeline F fuel with
    | firstIncomplete r₁' =>
      rw [c2Compare_of_firstIncomplete R s rotors qs F fuel r₁' hp] at h
      exact nomatch h
    | secondIncomplete r₁' F₁' r₂' =>
      rw [c2Compare_of_secondIncomplete R s rotors qs F fuel r₁' F₁' r₂' hp] at h
      exact nomatch h
    | fossilsIncomplete r₁' F₁' r₂' sites' rs' =>
      rw [c2Compare_of_fossilsIncomplete R s rotors qs F fuel r₁' F₁' r₂' sites' rs' hp] at h
      exact nomatch h
    | complete r₁' F₁' r₂' sites' rs' pi' =>
      cases ha : (c2Core (c2ReadsOf R) rotors F r₁' F₁' r₂' pi').accepted with
      | true =>
        rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        exact nomatch h
      | false =>
        rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        exact nomatch h

/-- A `firstIncomplete` outcome: a completed observation and exactly the pipeline's first failure branch, whose
captured evidence the reviewed `tableFossilPipeline_firstIncomplete_spec` describes. -/
theorem c2Compare_firstIncomplete_spec (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat)
    {obs' : Observation} {F' : SymbolTable} {r₁ : ReplayResult}
    (h : c2Compare R obs F fuel = .firstIncomplete obs' F' r₁) :
    obs' = obs ∧ F' = F ∧ obs.IsComplete ∧ tableFossilPipeline F fuel = .firstIncomplete r₁ := by
  cases obs with
  | exhausted s => exact nomatch h
  | completed s rotors qs =>
    cases hp : tableFossilPipeline F fuel with
    | firstIncomplete r₁' =>
      rw [c2Compare_of_firstIncomplete R s rotors qs F fuel r₁' hp] at h
      obtain ⟨rfl, rfl, rfl⟩ := C2Outcome.firstIncomplete.inj h
      exact ⟨rfl, rfl, trivial, rfl⟩
    | secondIncomplete r₁' F₁' r₂' =>
      rw [c2Compare_of_secondIncomplete R s rotors qs F fuel r₁' F₁' r₂' hp] at h
      exact nomatch h
    | fossilsIncomplete r₁' F₁' r₂' sites' rs' =>
      rw [c2Compare_of_fossilsIncomplete R s rotors qs F fuel r₁' F₁' r₂' sites' rs' hp] at h
      exact nomatch h
    | complete r₁' F₁' r₂' sites' rs' pi' =>
      cases ha : (c2Core (c2ReadsOf R) rotors F r₁' F₁' r₂' pi').accepted with
      | true =>
        rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        exact nomatch h
      | false =>
        rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        exact nomatch h

/-- A `secondIncomplete` outcome: a completed observation and exactly the pipeline's second failure branch
(`tableFossilPipeline_secondIncomplete_spec` describes its evidence). -/
theorem c2Compare_secondIncomplete_spec (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat)
    {obs' : Observation} {F' : SymbolTable} {r₁ : ReplayResult} {F₁ : SymbolTable} {r₂ : ReplayResult}
    (h : c2Compare R obs F fuel = .secondIncomplete obs' F' r₁ F₁ r₂) :
    obs' = obs ∧ F' = F ∧ obs.IsComplete ∧ tableFossilPipeline F fuel = .secondIncomplete r₁ F₁ r₂ := by
  cases obs with
  | exhausted s => exact nomatch h
  | completed s rotors qs =>
    cases hp : tableFossilPipeline F fuel with
    | firstIncomplete r₁' =>
      rw [c2Compare_of_firstIncomplete R s rotors qs F fuel r₁' hp] at h
      exact nomatch h
    | secondIncomplete r₁' F₁' r₂' =>
      rw [c2Compare_of_secondIncomplete R s rotors qs F fuel r₁' F₁' r₂' hp] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := C2Outcome.secondIncomplete.inj h
      exact ⟨rfl, rfl, trivial, rfl⟩
    | fossilsIncomplete r₁' F₁' r₂' sites' rs' =>
      rw [c2Compare_of_fossilsIncomplete R s rotors qs F fuel r₁' F₁' r₂' sites' rs' hp] at h
      exact nomatch h
    | complete r₁' F₁' r₂' sites' rs' pi' =>
      cases ha : (c2Core (c2ReadsOf R) rotors F r₁' F₁' r₂' pi').accepted with
      | true =>
        rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        exact nomatch h
      | false =>
        rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        exact nomatch h

/-- A `fossilsIncomplete` outcome: a completed observation and exactly the pipeline's companion-exhaustion branch
(`tableFossilPipeline_fossilsIncomplete_spec` describes its evidence: the open receipt and its recorded visits). -/
theorem c2Compare_fossilsIncomplete_spec (R : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat)
    {obs' : Observation} {F' : SymbolTable} {r₁ : ReplayResult} {F₁ : SymbolTable} {r₂ : ReplayResult}
    {sites : List (Cell × Side)} {rs : List TableSiteReceipt}
    (h : c2Compare R obs F fuel = .fossilsIncomplete obs' F' r₁ F₁ r₂ sites rs) :
    obs' = obs ∧ F' = F ∧ obs.IsComplete ∧ tableFossilPipeline F fuel = .fossilsIncomplete r₁ F₁ r₂ sites rs := by
  cases obs with
  | exhausted s => exact nomatch h
  | completed s rotors qs =>
    cases hp : tableFossilPipeline F fuel with
    | firstIncomplete r₁' =>
      rw [c2Compare_of_firstIncomplete R s rotors qs F fuel r₁' hp] at h
      exact nomatch h
    | secondIncomplete r₁' F₁' r₂' =>
      rw [c2Compare_of_secondIncomplete R s rotors qs F fuel r₁' F₁' r₂' hp] at h
      exact nomatch h
    | fossilsIncomplete r₁' F₁' r₂' sites' rs' =>
      rw [c2Compare_of_fossilsIncomplete R s rotors qs F fuel r₁' F₁' r₂' sites' rs' hp] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := C2Outcome.fossilsIncomplete.inj h
      exact ⟨rfl, rfl, trivial, rfl⟩
    | complete r₁' F₁' r₂' sites' rs' pi' =>
      cases ha : (c2Core (c2ReadsOf R) rotors F r₁' F₁' r₂' pi').accepted with
      | true =>
        rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        exact nomatch h
      | false =>
        rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁' F₁' r₂' sites' rs' pi' hp ha] at h
        exact nomatch h

/-- Acceptance of a completed observation's comparison with complete geometry is the core's verdict. -/
theorem c2Compare_completed_isAccepted_iff (R : StoredArcState) (s : ExploreState) (rotors : List (Cell × Rotor))
    (qs : List Query) (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) :
    (c2Compare R (.completed s rotors qs) F fuel).IsAccepted ↔
      (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted = true := by
  cases ha : (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted with
  | true =>
    rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha]
    exact ⟨fun _ => rfl, fun _ => trivial⟩
  | false =>
    rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha]
    exact ⟨fun h => False.elim h, fun h => nomatch h⟩

/-- Rejection of a completed observation's comparison with complete geometry is the core's negative verdict. -/
theorem c2Compare_completed_isRejected_iff (R : StoredArcState) (s : ExploreState) (rotors : List (Cell × Rotor))
    (qs : List Query) (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) :
    (c2Compare R (.completed s rotors qs) F fuel).IsRejected ↔
      (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted = false := by
  cases ha : (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted with
  | true =>
    rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha]
    exact ⟨fun h => False.elim h, fun h => nomatch h⟩
  | false =>
    rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha]
    exact ⟨fun _ => rfl, fun _ => trivial⟩

/-! ## The outcome depends on the record only through the recorded reads -/

/-- **Agreement on the recorded reads suffices at the wrapper**: a record R' whose own pointwise reads agree with every
read recorded by the comparison against R gives the same outcome, evidence and account included (`c2Core_det`; the
incomplete branches read nothing of the record). -/
theorem c2Compare_det_reads (R R' : StoredArcState) (obs : Observation) (F : SymbolTable) (fuel : Nat)
    (h : ∀ e ∈ (c2Compare R obs F fuel).reads, e.AgreesWith (c2ReadsOf R')) :
    c2Compare R' obs F fuel = c2Compare R obs F fuel := by
  cases obs with
  | exhausted s => rfl
  | completed s rotors qs =>
    cases hp : tableFossilPipeline F fuel with
    | firstIncomplete r₁ =>
      rw [c2Compare_of_firstIncomplete R' s rotors qs F fuel r₁ hp,
        c2Compare_of_firstIncomplete R s rotors qs F fuel r₁ hp]
    | secondIncomplete r₁ F₁ r₂ =>
      rw [c2Compare_of_secondIncomplete R' s rotors qs F fuel r₁ F₁ r₂ hp,
        c2Compare_of_secondIncomplete R s rotors qs F fuel r₁ F₁ r₂ hp]
    | fossilsIncomplete r₁ F₁ r₂ sites rs =>
      rw [c2Compare_of_fossilsIncomplete R' s rotors qs F fuel r₁ F₁ r₂ sites rs hp,
        c2Compare_of_fossilsIncomplete R s rotors qs F fuel r₁ F₁ r₂ sites rs hp]
    | complete r₁ F₁ r₂ sites rs pi =>
      have hreads : ∀ e ∈ (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).reads, e.AgreesWith (c2ReadsOf R') := by
        cases ha : (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted with
        | true =>
          rw [c2Compare_of_complete_accepted R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha] at h
          exact h
        | false =>
          rw [c2Compare_of_complete_rejected R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha] at h
          exact h
      have hcore := c2Core_det (c2ReadsOf R) (c2ReadsOf R') rotors F r₁ F₁ r₂ pi hreads
      cases ha : (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted with
      | true =>
        have ha' : (c2Core (c2ReadsOf R') rotors F r₁ F₁ r₂ pi).accepted = true := by
          rw [hcore]
          exact ha
        rw [c2Compare_of_complete_accepted R' s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha',
          c2Compare_of_complete_accepted R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha, hcore]
      | false =>
        have ha' : (c2Core (c2ReadsOf R') rotors F r₁ F₁ r₂ pi).accepted = false := by
          rw [hcore]
          exact ha
        rw [c2Compare_of_complete_rejected R' s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha',
          c2Compare_of_complete_rejected R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha, hcore]

/-! ## Termination: sufficient geometry fuel and stability (no hidden budget) -/

/-- **Sufficient geometry fuel exists** for a complete observation (the reviewed `tableFossilPipeline_exists_fuel`; the
budget lives in the proof, not in any definition). -/
theorem c2Compare_exists_fuel (R : StoredArcState) (obs : Observation) (F : SymbolTable) (hc : obs.IsComplete) :
    ∃ N, ∀ fuel, N ≤ fuel → (c2Compare R obs F fuel).IsAccepted ∨ (c2Compare R obs F fuel).IsRejected := by
  obtain ⟨N, hN⟩ := tableFossilPipeline_exists_fuel F
  exact ⟨N, fun fuel hf => (c2Compare_definitive_iff R obs F fuel).mpr ⟨hc, hN fuel hf⟩⟩

/-- **Stability of a definitive comparison under larger fuel** (the reviewed `tableFossilPipeline_stable`: the same
geometry, hence the same core evidence). -/
theorem c2Compare_stable (R : StoredArcState) (obs : Observation) (F : SymbolTable) {fuel fuel' : Nat}
    (h : (c2Compare R obs F fuel).IsAccepted ∨ (c2Compare R obs F fuel).IsRejected) (hle : fuel ≤ fuel') :
    c2Compare R obs F fuel' = c2Compare R obs F fuel := by
  obtain ⟨hc, r₁, F₁, r₂, sites, rs, pi, hp⟩ := (c2Compare_definitive_iff R obs F fuel).mp h
  have hp' := tableFossilPipeline_stable F hp hle
  cases obs with
  | exhausted s => exact False.elim hc
  | completed s rotors qs =>
    cases ha : (c2Core (c2ReadsOf R) rotors F r₁ F₁ r₂ pi).accepted with
    | true =>
      rw [c2Compare_of_complete_accepted R s rotors qs F fuel' r₁ F₁ r₂ sites rs pi hp' ha,
        c2Compare_of_complete_accepted R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha]
    | false =>
      rw [c2Compare_of_complete_rejected R s rotors qs F fuel' r₁ F₁ r₂ sites rs pi hp' ha,
        c2Compare_of_complete_rejected R s rotors qs F fuel r₁ F₁ r₂ sites rs pi hp ha]

/-- **Eventual stability**: beyond some fuel the comparison of a complete observation is definitive and constant. -/
theorem c2Compare_eventually_stable (R : StoredArcState) (obs : Observation) (F : SymbolTable)
    (hc : obs.IsComplete) :
    ∃ N, ∀ fuel, N ≤ fuel → c2Compare R obs F fuel = c2Compare R obs F N ∧
      ((c2Compare R obs F N).IsAccepted ∨ (c2Compare R obs F N).IsRejected) := by
  obtain ⟨N, hN⟩ := c2Compare_exists_fuel R obs F hc
  exact ⟨N, fun fuel hf => ⟨c2Compare_stable R obs F (hN N (Nat.le_refl N)) hf, hN N (Nat.le_refl N)⟩⟩

/-! ## The composition with the reviewed observer -/

/-- **The observer's captured external transcript is preserved**, not regenerated. -/
theorem c2Observe_transcript (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (F : SymbolTable) (fuel : Nat) :
    (c2Observe R o ov fuel₀ F fuel).transcript = (observation R o ov fuel₀).transcript :=
  c2Compare_transcript R (observation R o ov fuel₀) F fuel

/-- A pending exploration gives an exhausted observation, an incomplete input. -/
theorem c2Observe_of_pending (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (F : SymbolTable) (fuel : Nat)
    (hc : (exploration R ov fuel₀).queue ≠ []) :
    c2Observe R o ov fuel₀ F fuel = .observationIncomplete (observation R o ov fuel₀) F := by
  show c2Compare R (observation R o ov fuel₀) F fuel = _
  rw [observation_of_pending R o ov fuel₀ hc, c2Compare_of_exhausted]

/-- On a completed observation with complete geometry, acceptance is the core's verdict over the CAPTURED rotors. -/
theorem c2Observe_isAccepted_iff (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (hc : (exploration R ov fuel₀).queue = [])
    (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) :
    (c2Observe R o ov fuel₀ F fuel).IsAccepted ↔
      (c2Core (c2ReadsOf R) (observation R o ov fuel₀).rotors F r₁ F₁ r₂ pi).accepted = true := by
  show (c2Compare R (observation R o ov fuel₀) F fuel).IsAccepted ↔ _
  rw [observation_of_complete R o ov fuel₀ hc]
  exact c2Compare_completed_isAccepted_iff R _ _ _ F fuel r₁ F₁ r₂ sites rs pi hp

/-- On a completed observation with complete geometry, rejection is the core's negative verdict. -/
theorem c2Observe_isRejected_iff (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (hc : (exploration R ov fuel₀).queue = [])
    (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) :
    (c2Observe R o ov fuel₀ F fuel).IsRejected ↔
      (c2Core (c2ReadsOf R) (observation R o ov fuel₀).rotors F r₁ F₁ r₂ pi).accepted = false := by
  show (c2Compare R (observation R o ov fuel₀) F fuel).IsRejected ↔ _
  rw [observation_of_complete R o ov fuel₀ hc]
  exact c2Compare_completed_isRejected_iff R _ _ _ F fuel r₁ F₁ r₂ sites rs pi hp

/-- On a completed observation with complete geometry the comparison is definitive. -/
theorem c2Observe_definitive (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (hc : (exploration R ov fuel₀).queue = [])
    (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (hp : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) :
    (c2Observe R o ov fuel₀ F fuel).IsAccepted ∨ (c2Observe R o ov fuel₀ F fuel).IsRejected :=
  (c2Compare_definitive_iff R (observation R o ov fuel₀) F fuel).mpr
    ⟨(observation_isComplete_iff R o ov fuel₀).mpr hc, r₁, F₁, r₂, sites, rs, pi, hp⟩

/-- **Footprint determinism**: agreement with the first observer execution's external transcript gives the same
outcome (the reviewed `observation_det`). -/
theorem c2Observe_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ : Nat) (F : SymbolTable) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel₀).transcript, q.AgreesWith R o' ov') :
    c2Observe R o' ov' fuel₀ F fuel = c2Observe R o ov fuel₀ F fuel := by
  show c2Compare R (observation R o' ov' fuel₀) F fuel = c2Compare R (observation R o ov fuel₀) F fuel
  rw [observation_det R o o' ov ov' fuel₀ h]

/-- **The determinism chain, derived in the commission's order** from agreement on the first observer execution's
external transcript, for the same R: (1) equal observations (`observation_det`); (2) hence equal explorations, the
state each observation carries (`observation_state`); (3) hence equal generated candidate data — the candidate times
and decoded tables of the reviewed blank replay on E (the candidate list depends on the exploration only); (4) hence
equal geometry per candidate, read off the equal candidate tables; (5) equal comparisons, from (1). No intermediate
equality is assumed. -/
theorem c2Observe_det_chain (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel₀).transcript, q.AgreesWith R o' ov') :
    observation R o' ov' fuel₀ = observation R o ov fuel₀ ∧
      exploration R ov' fuel₀ = exploration R ov fuel₀ ∧
      (blankReplay (exploration R ov' fuel₀).positives).candidates.map (fun c => (c.1, tableOfSnapshot c.2)) =
        (blankReplay (exploration R ov fuel₀).positives).candidates.map (fun c => (c.1, tableOfSnapshot c.2)) ∧
      (blankReplay (exploration R ov' fuel₀).positives).candidates.map
          (fun c => tableFossilPipeline (tableOfSnapshot c.2) fuel) =
        (blankReplay (exploration R ov fuel₀).positives).candidates.map
          (fun c => tableFossilPipeline (tableOfSnapshot c.2) fuel) ∧
      ∀ F : SymbolTable, c2Observe R o' ov' fuel₀ F fuel = c2Observe R o ov fuel₀ F fuel := by
  have hO : observation R o' ov' fuel₀ = observation R o ov fuel₀ := observation_det R o o' ov ov' fuel₀ h
  have hE : exploration R ov' fuel₀ = exploration R ov fuel₀ := by
    rw [← observation_state R o' ov' fuel₀, ← observation_state R o ov fuel₀, hO]
  have hC := congrArg
    (fun s : ExploreState => (blankReplay s.positives).candidates.map (fun c => (c.1, tableOfSnapshot c.2))) hE
  have hG : (blankReplay (exploration R ov' fuel₀).positives).candidates.map
        (fun c => tableFossilPipeline (tableOfSnapshot c.2) fuel) =
      (blankReplay (exploration R ov fuel₀).positives).candidates.map
        (fun c => tableFossilPipeline (tableOfSnapshot c.2) fuel) := by
    have h4 := congrArg (List.map (fun p : Nat × SymbolTable => tableFossilPipeline p.2 fuel)) hC
    rw [List.map_map, List.map_map] at h4
    exact h4
  refine ⟨hO, hE, hC, hG, fun F => ?_⟩
  show c2Compare R (observation R o' ov' fuel₀) F fuel = c2Compare R (observation R o ov fuel₀) F fuel
  rw [hO]

/-- The determinism chain at each generated candidate's table. -/
theorem c2Observe_det_candidates (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel₀ fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel₀).transcript, q.AgreesWith R o' ov') :
    ∀ c ∈ (blankReplay (exploration R ov fuel₀).positives).candidates,
      c2Observe R o' ov' fuel₀ (tableOfSnapshot c.2) fuel = c2Observe R o ov fuel₀ (tableOfSnapshot c.2) fuel :=
  fun c _ => (c2Observe_det_chain R o o' ov ov' fuel₀ fuel h).2.2.2.2 (tableOfSnapshot c.2)

end TurmiteLean.Parity
