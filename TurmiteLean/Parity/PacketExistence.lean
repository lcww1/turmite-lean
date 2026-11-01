import TurmiteLean.Parity.CapturedTransfer

/-!
# Existence of a sufficient finite input packet for one stage of the captured iteration

A MATHEMATICAL EXISTENCE CONSTRUCTION, not an algorithm. At a hand-off `h` and an absolute return index `j`, one
value of the dependent record `StageInputs h.state h.presentation h.rotor h.vis` is defined field by field, in the
dependency order of the record — b, b7, w, b9, b11, w11 — each later field indexed by the domain GENERATED from the
fields already chosen (the record's own field types force this order):

* `sufficientB` (node (5)): indexed by the site list generated at the hand-off, `siteListOf h.state h.presentation`;
  at each position the length of a minimal period at T_{j+2} of the position's half-edge (`sitePeriodBudgets`);
* `sufficientB7` (node (7)): indexed by `node7ContextsOf … (sufficientB …)`, the contexts generated from the chosen
  node-(5) budgets; periods at T_j of the normalised starts (`contextPeriodBudgets`);
* `sufficientW` (node (7)): indexed by the compressed coordinates of the schedule generated from the chosen node-(5)
  and node-(7) budgets; at each coordinate the actual crossing parity `historyParity σ₀ hb j` of the entry of the
  schedule's existing `repFin` representative (`representativeLabels`) — raw crossing labels;
* `sufficientB9` (node (9)): indexed by the fossil sites generated from the three fields above; periods at T_{j+3};
* `sufficientB11` (node (11)): indexed by the node-(11) contexts generated from the node-(10) run of the four fields
  above; periods at T_j;
* `sufficientW11` (node (11)): indexed by the compressed coordinates of the node-(11) schedule generated from the
  chosen node-(11) budgets; labels `historyParity σ₀ hb j` at that schedule's own `repFin` representatives — a
  separate schedule and a separate vector from the node-(7) ones.

**What is used.** The four budget families select, PER POSITION of the generated list, the length of a period
witness chosen by `Classical.choice` from the reviewed finiteness and period-existence theorem
`exists_curvePeriod_at_return` (at T_{j+2}, T_j, T_{j+3} and T_j); the chosen witness is kept, so each budget comes
with the period witness and the inequality `StageCompleteAt` needs (by `Nat.le_refl`). Positions are treated
independently: nothing is deduplicated, and the packet has one entry per position of each generated domain. The two
vector families read the ACTUAL crossing history at the absolute return T_j of the ONE original trajectory from σ₀;
`kind.bitOf` and the node-(11) complement are left to the reviewed interface. Empty generated domains give the empty
function, the list `[]`, and a clause that holds vacuously (`sitePeriodBudgets_of_empty`,
`contextPeriodBudgets_of_empty`, `representativeLabels_of_empty`, `sufficientPacket_empty`).

**The six requirements** (`sufficientInputs_spec`, `exists_sufficientInputs`): exactly the six conjuncts of the inner
conjunction of the reviewed `StageCompleteAt` — node-(5) periods at T_{j+2}, node-(7) periods at T_j, node-(7)
`CompCorrect` on the generated schedule, node-(9) periods at T_{j+3}, node-(11) periods at T_j, node-(11)
`CompCorrect` on its generated schedule.

**The packet** (`sufficientPacket`): the canonical six-list encoding `StageInputs.toPacket`. Field recovery by the
exact decoders (`StageInputs.decode_of_encodes`) and injectivity of the encoding at fixed R, D, o, ov
(`StageInputs.toPacket_injective`), derived in dependency order from `decodeList_ofFn` (`eq_of_ofFn_eq_ofFn`).
Structural validity (`sufficientPacket_canonical`) is kept separate from the semantic requirements; the reviewed,
UNCHANGED `StageCompleteAt` holds (`sufficientPacket_complete`, `exists_packet_complete`): its universal quantifier
over every `StageInputs` value encoded by the packet is discharged by injectivity.

**One stage** (`sufficientPacket_next`, `sufficientPacket_stage_completed`, `runCaptured_sufficientPacket`): at an
authentic hand-off (`HandoffAtReturn σ₀ hb j h`, with `ReflInvariant σ₀`) the reviewed stage on the packet decodes
exactly the chosen inputs, completes and assembles, and hands on the reviewed hand-off of its payload, which is at
T_{j+2}; the captured runner on the one-packet list stores that outcome and advances once.

Not claimed: a computable packet generator; any derivation of budgets or vectors from the stored state and the
permitted queries; a uniform budget or a bound determined by stored material; residual elimination; autonomous
closure; infinite iteration; eventual periodicity; a highway theorem; joint caches or vectors; executable
extraction; Addendum 4.
-/

namespace TurmiteLean.Parity

/-! ## Per-position choices: period budgets and representative labels -/

/-- **Site budgets chosen per position**: at every position of a site list, the length of a period witness at the
return T_i of the position's half-edge, selected by `Classical.choice` from the reviewed
`exists_curvePeriod_at_return`. A choice from an existence theorem, made for each position separately (nothing is
deduplicated); not computed from stored data. -/
noncomputable def sitePeriodBudgets (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (sites : List (Cell × Side)) :
    Fin sites.length → Nat :=
  fun k => (Classical.choice (exists_curvePeriod_at_return σ₀ hb i ⟨(sites[k.1]'k.2).1, (sites[k.1]'k.2).2⟩)).length

/-- The value at a position: the length of the witness chosen for that position (by definition). -/
theorem sitePeriodBudgets_apply (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (sites : List (Cell × Side))
    (k : Nat) (hk : k < sites.length) :
    sitePeriodBudgets σ₀ hb i sites ⟨k, hk⟩ =
      (Classical.choice (exists_curvePeriod_at_return σ₀ hb i ⟨(sites[k]'hk).1, (sites[k]'hk).2⟩)).length :=
  rfl

/-- **The chosen site budgets are adequate at every position**: the chosen period witness itself bounds the budget. -/
theorem sitePeriodBudgets_spec (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (sites : List (Cell × Side)) :
    ∀ (k : Nat) (hk : k < sites.length),
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) ⟨(sites[k]'hk).1, (sites[k]'hk).2⟩,
        L.length ≤ sitePeriodBudgets σ₀ hb i sites ⟨k, hk⟩ :=
  fun _ _ => ⟨Classical.choice (exists_curvePeriod_at_return σ₀ hb i _), Nat.le_refl _⟩

/-- On an empty domain any two functions agree (both are the empty function). -/
theorem fn_eq_of_dom_zero {α : Type} {n : Nat} (h0 : n = 0) (f g : Fin n → α) : f = g :=
  funext fun k => absurd k.isLt (by omega)

/-- **An empty site list**: the chosen budgets are the empty function, their list is `[]`, and the period clause
holds vacuously — for every budget function on the empty domain. -/
theorem sitePeriodBudgets_of_empty (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (sites : List (Cell × Side))
    (h0 : sites.length = 0) :
    List.ofFn (sitePeriodBudgets σ₀ hb i sites) = [] ∧
      ∀ f : Fin sites.length → Nat, f = sitePeriodBudgets σ₀ hb i sites ∧
        ∀ (k : Nat) (hk : k < sites.length),
          ∃ L : CurvePeriod (tiling (lapIter i σ₀)) ⟨(sites[k]'hk).1, (sites[k]'hk).2⟩, L.length ≤ f ⟨k, hk⟩ :=
  ⟨List.ofFn_eq_nil_iff.mpr h0, fun f => ⟨fn_eq_of_dom_zero h0 f _, fun _ hk => absurd hk (by omega)⟩⟩

/-- The empty site list: the chosen budgets list as `[]`. -/
theorem sitePeriodBudgets_nil (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) :
    List.ofFn (sitePeriodBudgets σ₀ hb i []) = [] :=
  (sitePeriodBudgets_of_empty σ₀ hb i [] rfl).1

/-- **Context budgets chosen per position**: at every position of a context list, the length of a period witness at
the return T_i of the position's normalised start, selected by `Classical.choice` from the reviewed
`exists_curvePeriod_at_return`; for each position separately, nothing deduplicated. -/
noncomputable def contextPeriodBudgets (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ctxs : List DecisionContext) : Fin ctxs.length → Nat :=
  fun k => (Classical.choice (exists_curvePeriod_at_return σ₀ hb i (normalise R o (ctxs[k.1]'k.2).start))).length

/-- The value at a position: the length of the witness chosen for that position (by definition). -/
theorem contextPeriodBudgets_apply (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ctxs : List DecisionContext) (k : Nat) (hk : k < ctxs.length) :
    contextPeriodBudgets σ₀ hb i R o ctxs ⟨k, hk⟩ =
      (Classical.choice (exists_curvePeriod_at_return σ₀ hb i (normalise R o (ctxs[k]'hk).start))).length :=
  rfl

/-- The chosen context budgets are adequate at every position. -/
theorem contextPeriodBudgets_spec_at (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ctxs : List DecisionContext) :
    ∀ (k : Nat) (hk : k < ctxs.length),
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o (ctxs[k]'hk).start),
        L.length ≤ contextPeriodBudgets σ₀ hb i R o ctxs ⟨k, hk⟩ :=
  fun _ _ => ⟨Classical.choice (exists_curvePeriod_at_return σ₀ hb i _), Nat.le_refl _⟩

/-- **In the items form `StageCompleteAt` uses**: every item of `itemsOf ctxs` paired with the chosen budgets carries
an adequate budget — the construction inside the reviewed `exists_sufficient_budgets11`, with the period witness
and the inequality retained. -/
theorem contextPeriodBudgets_spec (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ctxs : List DecisionContext) :
    ∀ x ∈ itemsOf ctxs (contextPeriodBudgets σ₀ hb i R o ctxs),
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2 := by
  intro x hx
  obtain ⟨k, hk', hxk⟩ := List.mem_iff_getElem.mp hx
  have hk : k < ctxs.length := by
    rw [itemsOf_length] at hk'
    exact hk'
  have hx' : x = (ctxs[k], contextPeriodBudgets σ₀ hb i R o ctxs ⟨k, hk⟩) :=
    hxk.symm.trans (itemsOf_getElem ctxs _ k hk)
  rw [hx']
  exact contextPeriodBudgets_spec_at σ₀ hb i R o ctxs k hk

/-- **An empty context list**: the chosen budgets are the empty function, their list is `[]`, the items list is
`[]`, and the period clause holds vacuously — for every budget function on the empty domain. -/
theorem contextPeriodBudgets_of_empty (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ctxs : List DecisionContext) (h0 : ctxs.length = 0) :
    List.ofFn (contextPeriodBudgets σ₀ hb i R o ctxs) = [] ∧
      ∀ f : Fin ctxs.length → Nat, f = contextPeriodBudgets σ₀ hb i R o ctxs ∧ itemsOf ctxs f = [] ∧
        ∀ x ∈ itemsOf ctxs f, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2 := by
  refine ⟨List.ofFn_eq_nil_iff.mpr h0, fun f => ?_⟩
  have hnil : itemsOf ctxs f = [] := List.length_eq_zero_iff.mp ((itemsOf_length ctxs f).trans h0)
  refine ⟨fn_eq_of_dom_zero h0 f _, hnil, ?_⟩
  intro x hx
  rw [hnil] at hx
  cases hx

/-- The empty context list: the chosen budgets list as `[]`. -/
theorem contextPeriodBudgets_nil (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) : List.ofFn (contextPeriodBudgets σ₀ hb i R o []) = [] :=
  (contextPeriodBudgets_of_empty σ₀ hb i R o [] rfl).1

/-- **Compressed labels from actual history**: at every compressed coordinate of a schedule, the actual crossing
parity at the return T_i (`historyParity σ₀ hb i`) of the entry of the coordinate's existing `repFin`
representative. Raw crossing labels: `kind.bitOf` and the node-(11) complement are applied by the reviewed
interface, not here. Read from the actual history of the original trajectory, not from stored data. -/
noncomputable def representativeLabels (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat)
    (sched : List ParityRequest) : Fin (cdim sched) → Parity :=
  fun k => historyParity σ₀ hb i (sched[(repFin sched k).1]'(repFin sched k).2).entry

/-- **`CompCorrect` holds directly**, coordinate by coordinate, by definition. -/
theorem representativeLabels_correct (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (sched : List ParityRequest) :
    CompCorrect σ₀ hb i sched (representativeLabels σ₀ hb i sched) :=
  fun _ => rfl

/-- **An empty compressed domain**: the chosen vector is the empty function, its list is `[]`, and `CompCorrect`
holds vacuously — for every vector on the empty domain. -/
theorem representativeLabels_of_empty (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (sched : List ParityRequest)
    (h0 : cdim sched = 0) :
    List.ofFn (representativeLabels σ₀ hb i sched) = [] ∧
      ∀ w : Fin (cdim sched) → Parity, w = representativeLabels σ₀ hb i sched ∧ CompCorrect σ₀ hb i sched w :=
  ⟨List.ofFn_eq_nil_iff.mpr h0, fun w => ⟨fn_eq_of_dom_zero h0 w _, fun k => absurd k.isLt (by omega)⟩⟩

/-- The empty schedule (no compressed coordinate, `cdim_nil`): the chosen vector lists as `[]`. -/
theorem representativeLabels_nil (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) :
    List.ofFn (representativeLabels σ₀ hb i []) = [] :=
  (representativeLabels_of_empty σ₀ hb i [] cdim_nil).1

/-! ## The sufficient inputs of one stage, in dependency order -/

/-- (1) **Node-(5) budgets**, indexed by the site list generated at the hand-off; periods at T_{j+2}. -/
noncomputable def sufficientB (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    Fin (siteListOf h.state h.presentation).length → Nat :=
  sitePeriodBudgets σ₀ hb (j + 2) (siteListOf h.state h.presentation)

/-- (2) **Node-(7) budgets**, indexed by the node-(7) contexts generated from the chosen node-(5) budgets (1);
periods at T_j of the normalised starts. -/
noncomputable def sufficientB7 (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    Fin (node7ContextsOf h.state h.presentation h.rotor (sufficientB σ₀ hb j h)).length → Nat :=
  contextPeriodBudgets σ₀ hb j h.state h.rotor (node7ContextsOf h.state h.presentation h.rotor (sufficientB σ₀ hb j h))

/-- (3) **The node-(7) compressed vector**, indexed by the compressed coordinates of the node-(7) schedule generated
from (1) and (2); actual crossing labels at T_j at that schedule's `repFin` representatives. -/
noncomputable def sufficientW (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    Fin (cdim (scheduleD h.state h.rotor h.vis
      (node7Items h.state h.presentation h.rotor (sufficientB σ₀ hb j h) (sufficientB7 σ₀ hb j h)))) → Parity :=
  representativeLabels σ₀ hb j (scheduleD h.state h.rotor h.vis
    (node7Items h.state h.presentation h.rotor (sufficientB σ₀ hb j h) (sufficientB7 σ₀ hb j h)))

/-- (4) **Node-(9) budgets**, indexed by the fossil sites generated from (1)–(3); periods at T_{j+3}. -/
noncomputable def sufficientB9 (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    Fin (node9Sites h.state h.presentation h.rotor (sufficientB σ₀ hb j h) h.vis (sufficientB7 σ₀ hb j h)
      (sufficientW σ₀ hb j h)).length → Nat :=
  sitePeriodBudgets σ₀ hb (j + 3) (node9Sites h.state h.presentation h.rotor (sufficientB σ₀ hb j h) h.vis
    (sufficientB7 σ₀ hb j h) (sufficientW σ₀ hb j h))

/-- (5) **Node-(11) budgets**, indexed by the node-(11) contexts generated from the node-(10) run of (1)–(4);
periods at T_j of the normalised starts. -/
noncomputable def sufficientB11 (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    Fin (node11ContextsOf h.state h.presentation (node10Run h.state h.presentation h.rotor (sufficientB σ₀ hb j h)
      h.vis (sufficientB7 σ₀ hb j h) (sufficientW σ₀ hb j h) (sufficientB9 σ₀ hb j h))).length → Nat :=
  contextPeriodBudgets σ₀ hb j h.state h.rotor (node11ContextsOf h.state h.presentation
    (node10Run h.state h.presentation h.rotor (sufficientB σ₀ hb j h) h.vis (sufficientB7 σ₀ hb j h)
      (sufficientW σ₀ hb j h) (sufficientB9 σ₀ hb j h)))

/-- (6) **The node-(11) compressed vector**, indexed by the compressed coordinates of the node-(11) schedule generated
from (5) (and through the node-(10) run from (1)–(4)); actual crossing labels at T_j at that schedule's own `repFin`
representatives — a separate schedule and a separate vector from (3). -/
noncomputable def sufficientW11 (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    Fin (cdim (scheduleD h.state h.rotor h.vis (node11Items h.state h.presentation
      (node10Run h.state h.presentation h.rotor (sufficientB σ₀ hb j h) h.vis (sufficientB7 σ₀ hb j h)
        (sufficientW σ₀ hb j h) (sufficientB9 σ₀ hb j h)) (sufficientB11 σ₀ hb j h)))) → Parity :=
  representativeLabels σ₀ hb j (scheduleD h.state h.rotor h.vis (node11Items h.state h.presentation
    (node10Run h.state h.presentation h.rotor (sufficientB σ₀ hb j h) h.vis (sufficientB7 σ₀ hb j h)
      (sufficientW σ₀ hb j h) (sufficientB9 σ₀ hb j h)) (sufficientB11 σ₀ hb j h)))

/-- **The sufficient inputs at a hand-off and an absolute return index j**: the six chosen fields (1)–(6), in the
dependency order of `StageInputs`. A mathematical existence construction (classical choice per position and the
actual crossing history at T_j), not an algorithm on the stored state and the permitted queries. -/
noncomputable def sufficientInputs (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    StageInputs h.state h.presentation h.rotor h.vis :=
  ⟨sufficientB σ₀ hb j h, sufficientB7 σ₀ hb j h, sufficientW σ₀ hb j h, sufficientB9 σ₀ hb j h,
    sufficientB11 σ₀ hb j h, sufficientW11 σ₀ hb j h⟩

/-- **The dependency order, in the record's own coordinates**: each later field is chosen on the domain generated
from the fields already chosen — the node-(7) budgets on the contexts of the chosen node-(5) budgets, the node-(7)
vector on the stage's own node-(7) schedule, the node-(9) budgets on its own fossil sites, the node-(11) budgets on
the contexts of its own node-(10) run, the node-(11) vector on its own node-(11) schedule. -/
theorem sufficientInputs_fields (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    (sufficientInputs σ₀ hb j h).b = sitePeriodBudgets σ₀ hb (j + 2) (siteListOf h.state h.presentation) ∧
      (sufficientInputs σ₀ hb j h).b7 = contextPeriodBudgets σ₀ hb j h.state h.rotor
        (node7ContextsOf h.state h.presentation h.rotor (sufficientInputs σ₀ hb j h).b) ∧
      (sufficientInputs σ₀ hb j h).w = representativeLabels σ₀ hb j (sufficientInputs σ₀ hb j h).schedule7 ∧
      (sufficientInputs σ₀ hb j h).b9 = sitePeriodBudgets σ₀ hb (j + 3) (sufficientInputs σ₀ hb j h).sites9 ∧
      (sufficientInputs σ₀ hb j h).b11 = contextPeriodBudgets σ₀ hb j h.state h.rotor
        (node11ContextsOf h.state h.presentation (sufficientInputs σ₀ hb j h).run10) ∧
      (sufficientInputs σ₀ hb j h).w11 = representativeLabels σ₀ hb j (sufficientInputs σ₀ hb j h).schedule11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The six requirements of the reviewed `StageCompleteAt`**, exactly its inner conjunction, for the sufficient
inputs: node-(5) periods at T_{j+2}, node-(7) periods at T_j, node-(7) `CompCorrect` on the generated schedule at j,
node-(9) periods at T_{j+3}, node-(11) periods at T_j, node-(11) `CompCorrect` on the generated schedule at j. -/
theorem sufficientInputs_spec (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    (∀ (k : Nat) (hk : k < (siteListOf h.state h.presentation).length),
        ∃ L : CurvePeriod (tiling (lapIter (j + 2) σ₀))
          ⟨((siteListOf h.state h.presentation)[k]'hk).1, ((siteListOf h.state h.presentation)[k]'hk).2⟩,
          L.length ≤ (sufficientInputs σ₀ hb j h).b ⟨k, hk⟩) ∧
      (∀ x ∈ (sufficientInputs σ₀ hb j h).items7,
        ∃ L : CurvePeriod (tiling (lapIter j σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2) ∧
      (∀ (k : Nat) (hk : k < (sufficientInputs σ₀ hb j h).sites9.length),
        ∃ L : CurvePeriod (tiling (lapIter (j + 3) σ₀))
          ⟨((sufficientInputs σ₀ hb j h).sites9[k]'hk).1, ((sufficientInputs σ₀ hb j h).sites9[k]'hk).2⟩,
          L.length ≤ (sufficientInputs σ₀ hb j h).b9 ⟨k, hk⟩) ∧
      (∀ x ∈ (sufficientInputs σ₀ hb j h).items11,
        ∃ L : CurvePeriod (tiling (lapIter j σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2) ∧
      CompCorrect σ₀ hb j (sufficientInputs σ₀ hb j h).schedule7 (sufficientInputs σ₀ hb j h).w ∧
      CompCorrect σ₀ hb j (sufficientInputs σ₀ hb j h).schedule11 (sufficientInputs σ₀ hb j h).w11 :=
  ⟨sitePeriodBudgets_spec σ₀ hb (j + 2) (siteListOf h.state h.presentation),
    contextPeriodBudgets_spec σ₀ hb j h.state h.rotor
      (node7ContextsOf h.state h.presentation h.rotor (sufficientB σ₀ hb j h)),
    sitePeriodBudgets_spec σ₀ hb (j + 3) (node9Sites h.state h.presentation h.rotor (sufficientB σ₀ hb j h) h.vis
      (sufficientB7 σ₀ hb j h) (sufficientW σ₀ hb j h)),
    contextPeriodBudgets_spec σ₀ hb j h.state h.rotor (node11ContextsOf h.state h.presentation
      (node10Run h.state h.presentation h.rotor (sufficientB σ₀ hb j h) h.vis (sufficientB7 σ₀ hb j h)
        (sufficientW σ₀ hb j h) (sufficientB9 σ₀ hb j h))),
    representativeLabels_correct σ₀ hb j _,
    representativeLabels_correct σ₀ hb j _⟩

/-- **Sufficient dependent inputs exist** at every hand-off and every absolute return index: an existence statement
(witnessed by `sufficientInputs`). -/
theorem exists_sufficientInputs (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    ∃ s : StageInputs h.state h.presentation h.rotor h.vis,
      (∀ (k : Nat) (hk : k < (siteListOf h.state h.presentation).length),
          ∃ L : CurvePeriod (tiling (lapIter (j + 2) σ₀))
            ⟨((siteListOf h.state h.presentation)[k]'hk).1, ((siteListOf h.state h.presentation)[k]'hk).2⟩,
            L.length ≤ s.b ⟨k, hk⟩) ∧
        (∀ x ∈ s.items7, ∃ L : CurvePeriod (tiling (lapIter j σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2) ∧
        (∀ (k : Nat) (hk : k < s.sites9.length),
          ∃ L : CurvePeriod (tiling (lapIter (j + 3) σ₀)) ⟨(s.sites9[k]'hk).1, (s.sites9[k]'hk).2⟩, L.length ≤ s.b9 ⟨k, hk⟩) ∧
        (∀ x ∈ s.items11, ∃ L : CurvePeriod (tiling (lapIter j σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2) ∧
        CompCorrect σ₀ hb j s.schedule7 s.w ∧ CompCorrect σ₀ hb j s.schedule11 s.w11 :=
  ⟨sufficientInputs σ₀ hb j h, sufficientInputs_spec σ₀ hb j h⟩

/-! ## The six-list packet: field recovery and injectivity of the encoding -/

/-- **The exact list decoder recovers a function from its list**: two functions on the same finite domain with equal
`List.ofFn` lists are equal — both are what `decodeList` returns on that list (`decodeList_ofFn`). -/
theorem eq_of_ofFn_eq_ofFn {α : Type} {n : Nat} {f g : Fin n → α} (h : List.ofFn f = List.ofFn g) : f = g := by
  have hf := decodeList_ofFn n f
  rw [h, decodeList_ofFn n g] at hf
  exact (Option.some.inj hf).symm

section Encoding
variable {R : StoredArcState} {D : List Cell} {o : {c : Cell // ¬ R.Material c} → Rotor}
  {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}

/-- **Field recovery by the exact decoders, in dependency order**: if a packet encodes `s`, each of its six lists,
decoded by `decodeList` against the domain generated from the fields already recovered, returns the corresponding
field of `s` — the node-(5) budgets against the site list, the node-(7) budgets against the contexts of the recovered
node-(5) budgets, and so on through the node-(11) vector. -/
theorem StageInputs.decode_of_encodes (s : StageInputs R D o ov) (pk : InputPacket) (hpk : pk = s.toPacket) :
    decodeList pk.b (siteListOf R D).length = some s.b ∧
      decodeList pk.b7 (node7ContextsOf R D o s.b).length = some s.b7 ∧
      decodeList pk.w (cdim (scheduleD R o ov (node7Items R D o s.b s.b7))) = some s.w ∧
      decodeList pk.b9 (node9Sites R D o s.b ov s.b7 s.w).length = some s.b9 ∧
      decodeList pk.b11 (node11ContextsOf R D (node10Run R D o s.b ov s.b7 s.w s.b9)).length = some s.b11 ∧
      decodeList pk.w11 (cdim (scheduleD R o ov (node11Items R D (node10Run R D o s.b ov s.b7 s.w s.b9) s.b11))) =
        some s.w11 := by
  subst hpk
  exact s.toPacket_decode

/-- **Injectivity of the canonical encoding at fixed R, D, o and ov**, derived from the exact list decoder in
dependency order: equal packets have equal node-(5) lists, hence equal node-(5) budgets; with those equal the node-(7)
context domains coincide, so the equal node-(7) lists give equal node-(7) budgets; then the node-(7) schedules
coincide and the vectors agree; and so on through the node-(9) budgets, the node-(11) budgets and the node-(11)
vector. Neither uniqueness nor packet validity is assumed. -/
theorem StageInputs.toPacket_injective (s s' : StageInputs R D o ov) (h : s.toPacket = s'.toPacket) : s = s' := by
  cases s with
  | mk b b7 w b9 b11 w11 =>
    cases s' with
    | mk b' b7' w' b9' b11' w11' =>
      have l5 : List.ofFn b = List.ofFn b' := congrArg InputPacket.b h
      have e5 : b = b' := eq_of_ofFn_eq_ofFn l5
      subst e5
      have l7 : List.ofFn b7 = List.ofFn b7' := congrArg InputPacket.b7 h
      have e7 : b7 = b7' := eq_of_ofFn_eq_ofFn l7
      subst e7
      have lw : List.ofFn w = List.ofFn w' := congrArg InputPacket.w h
      have ew : w = w' := eq_of_ofFn_eq_ofFn lw
      subst ew
      have l9 : List.ofFn b9 = List.ofFn b9' := congrArg InputPacket.b9 h
      have e9 : b9 = b9' := eq_of_ofFn_eq_ofFn l9
      subst e9
      have l11 : List.ofFn b11 = List.ofFn b11' := congrArg InputPacket.b11 h
      have e11 : b11 = b11' := eq_of_ofFn_eq_ofFn l11
      subst e11
      have lw11 : List.ofFn w11 = List.ofFn w11' := congrArg InputPacket.w11 h
      have ew11 : w11 = w11' := eq_of_ofFn_eq_ofFn lw11
      subst ew11
      rfl

/-- **The recovered generated domains**: equal canonical packets have equal node-(5) budgets and equal generated
node-(7) items and schedule, node-(9) sites, node-(11) items and schedule. -/
theorem StageInputs.toPacket_fields_eq (s s' : StageInputs R D o ov) (h : s.toPacket = s'.toPacket) :
    s.b = s'.b ∧ s.items7 = s'.items7 ∧ s.schedule7 = s'.schedule7 ∧ s.sites9 = s'.sites9 ∧
      s.items11 = s'.items11 ∧ s.schedule11 = s'.schedule11 := by
  cases StageInputs.toPacket_injective s s' h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Encoding

/-! ## The sufficient packet and the unchanged `StageCompleteAt` -/

/-- **The sufficient packet** at a hand-off and an absolute return index: the canonical six-list encoding
(`StageInputs.toPacket`) of the sufficient inputs. Noncomputable; a mathematical witness, not a generator. -/
noncomputable def sufficientPacket (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) : InputPacket :=
  (sufficientInputs σ₀ hb j h).toPacket

/-- The six lists of the sufficient packet, by definition. -/
theorem sufficientPacket_eq (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    sufficientPacket σ₀ hb j h =
      ⟨List.ofFn (sufficientInputs σ₀ hb j h).b, List.ofFn (sufficientInputs σ₀ hb j h).b7,
        List.ofFn (sufficientInputs σ₀ hb j h).w, List.ofFn (sufficientInputs σ₀ hb j h).b9,
        List.ofFn (sufficientInputs σ₀ hb j h).b11, List.ofFn (sufficientInputs σ₀ hb j h).w11⟩ :=
  rfl

/-- **One entry per position**: each list of the sufficient packet has exactly the length of its generated domain
(nothing dropped, merged or deduplicated)… -/
theorem sufficientPacket_lengths (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    (sufficientPacket σ₀ hb j h).b.length = (siteListOf h.state h.presentation).length ∧
      (sufficientPacket σ₀ hb j h).b7.length =
        (node7ContextsOf h.state h.presentation h.rotor (sufficientInputs σ₀ hb j h).b).length ∧
      (sufficientPacket σ₀ hb j h).w.length = cdim (sufficientInputs σ₀ hb j h).schedule7 ∧
      (sufficientPacket σ₀ hb j h).b9.length = (sufficientInputs σ₀ hb j h).sites9.length ∧
      (sufficientPacket σ₀ hb j h).b11.length =
        (node11ContextsOf h.state h.presentation (sufficientInputs σ₀ hb j h).run10).length ∧
      (sufficientPacket σ₀ hb j h).w11.length = cdim (sufficientInputs σ₀ hb j h).schedule11 :=
  ⟨List.length_ofFn, List.length_ofFn, List.length_ofFn, List.length_ofFn, List.length_ofFn, List.length_ofFn⟩

/-- The k-th entry of a listed function is its value at position k. -/
theorem ofFn_entry_of_lt {α : Type} {n : Nat} (f : Fin n → α) (k : Nat) (hk : k < n) :
    (List.ofFn f)[k]? = some (f ⟨k, hk⟩) := by
  rw [List.getElem?_ofFn, dite_eq_left hk]

/-- … **and positional indexing is kept**: its k-th entry is the value chosen at the k-th position of that domain. -/
theorem sufficientPacket_entries (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    (∀ k (hk : k < (siteListOf h.state h.presentation).length),
        (sufficientPacket σ₀ hb j h).b[k]? = some ((sufficientInputs σ₀ hb j h).b ⟨k, hk⟩)) ∧
      (∀ k (hk : k < (node7ContextsOf h.state h.presentation h.rotor (sufficientInputs σ₀ hb j h).b).length),
        (sufficientPacket σ₀ hb j h).b7[k]? = some ((sufficientInputs σ₀ hb j h).b7 ⟨k, hk⟩)) ∧
      (∀ k (hk : k < cdim (sufficientInputs σ₀ hb j h).schedule7),
        (sufficientPacket σ₀ hb j h).w[k]? = some ((sufficientInputs σ₀ hb j h).w ⟨k, hk⟩)) ∧
      (∀ k (hk : k < (sufficientInputs σ₀ hb j h).sites9.length),
        (sufficientPacket σ₀ hb j h).b9[k]? = some ((sufficientInputs σ₀ hb j h).b9 ⟨k, hk⟩)) ∧
      (∀ k (hk : k < (node11ContextsOf h.state h.presentation (sufficientInputs σ₀ hb j h).run10).length),
        (sufficientPacket σ₀ hb j h).b11[k]? = some ((sufficientInputs σ₀ hb j h).b11 ⟨k, hk⟩)) ∧
      (∀ k (hk : k < cdim (sufficientInputs σ₀ hb j h).schedule11),
        (sufficientPacket σ₀ hb j h).w11[k]? = some ((sufficientInputs σ₀ hb j h).w11 ⟨k, hk⟩)) :=
  ⟨ofFn_entry_of_lt _, ofFn_entry_of_lt _, ofFn_entry_of_lt _, ofFn_entry_of_lt _,
    ofFn_entry_of_lt _, ofFn_entry_of_lt _⟩

/-- **Empty generated domains** give empty packet lists (and empty item lists): when a domain generated at the hand-off
has no position, the chosen field is the empty function and its list is `[]`; the corresponding clause of
`sufficientInputs_spec` then holds vacuously (`sitePeriodBudgets_of_empty`, `contextPeriodBudgets_of_empty`,
`representativeLabels_of_empty`). -/
theorem sufficientPacket_empty (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    ((siteListOf h.state h.presentation).length = 0 → (sufficientPacket σ₀ hb j h).b = []) ∧
      ((node7ContextsOf h.state h.presentation h.rotor (sufficientInputs σ₀ hb j h).b).length = 0 →
        (sufficientPacket σ₀ hb j h).b7 = [] ∧ (sufficientInputs σ₀ hb j h).items7 = []) ∧
      (cdim (sufficientInputs σ₀ hb j h).schedule7 = 0 → (sufficientPacket σ₀ hb j h).w = []) ∧
      ((sufficientInputs σ₀ hb j h).sites9.length = 0 → (sufficientPacket σ₀ hb j h).b9 = []) ∧
      ((node11ContextsOf h.state h.presentation (sufficientInputs σ₀ hb j h).run10).length = 0 →
        (sufficientPacket σ₀ hb j h).b11 = [] ∧ (sufficientInputs σ₀ hb j h).items11 = []) ∧
      (cdim (sufficientInputs σ₀ hb j h).schedule11 = 0 → (sufficientPacket σ₀ hb j h).w11 = []) :=
  ⟨fun h0 => List.ofFn_eq_nil_iff.mpr h0,
    fun h0 => ⟨List.ofFn_eq_nil_iff.mpr h0, List.length_eq_zero_iff.mp ((itemsOf_length _ _).trans h0)⟩,
    fun h0 => List.ofFn_eq_nil_iff.mpr h0,
    fun h0 => List.ofFn_eq_nil_iff.mpr h0,
    fun h0 => ⟨List.ofFn_eq_nil_iff.mpr h0, List.length_eq_zero_iff.mp ((itemsOf_length _ _).trans h0)⟩,
    fun h0 => List.ofFn_eq_nil_iff.mpr h0⟩

/-- **Structural validity**, kept separate from the semantic requirements: the sufficient packet is canonical at the
hand-off (every list has the length of the domain generated for it). -/
theorem sufficientPacket_canonical (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    PacketCanonical h.state h.presentation h.rotor h.vis (sufficientPacket σ₀ hb j h) :=
  ⟨sufficientInputs σ₀ hb j h, rfl⟩

/-- **The sufficient packet satisfies the reviewed, unchanged `StageCompleteAt`** at every hand-off and every
absolute return index. Its universal quantifier over all `StageInputs` values encoded by the packet is discharged by
the injectivity of the encoding: any such value IS the sufficient inputs, whose six requirements hold. -/
theorem sufficientPacket_complete (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    StageCompleteAt σ₀ hb j h (sufficientPacket σ₀ hb j h) := by
  refine ⟨sufficientPacket_canonical σ₀ hb j h, ?_⟩
  intro s hs
  have e : sufficientInputs σ₀ hb j h = s := StageInputs.toPacket_injective (sufficientInputs σ₀ hb j h) s hs
  subst e
  exact sufficientInputs_spec σ₀ hb j h

/-- **A packet satisfying the unchanged `StageCompleteAt` exists** at every hand-off and absolute return index. -/
theorem exists_packet_complete (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    ∃ pk : InputPacket, StageCompleteAt σ₀ hb j h pk :=
  ⟨sufficientPacket σ₀ hb j h, sufficientPacket_complete σ₀ hb j h⟩

/-- **Canonical packets reproduce the reviewed run**: the reviewed stage on the sufficient packet is, on every branch,
the reviewed pipeline outcome of the sufficient inputs (the reviewed `stageRun_toPacket`). -/
theorem sufficientPacket_stage (σ₀ : SymbolField) (hb : BlockAligned σ₀) (j : Nat) (h : Handoff) :
    h.stage (sufficientPacket σ₀ hb j h) = (sufficientInputs σ₀ hb j h).outcome :=
  stageRun_toPacket (sufficientInputs σ₀ hb j h)

/-! ## One stage at an authentic hand-off -/

section OneStage
variable {σ₀ : SymbolField}

/-- **One advance**: at an authentic hand-off (at T_j) the reviewed `Handoff.next` on the sufficient packet produces a
hand-off at T_{j+2} (through the reviewed `Handoff.next_of_complete`). -/
theorem sufficientPacket_next (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) {j : Nat} {h : Handoff}
    (hh : HandoffAtReturn σ₀ hb j h) :
    ∃ h', h.next (sufficientPacket σ₀ hb j h) = some h' ∧ HandoffAtReturn σ₀ hb (j + 2) h' :=
  Handoff.next_of_complete hb hρ hh (sufficientPacket_complete σ₀ hb j h)

/-- **The reviewed stage on the sufficient packet**: it decodes exactly the sufficient inputs (derived, through the
reviewed `stageRun_completed_inv` and the injectivity of the encoding), completes with their reviewed assembly, which
is `assembled`, and hands on the reviewed hand-off of the assembled payload, which is at T_{j+2}. -/
theorem sufficientPacket_stage_completed (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) {j : Nat} {h : Handoff}
    (hh : HandoffAtReturn σ₀ hb j h) :
    ∃ (c : Capture11) (res src : Node11Result) (P : TargetPayload)
      (hok : targetAvailable h.state h.presentation P = true),
      h.stage (sufficientPacket σ₀ hb j h) = .completed (sufficientInputs σ₀ hb j h) c res (.assembled src P hok) ∧
        (sufficientInputs σ₀ hb j h).assembled = .assembled src P hok ∧
        (h.stage (sufficientPacket σ₀ hb j h)).decoded = some (sufficientInputs σ₀ hb j h) ∧
        h.next (sufficientPacket σ₀ hb j h) = some (handoff h.state h.presentation P hok h.rotor h.vis) ∧
        HandoffAtReturn σ₀ hb (j + 2) (handoff h.state h.presentation P hok h.rotor h.vis) := by
  obtain ⟨h', hn, hh'⟩ := sufficientPacket_next hb hρ hh
  obtain ⟨s, c, res, src, P, hok, hst, rfl⟩ := (Handoff.next_some_iff h (sufficientPacket σ₀ hb j h) h').mp hn
  obtain ⟨hpk, _, _, hasm, _, _, _⟩ :=
    stageRun_completed_inv h.state h.presentation h.rotor h.vis (sufficientPacket σ₀ hb j h) s c res _ hst
  have es : sufficientInputs σ₀ hb j h = s := StageInputs.toPacket_injective (sufficientInputs σ₀ hb j h) s hpk
  subst es
  exact ⟨c, res, src, P, hok, hst, hasm.symm, (congrArg StageOutcome.decoded hst).trans rfl, hn, hh'⟩

/-- **One stage of the captured runner on the sufficient packet**: the runner stores the reviewed stage outcome —
completed, with the sufficient inputs decoded, and assembled — and advances once, to the reviewed hand-off of the
assembled payload, which is at T_{j+2}: no stop, one attempt, one advance, nothing unconsumed, one receipt. The
produced hand-off is the one the reviewed stage and the captured runner produce, not a supplied record. -/
theorem runCaptured_sufficientPacket (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) {j : Nat} {h : Handoff}
    (hh : HandoffAtReturn σ₀ hb j h) :
    ∃ (h' : Handoff) (hs : (h.stage (sufficientPacket σ₀ hb j h)).handoffResult h.rotor h.vis = some h'),
      runCaptured h [sufficientPacket σ₀ hb j h] =
          .step h (sufficientPacket σ₀ hb j h) (h.stage (sufficientPacket σ₀ hb j h)) rfl h' hs (.nil h') ∧
        (runCaptured h [sufficientPacket σ₀ hb j h]).stopped = false ∧
        (runCaptured h [sufficientPacket σ₀ hb j h]).attempted = 1 ∧
        (runCaptured h [sufficientPacket σ₀ hb j h]).advances = 1 ∧
        (runCaptured h [sufficientPacket σ₀ hb j h]).unconsumed = [] ∧
        (runCaptured h [sufficientPacket σ₀ hb j h]).handoffs = [h'] ∧
        (runCaptured h [sufficientPacket σ₀ hb j h]).final = h' ∧
        (runCaptured h [sufficientPacket σ₀ hb j h]).receipts =
          [⟨h, sufficientPacket σ₀ hb j h, h.stage (sufficientPacket σ₀ hb j h), rfl⟩] ∧
        (∃ (c : Capture11) (res src : Node11Result) (P : TargetPayload)
            (hok : targetAvailable h.state h.presentation P = true),
          h.stage (sufficientPacket σ₀ hb j h) = .completed (sufficientInputs σ₀ hb j h) c res (.assembled src P hok) ∧
            h' = handoff h.state h.presentation P hok h.rotor h.vis) ∧
        HandoffAtReturn σ₀ hb (j + 2) (runCaptured h [sufficientPacket σ₀ hb j h]).final := by
  obtain ⟨c, res, src, P, hok, hst, _, _, hn, hh'⟩ := sufficientPacket_stage_completed hb hρ hh
  have hrun := runCaptured_cons_some h (sufficientPacket σ₀ hb j h) [] _ hn
  rw [runCaptured_nil] at hrun
  rw [hrun]
  exact ⟨_, hn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨c, res, src, P, hok, hst, rfl⟩, hh'⟩

end OneStage

end TurmiteLean.Parity
