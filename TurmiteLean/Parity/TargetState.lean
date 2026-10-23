import TurmiteLean.Parity.Node11Pipeline

/-!
# The recovered target state S_{i+2}: conditional assembly and its `RealisesArcs` correspondence

The reviewed pipeline captures, on its successful branches, every collection of M6's target record S_{i+2} =
D₂′(i+2): the reconstructed Γ_{i+2} arcs and pass counts and the reconstructed exchange set F_{i+2} (nodes
(1)–(4), pure reconstruction from the record and the presentation), the completed lap-(i+2) companion arcs
(node (5)), the Γ_{i+3} replay with its arcs and pass counts (node (6)), the exchange data F_{i+3} (node (8)),
the completed lap-(i+3) fossil arcs (node (9)), the visitedness table N′ (node (10)) and the parity output
π′ (node (11)). This module ASSEMBLES them into a `StoredArcState` — nothing is retraced, refolded, rescheduled
or re-asked — and proves the correspondence of the assembled record with the actual return T_{i+2}.

* **Payload** (`TargetPayload`, `Node11Result.payload`): the six captured data read back through the retained
  chain of outputs (node (11) → (10) → (9) → (8) → (7)); `none` unless the whole chain is on its successful
  branch — a skipped node-(9) output, with its empty receipt list, never reaches the payload.
* **Fields and timestamps** (`targetState`): `arcs0` = the reconstructed Γ_{i+2} arcs (T_{i+2}); `c0`, `F0` = the
  reconstructed counts and exchange set; `arcsAtt` = the completed lap-(i+2) companion arcs (T_{i+2}); `arcs1` =
  the replay's arcs (T_{i+3}); `c1` = the replay's counts; `F1` = the node-(8) exchange collection; `arcsFos` =
  the completed fossil arcs (T_{i+3}); `N` = the node-(10) table, `π` = the node-(11) parity output, each read
  on the record's OWN derived domain. The arcs are the captured (cell, corner) arcs — not switched again, their
  pairing not erased; no rotor field, history or curve label is attached.
* **Derived domains first** (`derivedK2`, `derivedN`, `derivedPi`): finite lists computed from the three assembled
  arc lists, proved to be exactly the record's own `K2Dom`, `NDom`, `PiDom` (`obsK2_iff_derived`,
  `obsN_iff_derived`, `obsPi_iff_derived`) and — when every prefix state carries a recovered arc
  (`prefixArcsComplete`) — exactly the captured `k2Carrier`, `nDomainList` and `piDomainList` of nodes (10)
  and (11) (`derivedK2_iff_k2Carrier`, `derivedN_iff_nDomainList`, `derivedPi_iff_piDomainList`). The
  dependent fields are supplied only from PROVED availability on those domains (`targetAvailable`): a missing
  entry is never read as `false`, `0` or an invented parity, and nothing is filled from actual history.
* **Readiness** (`assemble`): `noPayload` (the chain is not on its successful branch), `malformed` (the prefix
  not closed or not fully recovered, or a companion or fossil receipt not closed), `incomplete` (availability
  fails — the unresolved cells are listed), `assembled` (the record exists); the source output is retained on
  every branch (`assemble_src`); branch laws for arbitrary inputs (`assemble_noPayload`, `assemble_malformed`,
  `assemble_incomplete`, `assemble_assembled`, `assemble_state_some_iff`).
* **Correspondence**: at an actual return, with the reviewed hypotheses, the public composition's payload is the
  pipeline's own data (`payload_actual`), every assembled record satisfies `RealisesArcs R′ σ₀ (i + 2)`
  (`targetState_realises`, from the component results field by field; the fields restated against the actual
  walker state at T_{i+2} and T_{i+3} in `targetState_realises_walker`), and with adequate node-(11) budgets the
  assembly succeeds (`assemble_actual`).
* **Accounting and determinism**: assembly adds no query or input — the chronological transcript is
  `node11Chronological` unchanged (`targetChronological_eq`, lawful and bounded by the node-(11) results); the
  output, its readiness and the interpreted state are determined by the reviewed `node11_det` and pure assembly
  (`assemble_det`). This is a CONDITIONAL assembly, not a completed transducer and not an unconditional
  dynamical theorem: its hypotheses are listed in `targetState_realises` and `assemble_actual`.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Arc lists as arc sets, and the derived domains of three arc lists -/

/-- The arc set of an arc list: membership. -/
def arcsIn (L : List StoredArc) : ArcSet := fun a => a ∈ L

theorem hasArc_arcsIn (L : List StoredArc) (x : Cell) : HasArc (arcsIn L) x ↔ x ∈ carrier L := by
  rw [mem_carrier]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨⟨x, c⟩, hc, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.corner, ha⟩

theorem arcCells_arcsIn (L : List StoredArc) (x : Cell) : ArcCells (arcHalfEdges (arcsIn L)) x ↔ x ∈ carrier L := by
  rw [← hasArc_iff_arcCells, hasArc_arcsIn]

/-- K2 of three arc lists: the cells carrying an arc of any of them. -/
def derivedK2 (L0 L1 LF : List StoredArc) : List Cell := carrier (L0 ++ L1 ++ LF)

/-- dom(N) of three arc lists: K2 and all its 4-neighbours. -/
def derivedN (L0 L1 LF : List StoredArc) : List Cell :=
  dedup (derivedK2 L0 L1 LF ++ (derivedK2 L0 L1 LF).flatMap neighbours)

/-- Π of three arc lists: the fossil cells off both origin curves. -/
def derivedPi (L0 L1 LF : List StoredArc) : List Cell :=
  (carrier LF).filter (fun z => decide (z ∉ carrier L0 ∧ z ∉ carrier L1))

theorem mem_derivedK2 (L0 L1 LF : List StoredArc) (x : Cell) :
    x ∈ derivedK2 L0 L1 LF ↔ (x ∈ carrier L0 ∨ x ∈ carrier L1 ∨ x ∈ carrier LF) := by
  unfold derivedK2
  rw [mem_carrier_append, mem_carrier_append]
  exact or_assoc

theorem mem_derivedPi (L0 L1 LF : List StoredArc) (z : Cell) :
    z ∈ derivedPi L0 L1 LF ↔ (z ∈ carrier LF ∧ z ∉ carrier L0 ∧ z ∉ carrier L1) := by
  unfold derivedPi
  rw [List.mem_filter, decide_eq_true_iff]

theorem derivedK2_nodup (L0 L1 LF : List StoredArc) : (derivedK2 L0 L1 LF).Nodup := carrier_nodup _
theorem derivedN_nodup (L0 L1 LF : List StoredArc) : (derivedN L0 L1 LF).Nodup := dedup_nodup _
theorem derivedPi_nodup (L0 L1 LF : List StoredArc) : (derivedPi L0 L1 LF).Nodup :=
  List.Nodup.sublist List.filter_sublist (carrier_nodup _)

theorem mem_dedup_neighbours_rev (K : List Cell) (u : Cell) :
    u ∈ dedup (K ++ K.flatMap neighbours) ↔ (u ∈ K ∨ ∃ s, neighbour u s ∈ K) := by
  rw [mem_dedup, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨x, hx, hu⟩)
    · exact Or.inl h
    · obtain ⟨s, rfl⟩ := (mem_neighbours x u).mp hu
      refine Or.inr ⟨s.opposite, ?_⟩
      rw [neighbour_opposite]
      exact hx
  · rintro (h | ⟨s, hs⟩)
    · exact Or.inl h
    · exact Or.inr ⟨neighbour u s, hs, (mem_neighbours _ u).mpr ⟨s.opposite, (neighbour_opposite u s).symm⟩⟩

/-- **The record's own Π domain is the derived list.** -/
theorem obsPi_iff_derived (L0 L1 LF : List StoredArc) (x : Cell) :
    ObsPi (arcHalfEdges (arcsIn L0)) (arcHalfEdges (arcsIn L1)) (arcHalfEdges (arcsIn LF)) x ↔ x ∈ derivedPi L0 L1 LF := by
  unfold ObsPi
  rw [mem_derivedPi, arcCells_arcsIn, arcCells_arcsIn, arcCells_arcsIn]

/-- **The record's own K2 domain is the derived list.** -/
theorem obsK2_iff_derived (L0 L1 LF : List StoredArc) (x : Cell) :
    ObsK2 (arcHalfEdges (arcsIn L0)) (arcHalfEdges (arcsIn L1)) (arcHalfEdges (arcsIn LF)) x ↔ x ∈ derivedK2 L0 L1 LF := by
  unfold ObsK2
  rw [obsPi_iff_derived, mem_derivedPi, mem_derivedK2, arcCells_arcsIn, arcCells_arcsIn]
  constructor
  · rintro (h | h | ⟨h, _, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h0 : x ∈ carrier L0
      · exact Or.inl h0
      · by_cases h1 : x ∈ carrier L1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨h, h0, h1⟩)

/-- **The record's own N domain is the derived list.** -/
theorem obsN_iff_derived (L0 L1 LF : List StoredArc) (x : Cell) :
    ObsN (arcHalfEdges (arcsIn L0)) (arcHalfEdges (arcsIn L1)) (arcHalfEdges (arcsIn LF)) x ↔ x ∈ derivedN L0 L1 LF := by
  unfold ObsN derivedN
  rw [mem_dedup_neighbours_rev]
  constructor
  · rintro (h | ⟨s, hs⟩)
    · exact Or.inl ((obsK2_iff_derived L0 L1 LF x).mp h)
    · exact Or.inr ⟨s, (obsK2_iff_derived L0 L1 LF _).mp hs⟩
  · rintro (h | ⟨s, hs⟩)
    · exact Or.inl ((obsK2_iff_derived L0 L1 LF x).mpr h)
    · exact Or.inr ⟨s, (obsK2_iff_derived L0 L1 LF _).mpr hs⟩

/-! ## The payload read back through the retained chain -/

/-- The six captured data of the target record. -/
structure TargetPayload where
  replay : ReplayResult
  receipts5 : List SiteReceipt
  exchanged : List Cell
  receipts9 : List SiteReceipt
  tbl : VisTable
  parity : Cell → Option Parity

/-- The payload of a node-(11) result: read back through the retained chain of successful branches; `none`
otherwise. -/
def Node11Result.payload : Node11Result → Option TargetPayload
  | .processed (.ready (.table (.ready (.traced (.complete (.processed (.ready _ rs5 _ _) _ _) data) _) _ _) _ tbl _) r rs9 _ _) _ par =>
    some ⟨r, rs5, data.exchanged, rs9, tbl, par⟩
  | _ => none

/-- The payload of a result on the successful chain, with every link named. -/
theorem payload_eq_of (res : Node11Result) (s10 : Node10Output) (r : ReplayResult) (rs9 : List SiteReceipt)
    (dom : List Cell) (ctxs : List DecisionContext) (fold : List ReceiptDX × CurveCache × List Event)
    (par : Cell → Option Parity) (h : res = .processed (.ready s10 r rs9 dom ctxs) fold par)
    (s9 : Node9Output) (r' : ReplayResult) (rs9' : List SiteReceipt) (dom10 : List Cell) (tbl : VisTable)
    (tr : List Query) (h10 : s10 = .table (.ready s9 r' rs9') dom10 tbl tr)
    (s8 : Node8Output) (rsF : List SiteReceipt) (h9 : s9 = .traced s8 rsF)
    (s7 : Node7Result) (data : ExchangeData) (h8 : s8 = .complete s7 data)
    (p7 : Node7Prep) (fold7 : List ReceiptDX × CurveCache × List Event) (par7 : Cell → Option Parity)
    (h7 : s7 = .processed p7 fold7 par7)
    (l : List StoredArc) (rs5 : List SiteReceipt) (r7 : ReplayResult) (c7 : List DecisionContext)
    (h7p : p7 = .ready l rs5 r7 c7) :
    res.payload = some ⟨r, rs5, data.exchanged, rs9, tbl, par⟩ := by
  subst h h10 h9 h8 h7 h7p
  rfl

/-- A failed node-(11) result has no payload. -/
theorem payload_failed (prep : Node11Prep) : (Node11Result.failed prep).payload = none := rfl

/-! ## Readiness checks -/

def PrefixOutcome.isClosed : PrefixOutcome → Bool
  | .closed => true
  | .exhausted _ => false
  | .offDomain _ => false
  | .missingGeometry _ => false

theorem PrefixOutcome.isClosed_iff (out : PrefixOutcome) : out.isClosed = true ↔ out = .closed := by
  cases out <;> simp [PrefixOutcome.isClosed]

/-- The reconstructed Γ_{i+2} arcs (pure reconstruction from the record and the presentation). -/
noncomputable def targetArcs0 (R : StoredArcState) (D : List Cell) : List StoredArc :=
  reconstructedArcs R (reconstructGamma R D).path

/-- Every prefix state carries a recovered arc. -/
noncomputable def prefixArcsComplete (R : StoredArcState) (D : List Cell) : Bool :=
  (reconstructGamma R D).path.all (fun e => (arcOfState R e).isSome)

/-- Payload integrity: the prefix closed and fully recovered, every companion and fossil receipt closed. -/
noncomputable def payloadWellFormed (R : StoredArcState) (D : List Cell) (P : TargetPayload) : Bool :=
  ((reconstructGamma R D).outcome.isClosed && prefixArcsComplete R D) && (allClosedB P.receipts5 && allClosedB P.receipts9)

theorem payloadWellFormed_iff (R : StoredArcState) (D : List Cell) (P : TargetPayload) :
    payloadWellFormed R D P = true ↔
      ((reconstructGamma R D).outcome = .closed ∧ prefixArcsComplete R D = true ∧ AllClosed P.receipts5 ∧ AllClosed P.receipts9) := by
  unfold payloadWellFormed
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, PrefixOutcome.isClosed_iff, allClosedB_iff, allClosedB_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- **Availability of the dependent fields on the record's own derived domains**: a table entry at every
derived-N cell, a parity at every derived-Π cell. -/
noncomputable def targetAvailable (R : StoredArcState) (D : List Cell) (P : TargetPayload) : Bool :=
  (derivedN (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9)).all (fun x => (tableLookup P.tbl x).isSome) &&
    (derivedPi (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9)).all (fun z => (P.parity z).isSome)

theorem targetAvailable_iff (R : StoredArcState) (D : List Cell) (P : TargetPayload) :
    targetAvailable R D P = true ↔
      ((∀ x ∈ derivedN (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9), (tableLookup P.tbl x).isSome = true) ∧
        ∀ z ∈ derivedPi (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9), (P.parity z).isSome = true) := by
  unfold targetAvailable
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]

/-- The unresolved cells of an incomplete payload. -/
noncomputable def missingN (R : StoredArcState) (D : List Cell) (P : TargetPayload) : List Cell :=
  (derivedN (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9)).filter (fun x => decide (tableLookup P.tbl x = none))

noncomputable def missingPi (R : StoredArcState) (D : List Cell) (P : TargetPayload) : List Cell :=
  (derivedPi (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9)).filter (fun z => decide (P.parity z = none))

theorem isSome_iff_not_none {α : Type} (o : Option α) : o.isSome = true ↔ ¬ o = none := by
  cases o <;> simp

theorem mem_missingN (R : StoredArcState) (D : List Cell) (P : TargetPayload) (x : Cell) :
    x ∈ missingN R D P ↔ (x ∈ derivedN (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9) ∧ tableLookup P.tbl x = none) := by
  unfold missingN
  rw [List.mem_filter, decide_eq_true_iff]

theorem mem_missingPi (R : StoredArcState) (D : List Cell) (P : TargetPayload) (z : Cell) :
    z ∈ missingPi R D P ↔ (z ∈ derivedPi (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9) ∧ P.parity z = none) := by
  unfold missingPi
  rw [List.mem_filter, decide_eq_true_iff]

/-- Availability is exactly the absence of unresolved cells. -/
theorem targetAvailable_iff_missing (R : StoredArcState) (D : List Cell) (P : TargetPayload) :
    targetAvailable R D P = true ↔ (missingN R D P = [] ∧ missingPi R D P = []) := by
  rw [targetAvailable_iff]
  unfold missingN missingPi
  rw [List.filter_eq_nil_iff, List.filter_eq_nil_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · rw [decide_eq_true_iff]
      exact (isSome_iff_not_none _).mp (h1 x hx)
    · rw [decide_eq_true_iff]
      exact (isSome_iff_not_none _).mp (h2 z hz)
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · have := h1 x hx
      rw [decide_eq_true_iff] at this
      exact (isSome_iff_not_none _).mpr this
    · have := h2 z hz
      rw [decide_eq_true_iff] at this
      exact (isSome_iff_not_none _).mpr this

/-! ## The assembled record -/

/-- **The assembled target record**, from the payload and proved availability: the captured (cell, corner)
arcs as they are, the reconstructed counts and exchange set, the replay's counts, the node-(8) exchange
collection, and the dependent fields read from the table and the parity output on the record's own derived
domains. No rotor field, history or label. -/
noncomputable def targetState (R : StoredArcState) (D : List Cell) (P : TargetPayload) (hok : targetAvailable R D P = true) :
    StoredArcState where
  arcs0 := arcsIn (targetArcs0 R D)
  c0 := passCountOf (reconstructGamma R D).path
  F0 := ExchangedOf R (reconstructGamma R D).path
  arcsAtt := arcsIn (completedArcs P.receipts5)
  arcs1 := arcsIn (replayArcs P.replay)
  c1 := passCount3 P.replay
  F1 := fun x => x ∈ P.exchanged
  arcsFos := arcsIn (completedArcs P.receipts9)
  N := fun x => (tableLookup P.tbl x.val).get
    (((targetAvailable_iff R D P).mp hok).1 x.val ((obsN_iff_derived _ _ _ x.val).mp x.property))
  π := fun x => (P.parity x.val).get
    (((targetAvailable_iff R D P).mp hok).2 x.val ((obsPi_iff_derived _ _ _ x.val).mp x.property))

section Fields
variable (R : StoredArcState) (D : List Cell) (P : TargetPayload) (hok : targetAvailable R D P = true)

theorem targetState_arcs0 : (targetState R D P hok).arcs0 = arcsIn (targetArcs0 R D) := rfl
theorem targetState_c0 : (targetState R D P hok).c0 = passCountOf (reconstructGamma R D).path := rfl
theorem targetState_F0 : (targetState R D P hok).F0 = ExchangedOf R (reconstructGamma R D).path := rfl
theorem targetState_arcsAtt : (targetState R D P hok).arcsAtt = arcsIn (completedArcs P.receipts5) := rfl
theorem targetState_arcs1 : (targetState R D P hok).arcs1 = arcsIn (replayArcs P.replay) := rfl
theorem targetState_c1 : (targetState R D P hok).c1 = passCount3 P.replay := rfl
theorem targetState_F1 : (targetState R D P hok).F1 = fun x => x ∈ P.exchanged := rfl
theorem targetState_arcsFos : (targetState R D P hok).arcsFos = arcsIn (completedArcs P.receipts9) := rfl

/-- The record's own domains are the derived lists. -/
theorem targetState_nDom (x : Cell) :
    (targetState R D P hok).erase.NDom x ↔ x ∈ derivedN (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9) :=
  obsN_iff_derived _ _ _ x

theorem targetState_piDom (x : Cell) :
    (targetState R D P hok).erase.PiDom x ↔ x ∈ derivedPi (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9) :=
  obsPi_iff_derived _ _ _ x

theorem targetState_k2Dom (x : Cell) :
    (targetState R D P hok).erase.K2Dom x ↔ x ∈ derivedK2 (targetArcs0 R D) (replayArcs P.replay) (completedArcs P.receipts9) :=
  obsK2_iff_derived _ _ _ x

theorem option_get_eq {α : Type} (o : Option α) (ho : o.isSome = true) (b : α) (h : o = some b) : o.get ho = b := by
  subst h
  rfl

/-- **The N field reads the table**: at a domain cell with a table entry, the entry. -/
theorem targetState_N_eq (x : Cell) (hx : (targetState R D P hok).erase.NDom x) (b : Bool) (h : tableLookup P.tbl x = some b) :
    (targetState R D P hok).N ⟨x, hx⟩ = b :=
  option_get_eq _ _ b h

/-- **The π field reads the parity output**: at a domain cell with a parity, the parity. -/
theorem targetState_π_eq (x : Cell) (hx : (targetState R D P hok).erase.PiDom x) (p : Parity) (h : P.parity x = some p) :
    (targetState R D P hok).π ⟨x, hx⟩ = p :=
  option_get_eq _ _ p h

end Fields

/-! ## The gate -/

inductive TargetOutput (R : StoredArcState) (D : List Cell) where
  /-- The chain is not on its successful branch: no payload. -/
  | noPayload (src : Node11Result)
  /-- The payload is malformed: the prefix is not closed or not fully recovered, or a receipt is not closed. -/
  | malformed (src : Node11Result) (P : TargetPayload)
  /-- Availability fails on the derived domains: the unresolved cells are listed. -/
  | incomplete (src : Node11Result) (P : TargetPayload) (missingN missingPi : List Cell)
  /-- The record exists. -/
  | assembled (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)

variable {R : StoredArcState} {D : List Cell} in
def TargetOutput.src : TargetOutput R D → Node11Result
  | .noPayload s => s
  | .malformed s _ => s
  | .incomplete s _ _ _ => s
  | .assembled s _ _ => s

variable {R : StoredArcState} {D : List Cell} in
noncomputable def TargetOutput.state : TargetOutput R D → Option StoredArcState
  | .assembled _ P hok => some (targetState R D P hok)
  | .noPayload _ => none
  | .malformed _ _ => none
  | .incomplete _ _ _ _ => none

variable {R : StoredArcState} {D : List Cell} in
def TargetOutput.isAssembled : TargetOutput R D → Bool
  | .assembled _ _ _ => true
  | .noPayload _ => false
  | .malformed _ _ => false
  | .incomplete _ _ _ _ => false

/-- **The assembly**: read the payload, check its integrity, check availability, assemble. -/
noncomputable def assemble (R : StoredArcState) (D : List Cell) (res : Node11Result) : TargetOutput R D :=
  match res.payload with
  | none => .noPayload res
  | some P =>
    if payloadWellFormed R D P then
      (if h : targetAvailable R D P = true then .assembled res P h else .incomplete res P (missingN R D P) (missingPi R D P))
    else .malformed res P

section Gate
variable (R : StoredArcState) (D : List Cell) (res : Node11Result)

theorem assemble_noPayload (h : res.payload = none) : assemble R D res = .noPayload res := by
  simp only [assemble, h]

theorem assemble_malformed (P : TargetPayload) (hP : res.payload = some P) (h : payloadWellFormed R D P = false) :
    assemble R D res = .malformed res P := by
  simp only [assemble, hP, h, Bool.false_eq_true, ↓reduceIte]

theorem assemble_incomplete (P : TargetPayload) (hP : res.payload = some P) (hwf : payloadWellFormed R D P = true)
    (h : targetAvailable R D P = false) : assemble R D res = .incomplete res P (missingN R D P) (missingPi R D P) := by
  have h' : ¬ targetAvailable R D P = true := by rw [h]; exact Bool.false_ne_true
  simp only [assemble, hP, hwf, ↓reduceIte]
  rw [dite_eq_right h']

theorem assemble_assembled (P : TargetPayload) (hP : res.payload = some P) (hwf : payloadWellFormed R D P = true)
    (h : targetAvailable R D P = true) : assemble R D res = .assembled res P h := by
  simp only [assemble, hP, hwf, ↓reduceIte, h, ↓reduceDIte]

/-- **The source output is retained on every branch.** -/
theorem assemble_src : (assemble R D res).src = res := by
  cases hP : res.payload with
  | none =>
    rw [assemble_noPayload R D res hP]
    rfl
  | some P =>
    cases hwf : payloadWellFormed R D P
    · rw [assemble_malformed R D res P hP hwf]
      rfl
    · cases hok : targetAvailable R D P
      · rw [assemble_incomplete R D res P hP hwf hok]
        rfl
      · rw [assemble_assembled R D res P hP hwf hok]
        rfl

/-- **An interpreted state exists only on the assembled branch**, and it is the assembled record of the payload. -/
theorem assemble_state_some_iff (S : StoredArcState) :
    (assemble R D res).state = some S ↔
      ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
        res.payload = some P ∧ payloadWellFormed R D P = true ∧ S = targetState R D P hok := by
  constructor
  · intro h
    cases hP : res.payload with
    | none =>
      rw [assemble_noPayload R D res hP] at h
      cases h
    | some P =>
      cases hwf : payloadWellFormed R D P
      · rw [assemble_malformed R D res P hP hwf] at h
        cases h
      · cases hok : targetAvailable R D P
        · rw [assemble_incomplete R D res P hP hwf hok] at h
          cases h
        · rw [assemble_assembled R D res P hP hwf hok] at h
          exact ⟨P, hok, rfl, hwf, (Option.some.inj h).symm⟩
  · rintro ⟨P, hok, hP, hwf, rfl⟩
    rw [assemble_assembled R D res P hP hwf hok]
    rfl

theorem assemble_isAssembled_iff :
    (assemble R D res).isAssembled = true ↔ ∃ P, res.payload = some P ∧ payloadWellFormed R D P = true ∧ targetAvailable R D P = true := by
  constructor
  · intro h
    cases hP : res.payload with
    | none =>
      rw [assemble_noPayload R D res hP] at h
      cases h
    | some P =>
      cases hwf : payloadWellFormed R D P
      · rw [assemble_malformed R D res P hP hwf] at h
        cases h
      · cases hok : targetAvailable R D P
        · rw [assemble_incomplete R D res P hP hwf hok] at h
          cases h
        · exact ⟨P, rfl, hwf, hok⟩
  · rintro ⟨P, hP, hwf, hok⟩
    rw [assemble_assembled R D res P hP hwf hok]
    rfl

end Gate

/-! ## The derived domains against the captured domains -/

theorem arcOfState_cell (R : StoredArcState) (e : LatticeHalfEdge) (a : StoredArc) (h : arcOfState R e = some a) : a.cell = e.cell := by
  unfold arcOfState at h
  cases hr : R.recoverRotor2 e.cell with
  | none =>
    rw [hr] at h
    cases h
  | some r =>
    rw [hr, Option.map_some] at h
    rw [← Option.some.inj h]

theorem passCountOf_pos_iff (path : List LatticeHalfEdge) (x : Cell) : 0 < passCountOf path x ↔ ∃ e ∈ path, e.cell = x := by
  unfold passCountOf
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨e, he, hx⟩
    exact ⟨e, he, decide_eq_true_iff.mp hx⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨e, he, decide_eq_true_iff.mpr hx⟩

theorem carrier_targetArcs0_subset (R : StoredArcState) (D : List Cell) (x : Cell) (h : x ∈ carrier (targetArcs0 R D)) :
    x ∈ pathCells (reconstructGamma R D).path := by
  obtain ⟨a, ha, rfl⟩ := (mem_carrier _ x).mp h
  obtain ⟨e, he, hae⟩ := List.mem_filterMap.mp ha
  rw [mem_pathCells]
  exact ⟨e, he, (arcOfState_cell R e a hae).symm⟩

/-- With every prefix state recovered, the cells of the reconstructed arcs are the prefix cells. -/
theorem carrier_targetArcs0_iff (R : StoredArcState) (D : List Cell) (hc : prefixArcsComplete R D = true) (x : Cell) :
    x ∈ carrier (targetArcs0 R D) ↔ x ∈ pathCells (reconstructGamma R D).path := by
  constructor
  · exact carrier_targetArcs0_subset R D x
  · intro h
    obtain ⟨e, he, rfl⟩ := (mem_pathCells _ _).mp h
    unfold prefixArcsComplete at hc
    rw [List.all_eq_true] at hc
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hc e he)
    exact (mem_carrier _ _).mpr ⟨a, List.mem_filterMap.mpr ⟨e, he, ha⟩, arcOfState_cell R e a ha⟩

theorem carrier_replayArcs (r : ReplayResult) (x : Cell) : x ∈ carrier (replayArcs r) ↔ 0 < passCount3 r x := by
  rw [mem_carrier]
  unfold replayArcs passCount3
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact ⟨v, hv, decide_eq_true_iff.mpr rfl⟩
  · rintro ⟨v, hv, hx⟩
    exact ⟨v.arc, List.mem_map.mpr ⟨v, hv, rfl⟩, decide_eq_true_iff.mp hx⟩

/-- **K2**: the derived K2 of the assembled lists is the captured carrier. -/
theorem derivedK2_iff_k2Carrier (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt)
    (hc : prefixArcsComplete R D = true) (x : Cell) :
    x ∈ derivedK2 (targetArcs0 R D) (replayArcs r) (completedArcs rs9) ↔ x ∈ k2Carrier R D r rs9 := by
  rw [mem_derivedK2, mem_k2Carrier, carrier_targetArcs0_iff R D hc, mem_pathCells, carrier_replayArcs, mem_carrier]

/-- **dom(N)**: the derived N domain is the captured node-(10) domain. -/
theorem derivedN_iff_nDomainList (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt)
    (hc : prefixArcsComplete R D = true) (u : Cell) :
    u ∈ derivedN (targetArcs0 R D) (replayArcs r) (completedArcs rs9) ↔ u ∈ nDomainList R D r rs9 := by
  unfold derivedN
  rw [mem_dedup_neighbours_rev, mem_nDomainList_rev]
  constructor
  · rintro (h | ⟨s, hs⟩)
    · exact Or.inl ((derivedK2_iff_k2Carrier R D r rs9 hc u).mp h)
    · exact Or.inr ⟨s, (derivedK2_iff_k2Carrier R D r rs9 hc _).mp hs⟩
  · rintro (h | ⟨s, hs⟩)
    · exact Or.inl ((derivedK2_iff_k2Carrier R D r rs9 hc u).mpr h)
    · exact Or.inr ⟨s, (derivedK2_iff_k2Carrier R D r rs9 hc _).mpr hs⟩

/-- **Π**: the derived Π domain is the captured node-(11) domain. -/
theorem derivedPi_iff_piDomainList (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt)
    (hc : prefixArcsComplete R D = true) (z : Cell) :
    z ∈ derivedPi (targetArcs0 R D) (replayArcs r) (completedArcs rs9) ↔ z ∈ piDomainList R D r rs9 := by
  rw [mem_derivedPi, mem_piDomainList, carrier_targetArcs0_iff R D hc, mem_pathCells, carrier_replayArcs, mem_carrier]
  have h1 : (¬ ∃ e ∈ (reconstructGamma R D).path, e.cell = z) ↔ passCountOf (reconstructGamma R D).path z = 0 := by
    rw [← passCountOf_pos_iff]
    omega
  have h2 : (¬ 0 < passCount3 r z) ↔ passCount3 r z = 0 := by omega
  rw [h1, h2]

/-! ## At an actual return: provenance, correspondence, completion -/

/-- The pipeline's own payload: the node-(6) replay, the node-(5) receipts, the node-(8) exchange collection, the
node-(9) receipts, the node-(10) table and the node-(11) parity output, as the composition computes them. -/
noncomputable def actualPayload (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity) : TargetPayload :=
  ⟨replayGamma3 R D (foldSites R o (siteListOf R D) b), foldSites R o (siteListOf R D) b,
    exchangeCells (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1),
    (node9Run R D o b ov b7 w b9).receipts,
    (visTable R ov (nDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)).1,
    assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
      (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).1⟩

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- Every prefix state carries a recovered arc at an actual return. -/
theorem prefixArcsComplete_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) :
    prefixArcsComplete R D = true := by
  unfold prefixArcsComplete
  rw [List.all_eq_true]
  intro e he
  obtain ⟨_, hon⟩ := (reconstruct_mem hR hb hD e).mp he
  rw [arcOfState_eq hR hD e hon]
  rfl

/-- **Payload provenance**: the public composition's payload is the pipeline's own data. -/
theorem payload_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity) :
    (node11RunOf R D o b ov b7 w b9 b11 w11).payload = some (actualPayload R D o b ov b7 w b9 b11 w11) := by
  have hc := node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  have h : node11RunOf R D o b ov b7 w b9 b11 w11 =
      .processed (.ready (node10Run R D o b ov b7 w b9) (replayGamma3 R D (foldSites R o (siteListOf R D) b))
          (node9Run R D o b ov b7 w b9).receipts
          (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
          (node11Contexts R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts))
        (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11)
        (assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
          (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).1) :=
    (node11RunOf_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11).trans
      (congrArg (fun p => Node11Result.processed p (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11)
          (assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
            (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).1))
        (node11Prepare_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9))
  have h9 : node9Run R D o b ov b7 w b9 =
      .traced (node8Of R D o b ov b7 w) (foldFossils R D (node8Of R D o b ov b7 w).bundle o (node8Of R D o b ov b7 w).sites b9) :=
    node9_of_complete R D o _ hc b9
  have h8 : node8Of R D o b ov b7 w = .complete (node7Run R D o b ov b7 w)
      (exchangeData (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
          (compressedFold R o ov (node7Items R D o b b7) w).1)) :=
    node8_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  exact payload_eq_of _ _ _ _ _ _ _ _ h _ _ _ _ _ _
    (node10Run_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9) _ _ h9 _ _ h8 _ _ _
    (node7Run_actual hR hb hD o ho b hall ov b7 w) _ _ _ _ (node7Prepare_actual hR hb hD o ho b hall)

/-- **Full target-state correspondence**: every assembled record of the public composition's payload realises
the actual return T_{i+2}. Soundness only: no node-(11) budget premise (availability is the given `hok`). -/
theorem targetState_realises (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (P : TargetPayload) (hP : (node11RunOf R D o b ov b7 w b9 b11 w11).payload = some P)
    (hok : targetAvailable R D P = true) :
    RealisesArcs (targetState R D P hok) σ₀ (i + 2) := by
  have hP' := (payload_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11).symm.trans hP
  obtain rfl := Option.some.inj hP'
  have hpc := prefixArcsComplete_actual hR hb hD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext a
    exact propext (arcs_iff hR hb hD a)
  · funext a
    exact propext (completedArcs_iff hR hb hD o ho b hall a)
  · funext a
    exact propext (replayArcs_iff hR hb hD o ho b hall a)
  · funext a
    exact propext (node9_completedArcs_iff hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 a)
  · funext x
    exact passCount_eq hR hb hD x
  · funext x
    exact propext (exchanged_iff' hR hb hD x)
  · funext x
    exact passCount3_eq hR hb hD o ho b hall x
  · funext x
    exact propext (exchangeCells_iff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget x)
  · intro x hx
    have hx' : x ∈ nDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts :=
      (derivedN_iff_nDomainList R D _ _ hpc x).mp ((targetState_nDom R D _ hok x).mp hx)
    rw [targetState_N_eq R D _ hok x hx _ (tableLookup_correct hR hb ov hov _ x hx'), W_returnTime_visited σ₀ hb (i + 2)]
  · intro x hx
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
      (((targetAvailable_iff R D _).mp hok).2 x ((targetState_piDom R D _ hok x).mp hx))
    rw [targetState_π_eq R D _ hok x hx p hp]
    exact node11RunOf_parity_correct hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 x p hp

/-- The assembled record against the actual walker state: the lap-(i+2) fields at T_{i+2}, the second-lap fields
explicitly at T_{i+3}, the partial fields at T_{i+2}. -/
theorem targetState_realises_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (P : TargetPayload) (hP : (node11RunOf R D o b ov b7 w b9 b11 w11).payload = some P)
    (hok : targetAvailable R D P = true) :
    (targetState R D P hok).arcs0 = arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols)
        (OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols) ∧
    (targetState R D P hok).arcsAtt = arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols)
        (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols) ∧
    (targetState R D P hok).arcs1 = arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols)
        (OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols) ∧
    (targetState R D P hok).arcsFos = arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols)
        (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols) ∧
    (targetState R D P hok).c0 = visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols ∧
    (targetState R D P hok).F0 = Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols ∧
    (targetState R D P hok).c1 = visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols ∧
    (targetState R D P hok).F1 = Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols ∧
    (∀ (x : Cell) (hx : (targetState R D P hok).erase.NDom x),
      (targetState R D P hok).N ⟨x, hx⟩ = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited x) ∧
    (∀ (x : Cell) (hx : (targetState R D P hok).erase.PiDom x),
      (targetState R D P hok).π ⟨x, hx⟩ = parity ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) := by
  have hreal := targetState_realises hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 P hP hok
  rw [W_returnTime_symbols σ₀ hb (i + 2), W_returnTime_symbols σ₀ hb (i + 3), W_returnTime_visited σ₀ hb (i + 2)]
  exact ⟨hreal.arcs0, hreal.arcsAtt, hreal.arcs1, hreal.arcsFos, hreal.c0, hreal.F0, hreal.c1, hreal.F1, hreal.N, hreal.π⟩

/-- **Completion**: with adequate node-(11) budgets as well, the public composition assembles — the payload is
well formed and every dependent field is available on the derived domains. -/
theorem assemble_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      (node11RunOf R D o b ov b7 w b9 b11 w11).payload = some P ∧
        assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11) = .assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok ∧
        RealisesArcs (targetState R D P hok) σ₀ (i + 2) := by
  have hP := payload_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11
  have hpc := prefixArcsComplete_actual hR hb hD
  have hwf : payloadWellFormed R D (actualPayload R D o b ov b7 w b9 b11 w11) = true :=
    (payloadWellFormed_iff R D _).mpr ⟨reconstruct_closed hR hb hD, hpc, hall, hall9⟩
  have hok : targetAvailable R D (actualPayload R D o b ov b7 w b9 b11 w11) = true := by
    rw [targetAvailable_iff]
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · show (tableLookup (visTable R ov (nDomainList R D _ _)).1 x).isSome = true
      rw [tableLookup_isSome_iff]
      exact (derivedN_iff_nDomainList R D _ _ hpc x).mp hx
    · have hz' := (derivedPi_iff_piDomainList R D _ _ hpc z).mp hz
      have hcomp := (complete11_iff _ _ _).mp
        (node11RunOf_complete11 hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11) z hz'
      obtain ⟨p, hp⟩ := hcomp
      show (assembledParity11 R _ _ z).isSome = true
      rw [hp]
      rfl
  exact ⟨_, hok, hP, assemble_assembled R D _ _ hP hwf hok,
    targetState_realises hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 _ hP hok⟩

end Actual

/-! ## Accounting and determinism -/

section Accounting
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
  (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
  (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
  (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)

/-- **Assembly adds no event**: the chronological transcript of the assembled pipeline is the node-(11) one,
unchanged — both schedule preparations, both completed folds and every question made before an incomplete
result included. -/
noncomputable def targetChronological : List Event := node11Chronological R D o b ov b7 w b9 b11 w11

theorem targetChronological_eq : targetChronological R D o b ov b7 w b9 b11 w11 = node11Chronological R D o b ov b7 w b9 b11 w11 := rfl

theorem targetChronological_lawful : ∀ ev ∈ targetChronological R D o b ov b7 w b9 b11 w11, ev.Lawful R :=
  node11Chronological_lawful R D o b ov b7 w b9 b11 w11

theorem targetChronological_length :
    (targetChronological R D o b ov b7 w b9 b11 w11).length ≤
      budgetTotal (siteListOf R D) b + eventBudgetX (node7Items R D o b b7) + eventBudgetX (node7Items R D o b b7) +
        budgetTotal (node9Sites R D o b ov b7 w) b9 + (node10Run R D o b ov b7 w b9).domain.length +
        eventBudgetX (node11Items R D (node10Run R D o b ov b7 w b9) b11) +
        eventBudgetX (node11Items R D (node10Run R D o b ov b7 w b9) b11) :=
  node11Chronological_length R D o b ov b7 w b9 b11 w11

end Accounting

section Determinism
variable (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (hprep : ∀ q, Event.query q ∈ node7PrepFootprint R D o b ov b7 → q.AgreesWith R o' ov')
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
  (hfold : ∀ ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2,
    ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w)))
  (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
  (h9 : ∀ q ∈ (node9Run R D o b ov b7 w b9).transcript, q.AgreesRotor R o')
  (h10 : ∀ q ∈ (node10Run R D o b ov b7 w b9).transcript, q.AgreesVis R ov')
include hfold h9 h10

/-- **Output, readiness and interpreted-state determinism**, as consequences of the reviewed `node11_det` and
pure assembly, with its footprint agreements and explicit index/vector transports. -/
theorem assemble_det (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (hprep11 : ∀ q, Event.query q ∈ node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11 → q.AgreesWith R o' ov')
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hfold11 : ∀ ev ∈ (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).2.2,
      ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))
        (expand (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11))) :
    assemble R D (node11RunOf R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)
        (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11)
        (transportVec (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11)) =
      assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11) ∧
    (assemble R D (node11RunOf R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)
        (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11)
        (transportVec (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11))).isAssembled =
      (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)).isAssembled ∧
    (assemble R D (node11RunOf R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)
        (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11)
        (transportVec (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11))).state =
      (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)).state := by
  have hrun := (node11_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11 w11 hfold11).1
  rw [hrun]
  exact ⟨rfl, rfl, rfl⟩

end Determinism

end TurmiteLean.Parity
