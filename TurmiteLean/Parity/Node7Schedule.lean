import TurmiteLean.Parity.Node7Parity
import TurmiteLean.Parity.MirrorCompression

/-!
# Node (7): the generated contexts on the reviewed compressed parity interface

The generated contexts are supplied to the UNCHANGED D-aware completion, request schedule, vector interface
and mirror compression (`compressedFold`, `scheduleD`, `decode`/`expand`, `prepFootprint`): nothing of the
tracer, cache or compression is redesigned.

* **Budgets by position.** `itemsOf ctxs b7` pairs each context with its budget `b7 : Fin ctxs.length → Nat`
  (`itemsOf_length`, `itemsOf_fst`, `itemsOf_getElem`, `mem_itemsOf`, `itemsOf_mem_fst`; the empty list and the
  dependent indices handled explicitly); `transportBudgets` carries budgets along an equality of context lists
  (`itemsOf_transport`). The receipts of the compressed fold align with the items (`node7_receipts_align`,
  `node7_receipts_ctx`, `node7_receipts_length`, `node7_receipt_getElem`): receipt k carries context k with
  budget k and returns its own value.
* **Returned values by cell.** `lookupValue rs x`: the decision bit (`bitOf` of the value) of the first receipt
  at the cell `x`, `none` when no receipt at `x` has a value (`lookupValue_some`, `lookupValue_of_all`,
  `lookupValue_none_of_absent`).
* **The assembled parity** `assembledParity3 R path2 r rs x`: the known parity where it exists, otherwise — at
  a cell passed once by the replay — the returned value of its context, otherwise `none`. Missing recovery,
  an exhausted trace (no value) and a cell off the captured curve all remain `none`; nothing substitutes zero.

At an actual return (realisation, block alignment — which also supplies the propagated H1 facts —,
presentation, correct rotor oracle, node-(5) execution complete): the items are valid, derived from the context
factory (`node7_items_valid`); for the D-aware compressed interface, with the odd return index, reflection
invariance, the correct visitedness oracle and representative-label correctness (`CompCorrect`): every
returned value is the actual σ_{i+3} parity of its cell (`node7_values_correct`), every `some` of the assembled
parity is correct and lies on Γ_{i+3} (`assembledParity3_correct`, `assembledParity3_domain`), and under
adequate trace budgets every cell of Γ_{i+3} receives its correct parity (`assembledParity3_complete`) —
restated at the actual walker return through `W_returnTime` (`assembledParity3_walker`). The compressed
coordinates remain crossing-parity labels of T_i curves (`CompCorrect`: each coordinate is the actual label at
its representative's entry); they are never per-cell target parities. Inadequate budgets leave values `none`
(`compressed_exhaustion_explicit`); no claim of fewer request events or measured savings is made.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Budgets by position -/

/-- Pair each context with its budget by position. -/
def itemsOf : (ctxs : List DecisionContext) → (Fin ctxs.length → Nat) → List (DecisionContext × Nat)
  | [], _ => []
  | c :: rest, b => (c, b ⟨0, Nat.succ_pos _⟩) :: itemsOf rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)

theorem itemsOf_nil (b : Fin ([] : List DecisionContext).length → Nat) : itemsOf [] b = [] := rfl

theorem itemsOf_cons (c : DecisionContext) (rest : List DecisionContext) (b : Fin (c :: rest).length → Nat) :
    itemsOf (c :: rest) b = (c, b ⟨0, Nat.succ_pos _⟩) :: itemsOf rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := rfl

theorem itemsOf_length : ∀ (ctxs : List DecisionContext) (b : Fin ctxs.length → Nat), (itemsOf ctxs b).length = ctxs.length
  | [], _ => rfl
  | c :: rest, b => by
    rw [itemsOf_cons, List.length_cons, itemsOf_length rest]
    rfl

/-- The items list the contexts in order. -/
theorem itemsOf_fst : ∀ (ctxs : List DecisionContext) (b : Fin ctxs.length → Nat), (itemsOf ctxs b).map Prod.fst = ctxs
  | [], _ => rfl
  | c :: rest, b => by
    rw [itemsOf_cons, List.map_cons, itemsOf_fst rest]

/-- **Exact alignment by position**: the k-th item is the k-th context with the k-th budget. -/
theorem itemsOf_getElem : ∀ (ctxs : List DecisionContext) (b : Fin ctxs.length → Nat) (k : Nat) (hk : k < ctxs.length),
    (itemsOf ctxs b)[k]'(by rw [itemsOf_length]; exact hk) = (ctxs[k], b ⟨k, hk⟩)
  | [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, b, k + 1, hk =>
    itemsOf_getElem rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) k (Nat.lt_of_succ_lt_succ hk)

theorem mem_itemsOf (ctxs : List DecisionContext) (b : Fin ctxs.length → Nat) (x : DecisionContext × Nat)
    (h : x ∈ itemsOf ctxs b) : x.1 ∈ ctxs := by
  rw [← itemsOf_fst ctxs b]
  exact List.mem_map.mpr ⟨x, h, rfl⟩

/-- Every context has its item. -/
theorem itemsOf_mem_fst (ctxs : List DecisionContext) (b : Fin ctxs.length → Nat) (c : DecisionContext) (hc : c ∈ ctxs) :
    ∃ x ∈ itemsOf ctxs b, x.1 = c := by
  have h := itemsOf_fst ctxs b
  rw [← h] at hc
  exact List.mem_map.mp hc

/-- Transport of budgets along an equality of context lists. -/
def transportBudgets {ctxs ctxs' : List DecisionContext} (h : ctxs' = ctxs) (b : Fin ctxs.length → Nat) :
    Fin ctxs'.length → Nat :=
  fun k => b (Fin.cast (congrArg List.length h) k)

theorem itemsOf_transport {ctxs ctxs' : List DecisionContext} (h : ctxs' = ctxs) (b : Fin ctxs.length → Nat) :
    itemsOf ctxs' (transportBudgets h b) = itemsOf ctxs b := by
  subst h
  rfl

/-! ## Receipt alignment with the compressed fold -/

section Align
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (items : List (DecisionContext × Nat)) (w : Fin (cdim (scheduleD R o ov items)) → Parity)

theorem node7_receipts_align : (compressedFold R o ov items w).1.map (fun rc => (rc.ctx, rc.fuel)) = items :=
  receiptsDX_align R o ov _ items CurveCache.empty

theorem node7_receipts_ctx : (compressedFold R o ov items w).1.map (fun rc => rc.ctx) = items.map Prod.fst := by
  have h := node7_receipts_align R o ov items w
  have h2 := congrArg (fun l => l.map Prod.fst) h
  simp only [List.map_map] at h2
  exact h2

theorem node7_receipts_length : (compressedFold R o ov items w).1.length = items.length := by
  have h := congrArg List.length (node7_receipts_align R o ov items w)
  rw [List.length_map] at h
  exact h

/-- Every receipt's context is a supplied context, and every supplied context has a receipt. -/
theorem node7_receipt_ctx_mem (rc : ReceiptDX) (h : rc ∈ (compressedFold R o ov items w).1) : rc.ctx ∈ items.map Prod.fst := by
  rw [← node7_receipts_ctx R o ov items w]
  exact List.mem_map.mpr ⟨rc, h, rfl⟩

theorem node7_ctx_has_receipt (c : DecisionContext) (hc : c ∈ items.map Prod.fst) :
    ∃ rc ∈ (compressedFold R o ov items w).1, rc.ctx = c := by
  have h := node7_receipts_ctx R o ov items w
  rw [← h] at hc
  exact List.mem_map.mp hc

end Align

/-- **Exact alignment by position** for budgets supplied by position: receipt k carries context k with
budget k. -/
theorem node7_receipt_getElem (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctxs : List DecisionContext) (b7 : Fin ctxs.length → Nat)
    (w : Fin (cdim (scheduleD R o ov (itemsOf ctxs b7))) → Parity) (k : Nat) (hk : k < ctxs.length) :
    ((compressedFold R o ov (itemsOf ctxs b7) w).1[k]'(by rw [node7_receipts_length, itemsOf_length]; exact hk)).ctx = ctxs[k] ∧
    ((compressedFold R o ov (itemsOf ctxs b7) w).1[k]'(by rw [node7_receipts_length, itemsOf_length]; exact hk)).fuel =
      b7 ⟨k, hk⟩ := by
  have h := node7_receipts_align R o ov (itemsOf ctxs b7) w
  have hk' : k < ((compressedFold R o ov (itemsOf ctxs b7) w).1.map (fun rc => (rc.ctx, rc.fuel))).length := by
    rw [h, itemsOf_length]
    exact hk
  have hget : ((compressedFold R o ov (itemsOf ctxs b7) w).1.map (fun rc => (rc.ctx, rc.fuel)))[k]'hk' =
      (itemsOf ctxs b7)[k]'(by rw [itemsOf_length]; exact hk) := by
    simp only [h]
  rw [List.getElem_map, itemsOf_getElem ctxs b7 k hk] at hget
  exact ⟨congrArg Prod.fst hget, congrArg Prod.snd hget⟩

/-! ## Returned values by cell and the assembled parity -/

/-- The decision bit returned for the first receipt at a cell. -/
def lookupValue : List ReceiptDX → Cell → Option Parity
  | [], _ => none
  | rc :: rs, x => if rc.ctx.cell = x then rc.result.value.map rc.ctx.kind.bitOf else lookupValue rs x

theorem lookupValue_some : ∀ (rs : List ReceiptDX) (x : Cell) (p : Parity), lookupValue rs x = some p →
    ∃ rc ∈ rs, rc.ctx.cell = x ∧ ∃ v, rc.result.value = some v ∧ p = rc.ctx.kind.bitOf v
  | [], x, p, h => by
    cases h
  | rc :: rs, x, p, h => by
    by_cases hx : rc.ctx.cell = x
    · have h' : rc.result.value.map rc.ctx.kind.bitOf = some p := by
        have hx' : (rc.ctx.cell = x) = True := eq_true hx
        simp only [lookupValue, hx', ↓reduceIte] at h
        exact h
      cases hv : rc.result.value with
      | none =>
        rw [hv] at h'
        cases h'
      | some v =>
        rw [hv, Option.map_some] at h'
        exact ⟨rc, List.mem_cons_self .., hx, v, hv, (Option.some.inj h').symm⟩
    · have hx' : (rc.ctx.cell = x) = False := eq_false hx
      simp only [lookupValue, hx', ↓reduceIte] at h
      obtain ⟨rc', hrc', hcell, v, hv, hp⟩ := lookupValue_some rs x p h
      exact ⟨rc', List.mem_cons_of_mem _ hrc', hcell, v, hv, hp⟩

/-- When some receipt is at the cell and every receipt at the cell has a value, a value is returned. -/
theorem lookupValue_of_all : ∀ (rs : List ReceiptDX) (x : Cell), (∃ rc ∈ rs, rc.ctx.cell = x) →
    (∀ rc ∈ rs, rc.ctx.cell = x → ∃ v, rc.result.value = some v) → ∃ p, lookupValue rs x = some p
  | [], x, hex, _ => by
    obtain ⟨rc, h, _⟩ := hex
    cases h
  | rc :: rs, x, hex, hall => by
    by_cases hx : rc.ctx.cell = x
    · obtain ⟨v, hv⟩ := hall rc (List.mem_cons_self ..) hx
      have hx' : (rc.ctx.cell = x) = True := eq_true hx
      refine ⟨rc.ctx.kind.bitOf v, ?_⟩
      simp only [lookupValue, hx', ↓reduceIte, hv, Option.map_some]
    · have hx' : (rc.ctx.cell = x) = False := eq_false hx
      have hex' : ∃ rc' ∈ rs, rc'.ctx.cell = x := by
        obtain ⟨rc', hrc', hc⟩ := hex
        rcases List.mem_cons.mp hrc' with h | h
        · subst h
          exact absurd hc hx
        · exact ⟨rc', h, hc⟩
      obtain ⟨p, hp⟩ := lookupValue_of_all rs x hex' (fun rc' hrc' hc => hall rc' (List.mem_cons_of_mem _ hrc') hc)
      refine ⟨p, ?_⟩
      simp only [lookupValue, hx', ↓reduceIte]
      exact hp

theorem lookupValue_none_of_absent : ∀ (rs : List ReceiptDX) (x : Cell), (∀ rc ∈ rs, rc.ctx.cell ≠ x) →
    lookupValue rs x = none
  | [], _, _ => rfl
  | rc :: rs, x, h => by
    have hx' : (rc.ctx.cell = x) = False := eq_false (h rc (List.mem_cons_self ..))
    simp only [lookupValue, hx', ↓reduceIte]
    exact lookupValue_none_of_absent rs x (fun rc' hrc' => h rc' (List.mem_cons_of_mem _ hrc'))

/-- **The assembled parity** on the captured Γ_{i+3}: the known branches, else the returned decision bit at a
cell passed once, else nothing. -/
noncomputable def assembledParity3 (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult)
    (rs : List ReceiptDX) (x : Cell) : Option Parity :=
  match knownParity3 R path2 r x with
  | some p => some p
  | none => if passCount3 r x = 1 then lookupValue rs x else none

theorem assembledParity3_known (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult) (rs : List ReceiptDX)
    (x : Cell) (p : Parity) (h : knownParity3 R path2 r x = some p) : assembledParity3 R path2 r rs x = some p := by
  simp only [assembledParity3, h]

theorem assembledParity3_unknown (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult) (rs : List ReceiptDX)
    (x : Cell) (h : knownParity3 R path2 r x = none) (h1 : passCount3 r x = 1) :
    assembledParity3 R path2 r rs x = lookupValue rs x := by
  have h1' : (passCount3 r x = 1) = True := eq_true h1
  simp only [assembledParity3, h, h1', ↓reduceIte]

theorem assembledParity3_off (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult) (rs : List ReceiptDX)
    (x : Cell) (h : knownParity3 R path2 r x = none) (h1 : ¬ passCount3 r x = 1) :
    assembledParity3 R path2 r rs x = none := by
  have h1' : (passCount3 r x = 1) = False := eq_false h1
  simp only [assembledParity3, h, h1', ↓reduceIte]

/-- A value comes from the known branches or from a returned value at a cell passed once. -/
theorem assembledParity3_cases (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult) (rs : List ReceiptDX)
    (x : Cell) (p : Parity) (h : assembledParity3 R path2 r rs x = some p) :
    knownParity3 R path2 r x = some p ∨ (knownParity3 R path2 r x = none ∧ passCount3 r x = 1 ∧ lookupValue rs x = some p) := by
  cases hk : knownParity3 R path2 r x with
  | some q =>
    rw [assembledParity3_known R path2 r rs x q hk] at h
    exact Or.inl h
  | none =>
    by_cases h1 : passCount3 r x = 1
    · rw [assembledParity3_unknown R path2 r rs x hk h1] at h
      exact Or.inr ⟨rfl, h1, h⟩
    · rw [assembledParity3_off R path2 r rs x hk h1] at h
      cases h

/-! ## At an actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- An item list CARRYING the generated contexts: its first components are exactly the factory's list (in any
budgets). `itemsOf ctxs b7` is the by-position instance (`itemsOf_fst`). -/
def CarriesNode7 (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (items : List (DecisionContext × Nat)) : Prop :=
  items.map Prod.fst = node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))

theorem carriesNode7_itemsOf (o : {c : Cell // ¬ R.Material c} → Rotor) (b : Fin (siteListOf R D).length → Nat)
    (b7 : Fin (node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))).length → Nat) :
    CarriesNode7 R D o b (itemsOf (node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))) b7) :=
  itemsOf_fst _ b7

/-- **Validity of the supplied items, derived from the context factory.** -/
theorem node7_items_valid (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (items : List (DecisionContext × Nat)) (hitems : CarriesNode7 R D o b items) :
    ∀ x ∈ items, ValidContext σ₀ i x.1 := by
  intro x hx
  have hmem : x.1 ∈ items.map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [hitems] at hmem
  exact node7Contexts_valid hR hb hD o ho b hall x.1 hmem

/-- **Every returned value is the actual σ_{i+3} parity of its context's cell** (the D-aware compressed
interface's decision correctness, instantiated with the derived validity; the node-7 decision bit is the
value itself). -/
theorem node7_values_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (items : List (DecisionContext × Nat)) (hitems : CarriesNode7 R D o b items)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∀ v, rc.result.value = some v →
      parity (lapIter (i + 3) σ₀ rc.ctx.cell) = v := by
  intro rc hrc v hv
  have hdec := compressed_decisions_correct hR hb hi hρ o ho ov hov items (node7_items_valid hR hb hD o ho b hall items hitems)
    w hw rc hrc v hv
  have hmem : rc.ctx ∈ items.map Prod.fst := node7_receipt_ctx_mem R o ov items w rc hrc
  rw [hitems] at hmem
  have hk : rc.ctx.kind = .node7 := node7Contexts_kind _ _ _ rc.ctx hmem
  unfold decisionParity at hdec
  rw [hk] at hdec
  exact hdec

/-- **Completion under adequate budgets** (the premise is explicit and stays so). -/
theorem node7_values_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (w : Fin (cdim (scheduleD R o ov items)) → Parity)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∃ v, rc.result.value = some v :=
  compressed_complete hR hb o ho ov items w hbudget

/-- **Correctness of the assembled parity**: every `some` is the actual σ_{i+3} parity. -/
theorem assembledParity3_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (items : List (DecisionContext × Nat)) (hitems : CarriesNode7 R D o b items)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w) (x : Cell) (p : Parity)
    (h : assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (compressedFold R o ov items w).1 x = some p) :
    p = parity (lapIter (i + 3) σ₀ x) := by
  rcases assembledParity3_cases _ _ _ _ x p h with hk | ⟨_, _, hl⟩
  · exact knownParity3_correct hR hb hD o ho b hall x p hk
  · obtain ⟨rc, hrc, hcell, v, hv, hp⟩ := lookupValue_some _ x p hl
    have hval := node7_values_correct hR hb hi hρ hD o ho ov hov b hall items hitems w hw rc hrc v hv
    have hmem : rc.ctx ∈ items.map Prod.fst := node7_receipt_ctx_mem R o ov items w rc hrc
    rw [hitems] at hmem
    have hk : rc.ctx.kind = .node7 := node7Contexts_kind _ _ _ rc.ctx hmem
    rw [hp, hk, ← hcell]
    exact hval.symm

/-- Every `some` of the assembled parity lies on Γ_{i+3}: the claimed domain. -/
theorem assembledParity3_domain (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (rs : List ReceiptDX)
    (x : Cell) (p : Parity)
    (h : assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) rs x = some p) :
    GammaCell (lapIter (i + 3) σ₀) x := by
  rcases assembledParity3_cases _ _ _ _ x p h with hk | ⟨_, h1, _⟩
  · exact knownParity3_domain hR hb hD o ho b hall x p hk
  · rw [gammaCell_iff, ← passCount3_eq hR hb hD o ho b hall x, h1]
    decide

/-- **Conditional completeness**: under adequate trace budgets every cell of Γ_{i+3} receives its correct
σ_{i+3} parity. -/
theorem assembledParity3_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (items : List (DecisionContext × Nat)) (hitems : CarriesNode7 R D o b items)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (x : Cell) (hx : GammaCell (lapIter (i + 3) σ₀) x) :
    ∃ p, assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (compressedFold R o ov items w).1 x = some p ∧ p = parity (lapIter (i + 3) σ₀ x) := by
  rcases knownParity3_or_context hR hb hD o ho b hall x hx with ⟨p, hp⟩ | ⟨ctx, hctx, hcell⟩
  · exact ⟨p, assembledParity3_known _ _ _ _ x p hp, knownParity3_correct hR hb hD o ho b hall x p hp⟩
  · have hnone : knownParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x = none := by
      rw [← hcell]
      exact knownParity3_none_of_context _ _ _ ctx hctx
    have h1 : passCount3 (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x = 1 := by
      rw [← hcell]
      exact (node7Contexts_cell _ _ _ ctx hctx).1
    have hctx' : ctx ∈ items.map Prod.fst := by
      rw [hitems]
      exact hctx
    obtain ⟨rc, hrc, hrcc⟩ := node7_ctx_has_receipt R o ov items w ctx hctx'
    have hex : ∃ rc' ∈ (compressedFold R o ov items w).1, rc'.ctx.cell = x :=
      ⟨rc, hrc, by rw [hrcc, hcell]⟩
    have hvals := node7_values_complete hR hb o ho ov items w hbudget
    obtain ⟨p, hp⟩ := lookupValue_of_all _ x hex (fun rc' hrc' _ => hvals rc' hrc')
    refine ⟨p, ?_, ?_⟩
    · rw [assembledParity3_unknown _ _ _ _ x hnone h1]
      exact hp
    · exact assembledParity3_correct hR hb hi hρ hD o ho ov hov b hall items hitems w hw x p
        (by rw [assembledParity3_unknown _ _ _ _ x hnone h1]; exact hp)

/-- The same against the actual walker state at T_{i+3}. -/
theorem assembledParity3_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (items : List (DecisionContext × Nat)) (hitems : CarriesNode7 R D o b items)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w) (x : Cell) (p : Parity)
    (h : assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (compressedFold R o ov items w).1 x = some p) :
    p = parity ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols x) := by
  rw [W_returnTime_symbols σ₀ hb (i + 3)]
  exact assembledParity3_correct hR hb hi hρ hD o ho ov hov b hall items hitems w hw x p h

end Actual

end TurmiteLean.Parity
