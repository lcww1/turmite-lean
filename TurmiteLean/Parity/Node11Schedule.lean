import TurmiteLean.Parity.Node11Contexts

/-!
# Node (11): the generated contexts on the reviewed compressed parity interface, and the assembled field

The generated node-(11) contexts are supplied to the UNCHANGED D-aware completion, request schedule, vector
interface and mirror compression (`compressedFold`, `scheduleD`, `decode`/`expand`, `prepFootprint`, with budgets
by position through `itemsOf`/`transportBudgets`): nothing of the tracer, cache or compression is redesigned, the
empty-cache interface is used on the node-(11) list alone, and the earlier node-(7) cache is captured source
material only. The parity-anchor traces follow T_i curves with the ORIGINAL record and the restricted T_i rotor
and visitedness oracles (`lookupTiling R o`, `visitedLookup R.erase ov` inside the reviewed tracer); the T_{i+3}
fossil lookup and the node-(10) table N′ (a T_{i+2} object) play no part in them.

* **The single complement.** Raw trace values and compressed coordinates are T_i curve labels; the node-(11)
  decision bit is `NodeKind.node11.bitOf v = 1 + v` (`node11_bitOf_zero`: raw 0 gives target parity 1;
  `node11_bitOf_one`: raw 1 gives 0), applied EXACTLY ONCE — by `lookupValue`, never again
  (`node11_values_correct`: the returned value v satisfies π′(cell) = 1 + v, so `lookupValue` returns π′).
* **The assembled field** `assembledParity11 R dom rs z`: inside the target list, the known recovery
  `parityAt R z` (= `recoverParity2 R.erase z`, σ_{i+2} mod 2 on the record's K2 domain, the stored π read only
  through its established recovery domain) on the record's K2 cells and the returned decision bit elsewhere;
  `none` outside the list — even a parity recoverable from the old record is never returned outside Π_{i+2}
  (`assembledParity11_off`, `assembledParity11_known`, `assembledParity11_unknown`, `assembledParity11_cases`,
  `assembledParity11_domain`); an exhausted trace has no value and stays `none`. `complete11` CHECKS
  availability at every target cell (`complete11_iff`); nothing is inferred from a constructor.

At an actual return with a sound and complete site list whose fossil traces all closed: the items are valid,
derived from the factory (`node11_items_valid`); for the D-aware compressed interface — odd return index,
reflection invariance, correct visitedness oracle, representative-label correctness (`CompCorrect`, each
coordinate the actual T_i label at its representative's entry; the statement is scoped to the node-(11)
schedule) — every returned value gives the actual σ_{i+2} parity (`node11_values_correct`), every `some` of the
assembled field is correct and lies in Π_{i+2} (`assembledParity11_correct`, `assembledParity11_domain_actual`),
under adequate trace budgets every target cell receives its correct parity and the completion check succeeds
(`assembledParity11_complete`, `complete11_actual`), restated at the actual walker return T_{i+2}
(`assembledParity11_walker`); sufficient budgets exist (`exists_sufficient_budgets11`, from the finiteness of
every T_i component at a return — an existence statement, not a selection rule).
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The single complement -/

theorem node11_bitOf_zero : NodeKind.node11.bitOf 0 = 1 := by decide
theorem node11_bitOf_one : NodeKind.node11.bitOf 1 = 0 := by decide
theorem node11_bitOf (v : Parity) : NodeKind.node11.bitOf v = 1 + v := rfl

/-! ## The assembled field -/

/-- The assembled node-(11) parity on the target list: the known recovery inside the original K2 domain, else the
returned decision bit (the complement applied once, by `lookupValue`); nothing outside the list. -/
noncomputable def assembledParity11 (R : StoredArcState) (dom : List Cell) (rs : List ReceiptDX) (z : Cell) : Option Parity :=
  if z ∈ dom then (if R.erase.K2Dom z then parityAt R z else lookupValue rs z) else none

section Assembled
variable (R : StoredArcState) (dom : List Cell) (rs : List ReceiptDX)

theorem assembledParity11_off (z : Cell) (hz : z ∉ dom) : assembledParity11 R dom rs z = none := by
  simp only [assembledParity11, hz, ↓reduceIte]

theorem assembledParity11_known (z : Cell) (hz : z ∈ dom) (hk : R.erase.K2Dom z) :
    assembledParity11 R dom rs z = parityAt R z := by
  simp only [assembledParity11, hz, hk, ↓reduceIte]

theorem assembledParity11_unknown (z : Cell) (hz : z ∈ dom) (hk : ¬ R.erase.K2Dom z) :
    assembledParity11 R dom rs z = lookupValue rs z := by
  simp only [assembledParity11, hz, hk, ↓reduceIte]

/-- A value comes from the known recovery on a K2 cell of the list or from a returned value off K2. -/
theorem assembledParity11_cases (z : Cell) (p : Parity) (h : assembledParity11 R dom rs z = some p) :
    z ∈ dom ∧ ((R.erase.K2Dom z ∧ parityAt R z = some p) ∨ (¬ R.erase.K2Dom z ∧ lookupValue rs z = some p)) := by
  by_cases hz : z ∈ dom
  · refine ⟨hz, ?_⟩
    by_cases hk : R.erase.K2Dom z
    · rw [assembledParity11_known R dom rs z hz hk] at h
      exact Or.inl ⟨hk, h⟩
    · rw [assembledParity11_unknown R dom rs z hz hk] at h
      exact Or.inr ⟨hk, h⟩
  · rw [assembledParity11_off R dom rs z hz] at h
    cases h

/-- **Nothing outside the list.** -/
theorem assembledParity11_domain (z : Cell) (p : Parity) (h : assembledParity11 R dom rs z = some p) : z ∈ dom :=
  (assembledParity11_cases R dom rs z p h).1

/-- The completion check: a value is available at every target cell. -/
noncomputable def complete11 : Bool := dom.all (fun z => (assembledParity11 R dom rs z).isSome)

theorem complete11_iff : complete11 R dom rs = true ↔ ∀ z ∈ dom, ∃ p, assembledParity11 R dom rs z = some p := by
  unfold complete11
  rw [List.all_eq_true]
  constructor
  · intro h z hz
    exact Option.isSome_iff_exists.mp (h z hz)
  · intro h z hz
    exact Option.isSome_iff_exists.mpr (h z hz)

end Assembled

/-! ## At an actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- The known recovery is the actual σ_{i+2} parity on the record's K2 domain. -/
theorem parityAt_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (z : Cell) (hk : R.erase.K2Dom z) :
    parityAt R z = some (parity (lapIter (i + 2) σ₀ z)) := by
  unfold parityAt
  exact recoverParity2_correct σ₀ hb i R.erase hR.erase_realises z hk

/-- An item list CARRYING the generated node-(11) contexts (in any budgets); `itemsOf ctxs b11` is the
by-position instance. -/
def CarriesNode11 (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt)
    (items : List (DecisionContext × Nat)) : Prop :=
  items.map Prod.fst = node11Contexts R D r rs9

theorem carriesNode11_itemsOf (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt)
    (b11 : Fin (node11Contexts R D r rs9).length → Nat) : CarriesNode11 R D r rs9 (itemsOf (node11Contexts R D r rs9) b11) :=
  itemsOf_fst _ b11

/-- **Validity of the supplied items, derived from the factory.** -/
theorem node11_items_valid (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (items : List (DecisionContext × Nat))
    (hitems : CarriesNode11 R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) items) :
    ∀ x ∈ items, ValidContext σ₀ i x.1 := by
  intro x hx
  have hmem : x.1 ∈ items.map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [hitems] at hmem
  exact node11Contexts_valid hR hb hD o ho b hall sites hs hc b9 hall9 x.1 hmem

/-- **Every returned value gives the actual σ_{i+2} parity by the single complement**: π′(cell) = 1 + v. -/
theorem node11_values_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (items : List (DecisionContext × Nat))
    (hitems : CarriesNode11 R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) items)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∀ v, rc.result.value = some v →
      parity (lapIter (i + 2) σ₀ rc.ctx.cell) = 1 + v := by
  intro rc hrc v hv
  have hdec := compressed_decisions_correct hR hb hi hρ o ho ov hov items
    (node11_items_valid hR hb hD o ho b hall sites hs hc b9 hall9 items hitems) w hw rc hrc v hv
  have hmem : rc.ctx ∈ items.map Prod.fst := node7_receipt_ctx_mem R o ov items w rc hrc
  rw [hitems] at hmem
  have hk : rc.ctx.kind = .node11 := node11Contexts_kind _ _ _ _ rc.ctx hmem
  unfold decisionParity NodeKind.bitOf at hdec
  rw [hk] at hdec
  exact hdec

/-- **Completion under adequate budgets** (the premise is explicit and stays so). -/
theorem node11_values_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (w : Fin (cdim (scheduleD R o ov items)) → Parity)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (compressedFold R o ov items w).1, ∃ v, rc.result.value = some v :=
  compressed_complete hR hb o ho ov items w hbudget

/-- **Correctness of the assembled field**: every `some` is the actual σ_{i+2} parity. -/
theorem assembledParity11_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (items : List (DecisionContext × Nat))
    (hitems : CarriesNode11 R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) items)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w)
    (z : Cell) (p : Parity)
    (h : assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) (compressedFold R o ov items w).1 z = some p) :
    p = parity (lapIter (i + 2) σ₀ z) := by
  rcases (assembledParity11_cases _ _ _ z p h).2 with ⟨hk, hp⟩ | ⟨_, hl⟩
  · rw [parityAt_actual hR hb z hk] at hp
    exact (Option.some.inj hp).symm
  · obtain ⟨rc, hrc, hcell, v, hv, hp⟩ := lookupValue_some _ z p hl
    have hval := node11_values_correct hR hb hi hρ hD o ho ov hov b hall sites hs hc b9 hall9 items hitems w hw rc hrc v hv
    have hmem : rc.ctx ∈ items.map Prod.fst := node7_receipt_ctx_mem R o ov items w rc hrc
    rw [hitems] at hmem
    have hk : rc.ctx.kind = .node11 := node11Contexts_kind _ _ _ _ rc.ctx hmem
    rw [hp, hk, node11_bitOf, ← hcell]
    exact hval.symm

/-- **Every `some` lies in Π_{i+2}**: the claimed domain, and nothing outside it. -/
theorem assembledParity11_domain_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (rs : List ReceiptDX) (z : Cell) (p : Parity)
    (h : assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) rs z = some p) :
    PiDomain σ₀ (i + 2) z :=
  (piDomainList_iff hR hb hD o ho b hall sites hs hc b9 hall9 z).mp (assembledParity11_domain _ _ _ z p h)

/-- **Conditional completeness**: under adequate trace budgets every cell of Π_{i+2} receives its correct σ_{i+2}
parity — the known cells from the record, the unknown ones from their contexts' receipts. -/
theorem assembledParity11_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (items : List (DecisionContext × Nat))
    (hitems : CarriesNode11 R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) items)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (z : Cell) (hz : PiDomain σ₀ (i + 2) z) :
    ∃ p, assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) (compressedFold R o ov items w).1 z = some p ∧
      p = parity (lapIter (i + 2) σ₀ z) := by
  have hzd : z ∈ piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) :=
    (piDomainList_iff hR hb hD o ho b hall sites hs hc b9 hall9 z).mpr hz
  by_cases hk : R.erase.K2Dom z
  · refine ⟨parity (lapIter (i + 2) σ₀ z), ?_, rfl⟩
    rw [assembledParity11_known _ _ _ z hzd hk]
    exact parityAt_actual hR hb z hk
  · have hzu : z ∈ piUnknown R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) :=
      (mem_piUnknown _ _ _ _ z).mpr ⟨hzd, hk⟩
    obtain ⟨ctx, hctx, hcell⟩ := node11Contexts_covers _ _ _ _ z hzu
    have hctx' : ctx ∈ items.map Prod.fst := by
      rw [hitems]
      exact hctx
    obtain ⟨rc, hrc, hrcc⟩ := node7_ctx_has_receipt R o ov items w ctx hctx'
    have hex : ∃ rc' ∈ (compressedFold R o ov items w).1, rc'.ctx.cell = z := ⟨rc, hrc, by rw [hrcc, hcell]⟩
    have hvals := node11_values_complete hR hb o ho ov items w hbudget
    obtain ⟨p, hp⟩ := lookupValue_of_all _ z hex (fun rc' hrc' _ => hvals rc' hrc')
    refine ⟨p, ?_, ?_⟩
    · rw [assembledParity11_unknown _ _ _ z hzd hk]
      exact hp
    · exact assembledParity11_correct hR hb hi hρ hD o ho ov hov b hall sites hs hc b9 hall9 items hitems w hw z p
        (by rw [assembledParity11_unknown _ _ _ z hzd hk]; exact hp)

/-- **The completion check succeeds** under adequate budgets (availability, checked). -/
theorem complete11_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (items : List (DecisionContext × Nat))
    (hitems : CarriesNode11 R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) items)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    complete11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) (compressedFold R o ov items w).1 = true := by
  rw [complete11_iff]
  intro z hz
  obtain ⟨p, hp, _⟩ := assembledParity11_complete hR hb hi hρ hD o ho ov hov b hall sites hs hc b9 hall9 items hitems w hw hbudget z
    ((piDomainList_iff hR hb hD o ho b hall sites hs hc b9 hall9 z).mp hz)
  exact ⟨p, hp⟩

/-- The same against the actual walker state at T_{i+2}. -/
theorem assembledParity11_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (items : List (DecisionContext × Nat))
    (hitems : CarriesNode11 R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) items)
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w)
    (z : Cell) (p : Parity)
    (h : assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) (compressedFold R o ov items w).1 z = some p) :
    p = parity ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols z) := by
  rw [W_returnTime_symbols σ₀ hb (i + 2)]
  exact assembledParity11_correct hR hb hi hρ hD o ho ov hov b hall sites hs hc b9 hall9 items hitems w hw z p h

/-- **Sufficient supplied budgets exist** for any finite context list: every T_i component is finite at a return,
so each normalised start has a minimal period. An existence statement, not a selection rule. -/
theorem exists_sufficient_budgets11 (hb : BlockAligned σ₀) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ctxs : List DecisionContext) :
    ∃ b11 : Fin ctxs.length → Nat,
      ∀ x ∈ itemsOf ctxs b11, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2 := by
  refine ⟨fun k => (Classical.choice (exists_curvePeriod_at_return σ₀ hb i (normalise R o (ctxs[k.1]'k.2).start))).length, ?_⟩
  intro x hx
  obtain ⟨k, hk', hxk⟩ := List.mem_iff_getElem.mp hx
  have hk : k < ctxs.length := by
    rw [itemsOf_length] at hk'
    exact hk'
  have hx' : x = (ctxs[k], (Classical.choice (exists_curvePeriod_at_return σ₀ hb i (normalise R o (ctxs[k]'hk).start))).length) :=
    hxk.symm.trans (itemsOf_getElem ctxs _ k hk)
  rw [hx']
  exact ⟨Classical.choice (exists_curvePeriod_at_return σ₀ hb i _), Nat.le_refl _⟩

end Actual

end TurmiteLean.Parity
