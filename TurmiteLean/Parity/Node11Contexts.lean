import TurmiteLean.Parity.Node10Pipeline

/-!
# Node (11): the target parity domain Π_{i+2} and automatic decision-context generation from captured data

The node-(11) target domain of `M6_DEPENDENCY_GRAPH.md` is Π_{i+2} = cells(Φ_{i+2}) ∖ (cells(Γ_{i+2}) ∪
cells(Γ_{i+3})); its unknown cells are those off the ORIGINAL record's K2 domain (`Node11Domain σ₀ i z :=
PiDomain σ₀ (i+2) z ∧ ¬ K2 σ₀ i z`). Everything is read from captured data — the completed fossil arcs of the
node-(9) receipts `rs9`, the reconstructed Γ_{i+2} path `(reconstructGamma R D).path` and the retained Γ_{i+3}
replay `r` — never from a placeholder record with invented parity fields:

* `piDomainList R D r rs9`: the duplicate-free completed-fossil cells with no occurrence on the reconstructed
  Γ_{i+2} and no pass of the captured Γ_{i+3} replay; `piKnown`/`piUnknown`: the split by the record's own K2 test;
* `fossilVisits rs9`: the recorded visits of the CLOSED receipts, in the receipts' own order; `fossilRole rs9 z`:
  the FIRST recorded fossil visit at `z` — the explicit first-occurrence rule (a fossil cell may be recorded
  several times, in several receipts, through both of its arcs: no count-one argument is imported from Γ_{i+3});
* `node11Context z v := ⟨.node11, z, otherEntry z v.state.side⟩`: the role entry is the selected recorded state,
  the other arc's representative is the other member of the cell's entry pair (`otherEntry`, the reviewed
  orientation machinery); `node11Contexts R D r rs9`: one context per unknown cell, in domain order.

Proved for arbitrary data: membership specifications and provenance (`mem_piDomainList`, `mem_fossilVisits`,
`fossilRole_spec`, `mem_node11Contexts`, `node11Contexts_role`), duplicate-freedom (`piDomainList_nodup`),
that every target cell has a recorded fossil visit (`fossilRole_isSome_of_mem` — the carrier of the completed
arcs is made of recorded visits, so no cell is dropped), exact coverage and one context per unknown cell
(`node11Contexts_map_cell`, `node11Contexts_covers`, `node11Contexts_length`, `node11Contexts_unique_cell`),
the kind and the entry starts (`node11Contexts_kind`, `node11Contexts_start_entry`).

At an actual return (realisation, block alignment, presentation, correct rotor oracle, completed companion
fold) with a sound and complete site list whose fossil traces all closed: the list is exactly `PiDomain σ₀ (i+2)`
(`piDomainList_iff`), the unknown cells exactly `Node11Domain σ₀ i` (`piUnknown_iff`), every recorded fossil
visit is an entry state on a lap-(i+3) fossil with the actual T_{i+3} tile (`fossilVisits_mem_actual`), every
generated context is `ValidContext` (`node11Contexts_valid`), every semantic node-(11) cell is represented
exactly once (`node11Domain_represented`, `node11Domain_unique`), and the selected other arc is correct at
T_{i+3} and — the cell being untouched by laps i, i+1, i+2 — at T_i (`node11Contexts_other_arc`). Validity and
coverage are derived, never assumed. No oddness, reflection invariance or visitedness oracle enters.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The target domain Π_{i+2} from captured data -/

/-- Π_{i+2} from captured data: completed-fossil cells with no occurrence on the reconstructed Γ_{i+2} and no pass of
the captured Γ_{i+3} replay; duplicate-free. -/
noncomputable def piDomainList (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt) : List Cell :=
  (carrier (completedArcs rs9)).filter
    (fun z => decide (passCountOf (reconstructGamma R D).path z = 0 ∧ passCount3 r z = 0))

/-- The known target cells: inside the record's own K2 domain. -/
noncomputable def piKnown (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt) : List Cell :=
  (piDomainList R D r rs9).filter (fun z => decide (R.erase.K2Dom z))

/-- The unknown target cells: outside the record's own K2 domain. -/
noncomputable def piUnknown (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt) : List Cell :=
  (piDomainList R D r rs9).filter (fun z => decide (¬ R.erase.K2Dom z))

section Domain
variable (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt)

theorem mem_piDomainList (z : Cell) :
    z ∈ piDomainList R D r rs9 ↔
      ((∃ a ∈ completedArcs rs9, a.cell = z) ∧ passCountOf (reconstructGamma R D).path z = 0 ∧ passCount3 r z = 0) := by
  unfold piDomainList
  rw [List.mem_filter, mem_carrier, decide_eq_true_iff]

theorem piDomainList_nodup : (piDomainList R D r rs9).Nodup :=
  List.Nodup.sublist List.filter_sublist (carrier_nodup _)

theorem mem_piKnown (z : Cell) : z ∈ piKnown R D r rs9 ↔ (z ∈ piDomainList R D r rs9 ∧ R.erase.K2Dom z) := by
  unfold piKnown
  rw [List.mem_filter, decide_eq_true_iff]

theorem mem_piUnknown (z : Cell) : z ∈ piUnknown R D r rs9 ↔ (z ∈ piDomainList R D r rs9 ∧ ¬ R.erase.K2Dom z) := by
  unfold piUnknown
  rw [List.mem_filter, decide_eq_true_iff]

theorem piKnown_nodup : (piKnown R D r rs9).Nodup :=
  List.Nodup.sublist List.filter_sublist (piDomainList_nodup R D r rs9)

theorem piUnknown_nodup : (piUnknown R D r rs9).Nodup :=
  List.Nodup.sublist List.filter_sublist (piDomainList_nodup R D r rs9)

end Domain

/-! ## Role selection from captured fossil visits: the first-occurrence rule -/

/-- The recorded visits of the closed receipts, in the receipts' own order. -/
def fossilVisits (rs9 : List SiteReceipt) : List Visit :=
  (rs9.filter (fun rc => rc.result.outcome.isClosed)).flatMap (fun rc => rc.result.path)

theorem mem_fossilVisits (rs9 : List SiteReceipt) (v : Visit) :
    v ∈ fossilVisits rs9 ↔ ∃ rc ∈ rs9, rc.result.outcome = .closed ∧ v ∈ rc.result.path := by
  unfold fossilVisits
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨rc, hrc, hv⟩
    obtain ⟨hmem, hcl⟩ := List.mem_filter.mp hrc
    exact ⟨rc, hmem, (CompOutcome.isClosed_iff _).mp hcl, hv⟩
  · rintro ⟨rc, hmem, hcl, hv⟩
    exact ⟨rc, List.mem_filter.mpr ⟨hmem, (CompOutcome.isClosed_iff _).mpr hcl⟩, hv⟩

/-- **The first-occurrence rule**: the first recorded fossil visit at the cell. -/
def fossilRole (rs9 : List SiteReceipt) (z : Cell) : Option Visit :=
  (fossilVisits rs9).find? (fun v => decide (v.state.cell = z))

theorem findSpec {α : Type} (p : α → Bool) : ∀ (l : List α) (a : α), l.find? p = some a → a ∈ l ∧ p a = true
  | [], _, h => by cases h
  | x :: l, a, h => by
    by_cases hx : p x = true
    · rw [List.find?_cons_of_pos hx] at h
      cases h
      exact ⟨List.mem_cons_self .., hx⟩
    · rw [List.find?_cons_of_neg hx] at h
      obtain ⟨hm, hp⟩ := findSpec p l a h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

/-- Selected-role provenance: the selected visit is a recorded fossil visit at the cell. -/
theorem fossilRole_spec (rs9 : List SiteReceipt) (z : Cell) (v : Visit) (h : fossilRole rs9 z = some v) :
    v ∈ fossilVisits rs9 ∧ v.state.cell = z := by
  obtain ⟨hm, hp⟩ := findSpec (fun u : Visit => decide (u.state.cell = z)) (fossilVisits rs9) v h
  exact ⟨hm, decide_eq_true_iff.mp hp⟩

theorem findSome_of_exists {α : Type} (p : α → Bool) : ∀ (l : List α), (∃ x ∈ l, p x = true) → ∃ a, l.find? p = some a
  | [], h => by
    obtain ⟨x, hx, _⟩ := h
    cases hx
  | a :: l, h => by
    by_cases ha : p a = true
    · exact ⟨a, List.find?_cons_of_pos ha⟩
    · rw [List.find?_cons_of_neg ha]
      obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd hpx ha
      · exact findSome_of_exists p l ⟨x, hx', hpx⟩

/-- Every completed-fossil cell carries a recorded visit of a closed receipt. -/
theorem carrier_completed_has_visit (rs9 : List SiteReceipt) (z : Cell) (hz : z ∈ carrier (completedArcs rs9)) :
    ∃ v ∈ fossilVisits rs9, v.state.cell = z := by
  obtain ⟨a, ha, haz⟩ := (mem_carrier _ z).mp hz
  obtain ⟨rc, hrc, hcl, ha'⟩ := (mem_completedArcs rs9 a).mp ha
  obtain ⟨v, hv, rfl⟩ := (SiteReceipt.mem_arcs rc a).mp ha'
  exact ⟨v, (mem_fossilVisits rs9 v).mpr ⟨rc, hrc, hcl, hv⟩, haz⟩

/-- **No target cell is dropped**: every cell of the target domain has a selected role. -/
theorem fossilRole_isSome_of_mem (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt)
    (z : Cell) (hz : z ∈ piDomainList R D r rs9) : ∃ v, fossilRole rs9 z = some v := by
  obtain ⟨⟨a, ha, haz⟩, _, _⟩ := (mem_piDomainList R D r rs9 z).mp hz
  obtain ⟨v, hv, hvz⟩ := carrier_completed_has_visit rs9 z ((mem_carrier _ z).mpr ⟨a, ha, haz⟩)
  exact findSome_of_exists _ (fossilVisits rs9) ⟨v, hv, decide_eq_true_iff.mpr hvz⟩

/-! ## The context factory -/

/-- The context of a selected role visit: kind node 11, its cell, the other member of the entry pair. -/
def node11Context (z : Cell) (v : Visit) : DecisionContext := ⟨.node11, z, otherEntry z v.state.side⟩

/-- **The context factory**: one context per unknown cell, from its selected role. -/
noncomputable def node11Contexts (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt) :
    List DecisionContext :=
  (piUnknown R D r rs9).filterMap (fun z => (fossilRole rs9 z).map (node11Context z))

section Operational
variable (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt)

/-- **Exact membership and provenance.** -/
theorem mem_node11Contexts (ctx : DecisionContext) :
    ctx ∈ node11Contexts R D r rs9 ↔
      ∃ z ∈ piUnknown R D r rs9, ∃ v, fossilRole rs9 z = some v ∧ ctx = node11Context z v := by
  unfold node11Contexts
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨z, hz, hf⟩
    cases hr : fossilRole rs9 z with
    | none =>
      rw [hr] at hf
      cases hf
    | some v =>
      rw [hr, Option.map_some] at hf
      exact ⟨z, hz, v, hr, (Option.some.inj hf).symm⟩
  · rintro ⟨z, hz, v, hr, rfl⟩
    exact ⟨z, hz, by rw [hr]; rfl⟩

theorem node11Contexts_kind (ctx : DecisionContext) (h : ctx ∈ node11Contexts R D r rs9) : ctx.kind = .node11 := by
  obtain ⟨z, _, v, _, rfl⟩ := (mem_node11Contexts R D r rs9 ctx).mp h
  rfl

/-- The cell of a generated context is an unknown target cell. -/
theorem node11Contexts_cell (ctx : DecisionContext) (h : ctx ∈ node11Contexts R D r rs9) :
    ctx.cell ∈ piUnknown R D r rs9 := by
  obtain ⟨z, hz, v, _, rfl⟩ := (mem_node11Contexts R D r rs9 ctx).mp h
  exact hz

/-- **Generated contexts have entry starts.** -/
theorem node11Contexts_start_entry (ctx : DecisionContext) (h : ctx ∈ node11Contexts R D r rs9) :
    TruchetOrientation.isEntry ctx.start = true := by
  obtain ⟨z, _, v, _, rfl⟩ := (mem_node11Contexts R D r rs9 ctx).mp h
  show TruchetOrientation.isEntry ⟨z, otherEntry z v.state.side⟩ = true
  rw [isEntry_eq']
  exact otherEntry_entry z v.state.side

/-- **Selected-role provenance** of a generated context: its role is the first recorded fossil visit at its
cell, and its other side is the other entry-pair member of that visit's side. -/
theorem node11Contexts_role (ctx : DecisionContext) (h : ctx ∈ node11Contexts R D r rs9) :
    ∃ v ∈ fossilVisits rs9, v.state.cell = ctx.cell ∧ fossilRole rs9 ctx.cell = some v ∧
      ctx.other = otherEntry ctx.cell v.state.side := by
  obtain ⟨z, _, v, hr, rfl⟩ := (mem_node11Contexts R D r rs9 ctx).mp h
  obtain ⟨hv, hvz⟩ := fossilRole_spec rs9 z v hr
  exact ⟨v, hv, hvz, hr, rfl⟩

theorem filterMap_roles_cells : ∀ l : List Cell, (∀ z ∈ l, ∃ v, fossilRole rs9 z = some v) →
    (l.filterMap (fun z => (fossilRole rs9 z).map (node11Context z))).map DecisionContext.cell = l
  | [], _ => rfl
  | z :: l, h => by
    obtain ⟨v, hv⟩ := h z (List.mem_cons_self ..)
    have hf' : Option.map (node11Context z) (fossilRole rs9 z) = some (node11Context z v) := by
      rw [hv, Option.map_some]
    simp only [List.filterMap_cons, hf', List.map_cons]
    rw [filterMap_roles_cells l (fun z' hz' => h z' (List.mem_cons_of_mem _ hz'))]
    rfl

/-- **Exact coverage**: the generated contexts' cells are the unknown cells, in order — one context per cell. -/
theorem node11Contexts_map_cell : (node11Contexts R D r rs9).map DecisionContext.cell = piUnknown R D r rs9 :=
  filterMap_roles_cells rs9 _ (fun z hz => fossilRole_isSome_of_mem R D r rs9 z ((mem_piUnknown R D r rs9 z).mp hz).1)

theorem node11Contexts_length : (node11Contexts R D r rs9).length = (piUnknown R D r rs9).length := by
  have h := congrArg List.length (node11Contexts_map_cell R D r rs9)
  rw [List.length_map] at h
  exact h

theorem node11Contexts_covers (z : Cell) (hz : z ∈ piUnknown R D r rs9) : ∃ ctx ∈ node11Contexts R D r rs9, ctx.cell = z := by
  have h := node11Contexts_map_cell R D r rs9
  rw [← h] at hz
  exact List.mem_map.mp hz

theorem node11Contexts_cells_nodup : ((node11Contexts R D r rs9).map DecisionContext.cell).Nodup := by
  rw [node11Contexts_map_cell]
  exact piUnknown_nodup R D r rs9

theorem node11Contexts_cells_pairwise : (node11Contexts R D r rs9).Pairwise (fun c c' => c.cell ≠ c'.cell) :=
  List.pairwise_map.mp (node11Contexts_cells_nodup R D r rs9)

theorem node11Contexts_nodup : (node11Contexts R D r rs9).Nodup := by
  show List.Pairwise _ _
  exact List.Pairwise.imp (fun h heq => h (congrArg DecisionContext.cell heq)) (node11Contexts_cells_pairwise R D r rs9)

theorem node11Contexts_unique_cell (ctx ctx' : DecisionContext) (h : ctx ∈ node11Contexts R D r rs9)
    (h' : ctx' ∈ node11Contexts R D r rs9) (hc : ctx.cell = ctx'.cell) : ctx = ctx' :=
  pairwise_cell_unique _ (node11Contexts_cells_pairwise R D r rs9) ctx h ctx' h' hc

end Operational

/-! ## At an actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- Off the captured Γ_{i+3} replay is off Γ_{i+3}. -/
theorem passCount3_zero_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (z : Cell) :
    passCount3 (replayGamma3 R D (foldSites R o (siteListOf R D) b)) z = 0 ↔ ¬ GammaCells σ₀ (i + 3) z := by
  rw [passCount3_eq hR hb hD o ho b hall z]
  unfold GammaCells
  rw [gammaCell_iff]
  omega

/-- **The target list is exactly Π_{i+2}** = `PiDomain σ₀ (i+2)`. -/
theorem piDomainList_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) (z : Cell) :
    z ∈ piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) ↔ PiDomain σ₀ (i + 2) z := by
  rw [mem_piDomainList, fossilCells_attached hR hb hD o ho b sites hs hc b9 hall9 z,
    passCount3_zero_iff hR hb hD o ho b hall z]
  unfold PiDomain
  rw [gammaCells2_iff_count hR hb hD z]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h3⟩

/-- **The unknown cells are exactly the node-(11) domain.** -/
theorem piUnknown_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) (z : Cell) :
    z ∈ piUnknown R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) ↔ Node11Domain σ₀ i z := by
  rw [mem_piUnknown, piDomainList_iff hR hb hD o ho b hall sites hs hc b9 hall9 z, k2Dom_iff_actual hR z]
  exact Iff.rfl

theorem piKnown_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) (z : Cell) :
    z ∈ piKnown R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) ↔
      (PiDomain σ₀ (i + 2) z ∧ K2 σ₀ i z) := by
  rw [mem_piKnown, piDomainList_iff hR hb hD o ho b hall sites hs hc b9 hall9 z, k2Dom_iff_actual hR z]

/-- **Every recorded fossil visit** of the closed receipts is an entry state on a lap-(i+3) fossil, with the actual
T_{i+3} tile at its cell. -/
theorem fossilVisits_mem_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat) (v : Visit)
    (hv : v ∈ fossilVisits (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) :
    TruchetOrientation.isEntry v.state = true ∧ OnCompanion (lapIter (i + 3) σ₀) v.state ∧
      v.tile = tiling (lapIter (i + 3) σ₀) v.state.cell := by
  obtain ⟨rc, hrc, _, hvp⟩ := (mem_fossilVisits _ v).mp hv
  obtain ⟨hon, htile⟩ := receipt3_path_sound hR hb hD o ho b sites hs b9 rc hrc v hvp
  refine ⟨?_, hon, htile⟩
  obtain ⟨hstart, hres, hsite⟩ := foldFossils_mem R D _ o sites b9 rc hrc
  obtain ⟨_, hent⟩ := hs rc.site.1 rc.site.2 hsite
  rw [hres, hstart, traceFossil_of_entry R D _ o _ hent] at hvp
  rcases traverse3From_entry R D _ o _ _ _ [] v hvp with h0 | h0
  · cases h0
  · rw [h0]
    exact hent

/-- **Every generated context is valid**: its cell is in the node-(11) domain, its role side is a fossil arc at
T_{i+3}, and its other side lies off the role arc at T_{i+3}. -/
theorem node11Contexts_valid (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (ctx : DecisionContext)
    (h : ctx ∈ node11Contexts R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) :
    ValidContext σ₀ i ctx := by
  obtain ⟨z, hz, v, hr, rfl⟩ := (mem_node11Contexts _ _ _ _ ctx).mp h
  obtain ⟨hv, hvz⟩ := fossilRole_spec _ z v hr
  obtain ⟨hent, hon, _⟩ := fossilVisits_mem_actual hR hb hD o ho b sites hs b9 v hv
  have hdom : Node11Domain σ₀ i z := (piUnknown_iff hR hb hD o ho b hall sites hs hc b9 hall9 z).mp hz
  have hent' : entryB (oddColour z) v.state.side = true := by
    rw [← hvz, ← isEntry_eq']
    exact hent
  have hon' : OnCompanion (lapIter (i + 3) σ₀) ⟨z, v.state.side⟩ := by
    rw [← hvz]
    exact hon
  refine ⟨hdom, v.state.side, hon', ?_⟩
  show otherEntry z v.state.side ≠ v.state.side ∧ otherEntry z v.state.side ≠ (tiling (lapIter (i + 3) σ₀) z).mate v.state.side
  exact otherEntry_off_arc z v.state.side hent' _

/-- **Every semantic node-(11) cell is represented** … -/
theorem node11Domain_represented (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (z : Cell) (hz : Node11Domain σ₀ i z) :
    ∃ ctx ∈ node11Contexts R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9), ctx.cell = z :=
  node11Contexts_covers _ _ _ _ z ((piUnknown_iff hR hb hD o ho b hall sites hs hc b9 hall9 z).mpr hz)

/-- … **exactly once.** -/
theorem node11Domain_unique (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt) (z : Cell)
    (ctx ctx' : DecisionContext) (h : ctx ∈ node11Contexts R D r rs9) (h' : ctx' ∈ node11Contexts R D r rs9)
    (hc : ctx.cell = z) (hc' : ctx'.cell = z) : ctx = ctx' :=
  node11Contexts_unique_cell R D r rs9 ctx ctx' h h' (hc.trans hc'.symm)

/-- **The selected arc is the correct other arc**: at T_{i+3} the context's other side is off the selected fossil
role arc, and — the cell being untouched by laps i, i+1, i+2 — the same holds for the T_i tile. (The other arc
may itself be a fossil arc; no claim that it is off the fossils is made.) -/
theorem node11Contexts_other_arc (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (ctx : DecisionContext)
    (h : ctx ∈ node11Contexts R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) :
    ∃ s : Side, AttachedArcs σ₀ (i + 3) ⟨ctx.cell, s⟩ ∧ ctx.other ≠ s ∧
      ctx.other ≠ (tiling (lapIter (i + 3) σ₀) ctx.cell).mate s ∧
      tiling (lapIter i σ₀) ctx.cell = tiling (lapIter (i + 3) σ₀) ctx.cell ∧
      ctx.other ≠ (tiling (lapIter i σ₀) ctx.cell).mate s := by
  obtain ⟨z, hz, v, hr, rfl⟩ := (mem_node11Contexts _ _ _ _ ctx).mp h
  obtain ⟨hv, hvz⟩ := fossilRole_spec _ z v hr
  obtain ⟨hent, hon, _⟩ := fossilVisits_mem_actual hR hb hD o ho b sites hs b9 v hv
  have hdom : Node11Domain σ₀ i z := (piUnknown_iff hR hb hD o ho b hall sites hs hc b9 hall9 z).mp hz
  have hent' : entryB (oddColour z) v.state.side = true := by
    rw [← hvz, ← isEntry_eq']
    exact hent
  have hon' : OnCompanion (lapIter (i + 3) σ₀) ⟨z, v.state.side⟩ := by
    rw [← hvz]
    exact hon
  obtain ⟨hne1, hne2⟩ := otherEntry_off_arc z v.state.side hent' (tiling (lapIter (i + 3) σ₀))
  obtain ⟨_, hne2'⟩ := otherEntry_off_arc z v.state.side hent' (tiling (lapIter i σ₀))
  have htile : tiling (lapIter (i + 3) σ₀) z = tiling (lapIter i σ₀) z :=
    tile_unchanged_of_untouched σ₀ i z (node11_extract σ₀ i z hdom).1
  exact ⟨v.state.side, hon', hne1, hne2, htile.symm, hne2'⟩

end Actual

end TurmiteLean.Parity
