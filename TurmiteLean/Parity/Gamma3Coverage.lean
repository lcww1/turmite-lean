import TurmiteLean.Parity.Gamma3Bundle
import TurmiteLean.Parity.CompanionCoverage

/-!
# Γ_{i+3} from the captured geometry: confinement, termination, exact coverage, arcs and counts

At an actual return of a block-aligned start realising the record, with a presentation of the old domain, a
correct restricted T_i rotor oracle and the node-(5) execution complete (`AllClosed` of the reviewed fold):

* **availability and compatibility are derived**: every arc of the bundle carries the actual T_{i+2} tile
  (`bundle_tile`, from `arcs_iff` and `completedArcs_sound`), so the bundle is compatible (`bundle_compatible`)
  and the captured T_{i+2} tile at every carrier cell is the actual one (`tileAt_bundle`); the carrier is
  exactly cells(Γ_{i+2}) ∪ cells(A_{i+2}) (`mem_carrier_iff`);
* **the switch on F_{i+2} gives T_{i+3}** on the carrier (`tile3_bundle`: `tiling_lap` at stage i+2 with
  `exchanged_iff'` identifying the reconstructed exchange set with the actual one);
* **confinement**: every cell of Γ_{i+3} lies in the carrier (`gamma3_cell_carrier`, from `gamma3_cells_covered`
  and the exact companion aggregate), so the replay step is the actual frozen step on the whole curve
  (`replay_step_eq`) and no missing-geometry outcome occurs there;
* **termination and exact coverage**: the carrier-derived budget bounds the period (`period_le_gamma3Budget`,
  two directed states per cell), the replay records the itinerary of Γ_{i+3} and closes at its first positive
  return (`replay_period`), so `replayGamma3` is closed with exactly the first directed period recorded
  (`replayGamma3_eq`, `replayGamma3_closed`, `replayGamma3_path`, `replayGamma3_length`), complete entry
  coverage with the actual tiles (`replayGamma3_mem`) and no premature repetition (`replayGamma3_nodup`);
* **arcs and counts**: `replayArcs_iff` — the replay's arcs are exactly `arcsOf (tiling (lapIter (i+3) σ₀))
  (OnGamma (lapIter (i+3) σ₀))`; `passCount3_eq` — one visit per directed entry state equals
  `visitCount (lapIter (i+3) σ₀)` on every cell, zero outside the curve; the walker-state restatements
  through `W_returnTime` (`replayArcs_iff_walker`, `passCount3_eq_walker`);
* **the pipeline** at an actual return replays (`node6_actual`); **determinism** (`receipts_det`, `bundle_det`,
  `carrier_det`, `budget_det`, `replay_det`, `node6_det`, derived in that order for arbitrary oracles from
  agreement on the LEGACY potential fold footprint `node6Transcript` — the companion fold's questions whether
  or not the pipeline ran it; the version from the exact executed transcript, prefix failures included, is
  `node6_det_executed` in `Gamma3Transcript.lean`); **invariance** under duplicate removal (`replay_dedupArcs`) and of the
  mathematical outputs across runs at one return (`replay_outputs_ext`: equal arc sets and counts whatever
  the presentations, budgets and correct oracles — receipt and bundle order may differ).

No oddness and no reflection invariance anywhere. `BlockAligned` supplies the propagated H1 facts inherited
through F_{i+2} and the site construction (`exchanged_iff'`, `sites_sound`, `sites_complete` rest on
`recoverParity2_correct`), finiteness at stage i+3 (`finiteOrigin_iter`) and the return bridge.
-/

namespace TurmiteLean.Parity
open Classical

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-! ## Availability and compatibility, derived -/

/-- Every arc of the prepared bundle carries the actual T_{i+2} tile. -/
theorem bundle_tile (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (a : StoredArc)
    (ha : a ∈ gamma3Bundle R D (foldSites R o (siteListOf R D) b)) : a.tile = tiling (lapIter (i + 2) σ₀) a.cell := by
  unfold gamma3Bundle at ha
  rcases List.mem_append.mp ha with h | h
  · exact arc_tile _ _ a.cell a.corner ((arcs_iff hR hb hD a).mp h)
  · exact arc_tile _ _ a.cell a.corner (completedArcs_sound hR hb hD o ho b a h)

theorem bundle_compatible (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) : Compatible (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) := by
  intro a ha a' ha' h
  rw [bundle_tile hR hb hD o ho b a ha, bundle_tile hR hb hD o ho b a' ha', h]

/-- The carrier is exactly cells(Γ_{i+2}) ∪ cells(A_{i+2}) (the latter under `AllClosed`). -/
theorem mem_carrier_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (x : Cell) :
    x ∈ carrier (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) ↔
      (GammaCell (lapIter (i + 2) σ₀) x ∨ CompanionCell (lapIter (i + 2) σ₀) x) := by
  rw [mem_carrier]
  constructor
  · rintro ⟨a, ha, rfl⟩
    unfold gamma3Bundle at ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨s, hs, _⟩ := (arcs_iff hR hb hD a).mp h
      exact Or.inl ⟨s, hs⟩
    · obtain ⟨s, hs, _⟩ := completedArcs_sound hR hb hD o ho b a h
      exact Or.inr ⟨s, hs⟩
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · refine ⟨⟨x, (tiling (lapIter (i + 2) σ₀) x).corner s⟩, ?_, rfl⟩
      unfold gamma3Bundle
      exact List.mem_append.mpr (Or.inl ((arcs_iff hR hb hD _).mpr ⟨s, hs, rfl⟩))
    · refine ⟨⟨x, (tiling (lapIter (i + 2) σ₀) x).corner s⟩, ?_, rfl⟩
      unfold gamma3Bundle
      exact List.mem_append.mpr (Or.inr (completedArcs_complete hR hb hD o ho b hall _ ⟨s, hs, rfl⟩))

/-- The captured T_{i+2} tile at a carrier cell is the actual one. -/
theorem tileAt_bundle (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (x : Cell) (hx : x ∈ carrier (gamma3Bundle R D (foldSites R o (siteListOf R D) b))) :
    tileAt (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) x = some (tiling (lapIter (i + 2) σ₀) x) := by
  obtain ⟨a, ha, rfl⟩ := (mem_carrier _ x).mp hx
  rw [tileAt_of_compatible _ (bundle_compatible hR hb hD o ho b) a ha, bundle_tile hR hb hD o ho b a ha]

/-- **The switch on F_{i+2} gives the actual T_{i+3} tile** at every carrier cell. -/
theorem tile3_bundle (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (x : Cell) (hx : x ∈ carrier (gamma3Bundle R D (foldSites R o (siteListOf R D) b))) :
    tile3 (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) (exchangeSet2 R D) x =
      some (tiling (lapIter (i + 3) σ₀) x) := by
  rw [tile3_some _ _ x _ (tileAt_bundle hR hb hD o ho b x hx)]
  have e3 : lapIter (i + 3) σ₀ = lapSymbols (lapIter (i + 2) σ₀) := lapIter_succ' (i + 2) σ₀
  rw [e3, tiling_lap]
  unfold exchangeSet2
  by_cases hF : ExchangedOf R (reconstructGamma R D).path x
  · have hx' : Exchanged (lapIter (i + 2) σ₀) x := (exchanged_iff' hR hb hD x).mp hF
    simp only [hF, hx', ↓reduceIte]
  · have hx' : ¬ Exchanged (lapIter (i + 2) σ₀) x := fun h => hF ((exchanged_iff' hR hb hD x).mpr h)
    simp only [hF, hx', ↓reduceIte]

/-! ## Confinement and the replay step on Γ_{i+3} -/

/-- **Confinement**: every cell of Γ_{i+3} lies in the carrier. -/
theorem gamma3_cell_carrier (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (x : Cell)
    (hx : GammaCell (lapIter (i + 3) σ₀) x) : x ∈ carrier (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) := by
  rcases gamma3_cells_covered hR hb hD o ho b hall x hx with ⟨a, ha, hax⟩ | ⟨a, ha, hax⟩
  · exact (mem_carrier _ x).mpr ⟨a, by unfold gamma3Bundle; exact List.mem_append.mpr (Or.inl ha), hax⟩
  · exact (mem_carrier _ x).mpr ⟨a, by unfold gamma3Bundle; exact List.mem_append.mpr (Or.inr ha), hax⟩

theorem onGamma3_carrier (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (e : LatticeHalfEdge)
    (he : OnGamma (lapIter (i + 3) σ₀) e) : e.cell ∈ carrier (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) :=
  gamma3_cell_carrier hR hb hD o ho b hall e.cell ⟨e.side, he⟩

/-- **The replay step is the actual T_{i+3} frozen step** on every state of Γ_{i+3}: no missing geometry there. -/
theorem replay_step_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (e : LatticeHalfEdge)
    (he : OnGamma (lapIter (i + 3) σ₀) e) :
    stepTable (tile3 (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) (exchangeSet2 R D)) e =
      some ((tiling (lapIter (i + 3) σ₀)).curveGraph.Q e) := by
  rw [stepTable_some _ e _ (tile3_bundle hR hb hD o ho b e.cell (onGamma3_carrier hR hb hD o ho b hall e he))]
  rfl

/-! ## Termination: the carrier-derived budget suffices -/

theorem period_le_gamma3Budget (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (lap : Lap (lapIter (i + 3) σ₀)) : lap.length ≤ gamma3Budget (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) := by
  have hmem : ∀ c ∈ (List.range lap.length).map (fun k => (itinerary (lapIter (i + 3) σ₀) k).cell),
      c ∈ carrier (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) := by
    intro c hc
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hc
    rw [← hk]
    exact onGamma3_carrier hR hb hD o ho b hall _ (itinerary_onGamma _ k)
  have hcount : ∀ c, ((List.range lap.length).map (fun k => (itinerary (lapIter (i + 3) σ₀) k).cell)).countP
      (fun c' => decide (c' = c)) ≤ 2 := by
    intro c
    rw [List.countP_map]
    have h := lap.occurrences_eq_visitCount c
    unfold Lap.occurrences visitsBefore at h
    show (List.range lap.length).countP (fun k => decide ((itinerary (lapIter (i + 3) σ₀) k).cell = c)) ≤ 2
    rw [h]
    exact visitCount_le_two _ c
  have := length_le_two_mul _ _ hmem hcount
  rw [List.length_map, List.length_range] at this
  exact this

/-! ## The replay records exactly the first directed period of Γ_{i+3} -/

/-- The actual visit of a directed state at T_{i+3}. -/
noncomputable def visit3 (σ₀ : SymbolField) (i : Nat) (s : LatticeHalfEdge) : Visit :=
  ⟨s, tiling (lapIter (i + 3) σ₀) s.cell⟩

/-- **The replay records the itinerary of Γ_{i+3} and closes at its first positive return.** -/
theorem replay_period (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (lap : Lap (lapIter (i + 3) σ₀)) :
    ∀ (fuel n : Nat) (path : List Visit), n < lap.length → lap.length - n ≤ fuel →
      replayFrom (tile3 (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) (exchangeSet2 R D)) axisEdge fuel
          (itinerary (lapIter (i + 3) σ₀) n) path =
        ⟨.closed, ((segment (lapIter (i + 3) σ₀) n lap.length).map (visit3 σ₀ i)).reverse ++ path⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro n path hn hf
    omega
  | succ fuel ih =>
    intro n path hn hf
    have hon : OnGamma (lapIter (i + 3) σ₀) (itinerary (lapIter (i + 3) σ₀) n) := itinerary_onGamma _ n
    have ht := tile3_bundle hR hb hD o ho b _ (onGamma3_carrier hR hb hD o ho b hall _ hon)
    have hnext : cross ⟨(itinerary (lapIter (i + 3) σ₀) n).cell,
        (tiling (lapIter (i + 3) σ₀) (itinerary (lapIter (i + 3) σ₀) n).cell).mate
          (itinerary (lapIter (i + 3) σ₀) n).side⟩ = itinerary (lapIter (i + 3) σ₀) (n + 1) := rfl
    by_cases hc : n + 1 = lap.length
    · have hclose : itinerary (lapIter (i + 3) σ₀) (n + 1) = axisEdge := by
        rw [hc]
        exact lap.period
      rw [replayFrom_closed _ axisEdge fuel _ path _ ht (by rw [hnext]; exact hclose)]
      have hseg : segment (lapIter (i + 3) σ₀) n lap.length = [itinerary (lapIter (i + 3) σ₀) n] := by
        unfold segment
        rw [show lap.length - n = 1 by omega]
        rfl
      rw [hseg]
      rfl
    · have hn1 : n + 1 < lap.length := by omega
      have hne : itinerary (lapIter (i + 3) σ₀) (n + 1) ≠ axisEdge :=
        lap.not_axis_of_lt (n + 1) (Nat.succ_pos n) hn1
      rw [replayFrom_cont _ axisEdge fuel _ path _ ht (by rw [hnext]; exact hne), hnext,
        ih (n + 1) (⟨itinerary (lapIter (i + 3) σ₀) n,
          tiling (lapIter (i + 3) σ₀) (itinerary (lapIter (i + 3) σ₀) n).cell⟩ :: path) hn1 (by omega),
        segment_cons _ n lap.length hn, List.map_cons, List.reverse_cons, List.append_assoc]
      rfl

/-- **The replay of Γ_{i+3}**: closed, with the first directed period recorded. -/
theorem replayGamma3_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (lap : Lap (lapIter (i + 3) σ₀)) :
    replayGamma3 R D (foldSites R o (siteListOf R D) b) =
      ⟨.closed, ((segment (lapIter (i + 3) σ₀) 0 lap.length).map (visit3 σ₀ i)).reverse⟩ := by
  have h := replay_period hR hb hD o ho b hall lap (gamma3Budget (gamma3Bundle R D (foldSites R o (siteListOf R D) b)))
    0 [] lap.positive (by have := period_le_gamma3Budget hR hb hD o ho b hall lap; omega)
  rw [itinerary_zero, List.append_nil] at h
  exact h

theorem replayGamma3_closed (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) :
    (replayGamma3 R D (foldSites R o (siteListOf R D) b)).outcome = .closed := by
  obtain ⟨lap⟩ := exists_lap (finiteOrigin_iter (i + 3) σ₀ hb.finiteRotorSupport)
  rw [replayGamma3_eq hR hb hD o ho b hall lap]

/-- The recorded path, oldest first, is the itinerary of one period with the actual tiles. -/
theorem replayGamma3_path (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (lap : Lap (lapIter (i + 3) σ₀)) :
    (replayGamma3 R D (foldSites R o (siteListOf R D) b)).path.reverse =
      (List.range lap.length).map (fun k => visit3 σ₀ i (itinerary (lapIter (i + 3) σ₀) k)) := by
  rw [replayGamma3_eq hR hb hD o ho b hall lap]
  show (((segment _ 0 lap.length).map (visit3 σ₀ i)).reverse).reverse = _
  rw [List.reverse_reverse, segment_zero, List.map_map]
  rfl

theorem replayGamma3_length (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (lap : Lap (lapIter (i + 3) σ₀)) :
    (replayGamma3 R D (foldSites R o (siteListOf R D) b)).path.length = lap.length := by
  rw [← List.length_reverse, replayGamma3_path hR hb hD o ho b hall lap, List.length_map, List.length_range]

/-- **Complete entry coverage with the actual tiles**: the recorded visits are exactly the entry half-edges
of Γ_{i+3}, each with the actual T_{i+3} tile at its cell. -/
theorem replayGamma3_mem (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (v : Visit) :
    v ∈ (replayGamma3 R D (foldSites R o (siteListOf R D) b)).path ↔
      (TruchetOrientation.isEntry v.state = true ∧ OnGamma (lapIter (i + 3) σ₀) v.state ∧
        v.tile = tiling (lapIter (i + 3) σ₀) v.state.cell) := by
  obtain ⟨lap⟩ := exists_lap (finiteOrigin_iter (i + 3) σ₀ hb.finiteRotorSupport)
  rw [← List.mem_reverse, replayGamma3_path hR hb hD o ho b hall lap, List.mem_map]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨itinerary_entry _ k, itinerary_onGamma _ k, rfl⟩
  · rintro ⟨he, hon, htile⟩
    obtain ⟨n, hn, hne⟩ := (lap.onGamma_entry_iff v.state he).mp hon
    refine ⟨n, List.mem_range.mpr hn, ?_⟩
    show (⟨itinerary (lapIter (i + 3) σ₀) n, tiling (lapIter (i + 3) σ₀) (itinerary (lapIter (i + 3) σ₀) n).cell⟩ : Visit) = v
    rw [hne, ← htile]

/-- **No premature repetition**: the recorded states are pairwise distinct. -/
theorem replayGamma3_nodup (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) :
    ((replayGamma3 R D (foldSites R o (siteListOf R D) b)).path.map Visit.state).Nodup ∧
      (replayGamma3 R D (foldSites R o (siteListOf R D) b)).path.Nodup := by
  obtain ⟨lap⟩ := exists_lap (finiteOrigin_iter (i + 3) σ₀ hb.finiteRotorSupport)
  have hstates : ((replayGamma3 R D (foldSites R o (siteListOf R D) b)).path.map Visit.state).Nodup := by
    have hrev : ((replayGamma3 R D (foldSites R o (siteListOf R D) b)).path.map Visit.state).reverse.Pairwise
        (fun a b => a ≠ b) := by
      rw [← List.map_reverse, replayGamma3_path hR hb hD o ho b hall lap, List.map_map, List.pairwise_map]
      apply List.pairwise_iff_getElem.mpr
      intro a b ha hb' hab
      rw [List.getElem_range, List.getElem_range]
      intro heq
      have heq' : itinerary (lapIter (i + 3) σ₀) a = itinerary (lapIter (i + 3) σ₀) b := heq
      have := lap.injective a b (by rw [List.length_range] at ha; exact ha)
        (by rw [List.length_range] at hb'; exact hb') heq'
      omega
    show List.Pairwise _ _
    exact List.Pairwise.imp (fun h => Ne.symm h) (List.pairwise_reverse.mp hrev)
  refine ⟨hstates, ?_⟩
  have h' : List.Pairwise (fun a b : Visit => a.state ≠ b.state) (replayGamma3 R D (foldSites R o (siteListOf R D) b)).path :=
    List.pairwise_map.mp hstates
  show List.Pairwise (fun a b : Visit => a ≠ b) _
  exact List.Pairwise.imp (fun hne heq => hne (congrArg Visit.state heq)) h'

/-! ## Registered arcs and pass counts -/

/-- **The replay's arcs are exactly the registered arcs of Γ_{i+3}.** -/
theorem replayArcs_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (a : StoredArc) :
    a ∈ replayArcs (replayGamma3 R D (foldSites R o (siteListOf R D) b)) ↔
      arcsOf (tiling (lapIter (i + 3) σ₀)) (OnGamma (lapIter (i + 3) σ₀)) a := by
  rw [mem_replayArcs]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨_, hon, htile⟩ := (replayGamma3_mem hR hb hD o ho b hall v).mp hv
    refine ⟨v.state.side, hon, ?_⟩
    show v.tile.corner v.state.side = (tiling (lapIter (i + 3) σ₀) v.state.cell).corner v.state.side
    rw [htile]
  · rintro ⟨s, hs, hc⟩
    have hs' : OnGamma (lapIter (i + 3) σ₀)
        ⟨a.cell, arcEntry (oddColour a.cell) (tiling (lapIter (i + 3) σ₀) a.cell) s⟩ :=
      (onGamma_arcEntry _ a.cell s).mpr hs
    have he' : TruchetOrientation.isEntry
        (⟨a.cell, arcEntry (oddColour a.cell) (tiling (lapIter (i + 3) σ₀) a.cell) s⟩ : LatticeHalfEdge) = true := by
      rw [isEntry_eq']
      exact arcEntry_entry _ _ s
    refine ⟨⟨⟨a.cell, arcEntry (oddColour a.cell) (tiling (lapIter (i + 3) σ₀) a.cell) s⟩,
      tiling (lapIter (i + 3) σ₀) a.cell⟩, (replayGamma3_mem hR hb hD o ho b hall _).mpr ⟨he', hs', rfl⟩, ?_⟩
    have hcorner : (tiling (lapIter (i + 3) σ₀) a.cell).corner
        (arcEntry (oddColour a.cell) (tiling (lapIter (i + 3) σ₀) a.cell) s) =
        (tiling (lapIter (i + 3) σ₀) a.cell).corner s := by
      rcases arcEntry_mem (oddColour a.cell) (tiling (lapIter (i + 3) σ₀) a.cell) s with h | h
      · rw [h]
      · rw [h, Tile.partner_same_corner]
    show a = (⟨a.cell, _⟩ : StoredArc)
    rw [hcorner, ← hc]

/-- **Pass counts**: one visit per recorded directed entry state equals the visit count of Γ_{i+3} on every
cell — zero outside the curve, two at a doubly passed cell. -/
theorem passCount3_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (x : Cell) :
    passCount3 (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x = visitCount (lapIter (i + 3) σ₀) x := by
  obtain ⟨lap⟩ := exists_lap (finiteOrigin_iter (i + 3) σ₀ hb.finiteRotorSupport)
  unfold passCount3
  rw [← List.countP_reverse, replayGamma3_path hR hb hD o ho b hall lap, List.countP_map]
  have h := lap.occurrences_eq_visitCount x
  unfold Lap.occurrences visitsBefore at h
  show (List.range lap.length).countP (fun k => decide ((itinerary (lapIter (i + 3) σ₀) k).cell = x)) = _
  rw [h]

/-- The arcs and counts against the actual walker state at T_{i+3}. -/
theorem replayArcs_iff_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (a : StoredArc) :
    a ∈ replayArcs (replayGamma3 R D (foldSites R o (siteListOf R D) b)) ↔
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols)
        (OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols) a := by
  rw [W_returnTime_symbols σ₀ hb (i + 3)]
  exact replayArcs_iff hR hb hD o ho b hall a

theorem passCount3_eq_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (x : Cell) :
    passCount3 (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x =
      visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols x := by
  rw [W_returnTime_symbols σ₀ hb (i + 3)]
  exact passCount3_eq hR hb hD o ho b hall x

/-! ## The pipeline at an actual return -/

/-- At an actual return with the node-(5) execution complete, the pipeline replays. -/
theorem node6_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (hall : AllClosed (foldSites R o (siteListOf R D) b)) :
    node6 R D o b = .replayed (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) (foldSites R o (siteListOf R D) b)
      (replayGamma3 R D (foldSites R o (siteListOf R D) b)) :=
  node6_of_closed_complete R D o b (reconstruct_closed hR hb hD) hall

/-- **Mathematical outputs across runs at one return**: whatever the presentations, budgets and correct
oracles, two complete runs produce the same arc set and the same counts (their receipt and bundle ORDER may
differ). -/
theorem replay_outputs_ext {D' : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (hD' : PresentsOld R D') (o o' : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ho' : RotorOracleCorrect σ₀ hb i R o') (b : Fin (siteListOf R D).length → Nat)
    (b' : Fin (siteListOf R D').length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (hall' : AllClosed (foldSites R o' (siteListOf R D') b')) :
    (∀ a, a ∈ replayArcs (replayGamma3 R D (foldSites R o (siteListOf R D) b)) ↔
      a ∈ replayArcs (replayGamma3 R D' (foldSites R o' (siteListOf R D') b'))) ∧
    (∀ x, passCount3 (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x =
      passCount3 (replayGamma3 R D' (foldSites R o' (siteListOf R D') b')) x) := by
  refine ⟨fun a => ?_, fun x => ?_⟩
  · rw [replayArcs_iff hR hb hD o ho b hall a, replayArcs_iff hR hb hD' o' ho' b' hall' a]
  · rw [passCount3_eq hR hb hD o ho b hall x, passCount3_eq hR hb hD' o' ho' b' hall' x]

end Actual

/-! ## Determinism of the pipeline (operational, for arbitrary oracles), derived in order -/

section Determinism
variable (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat)

theorem receipts_det (h : ∀ q ∈ node6Transcript R D o b, q.AgreesRotor R o') :
    foldSites R o' (siteListOf R D) b = foldSites R o (siteListOf R D) b :=
  foldSites_det R o o' (siteListOf R D) b h

theorem bundle_det (h : ∀ q ∈ node6Transcript R D o b, q.AgreesRotor R o') :
    gamma3Bundle R D (foldSites R o' (siteListOf R D) b) = gamma3Bundle R D (foldSites R o (siteListOf R D) b) := by
  rw [receipts_det R D o o' b h]

theorem carrier_det (h : ∀ q ∈ node6Transcript R D o b, q.AgreesRotor R o') :
    carrier (gamma3Bundle R D (foldSites R o' (siteListOf R D) b)) =
      carrier (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) := by
  rw [bundle_det R D o o' b h]

theorem budget_det (h : ∀ q ∈ node6Transcript R D o b, q.AgreesRotor R o') :
    gamma3Budget (gamma3Bundle R D (foldSites R o' (siteListOf R D) b)) =
      gamma3Budget (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) := by
  unfold gamma3Budget
  rw [carrier_det R D o o' b h]

theorem replay_det (h : ∀ q ∈ node6Transcript R D o b, q.AgreesRotor R o') :
    replayGamma3 R D (foldSites R o' (siteListOf R D) b) = replayGamma3 R D (foldSites R o (siteListOf R D) b) := by
  unfold replayGamma3
  rw [bundle_det R D o o' b h]

/-- **Pipeline determinism against the legacy potential fold footprint**: agreement on every question of the
companion fold `foldSites R o (siteListOf R D) b` gives the same node-(6) output — identical receipts, bundle,
carrier, budget and replay. Scope: the premise ranges over the fold's questions whether or not the pipeline
ran the fold; on a prefix failure it mentions receipts the pipeline never produced. The theorem from the
exact executed transcript, which needs no agreement on a prefix failure, is `node6_det_executed`
(`Gamma3Transcript.lean`). -/
theorem node6_det (h : ∀ q ∈ node6Transcript R D o b, q.AgreesRotor R o') : node6 R D o' b = node6 R D o b := by
  unfold node6
  rw [receipts_det R D o o' b h]

/-- The legacy potential fold footprint is the node-(5) combined transcript of the fold (the replay contributes
no question); it equals the executed transcript when the prefix reconstruction is closed (a sufficient
condition; no converse is proved)
(`node6Executed_eq_legacy`, `Gamma3Transcript.lean`). -/
theorem node6Transcript_eq : node6Transcript R D o b = SiteReceipt.combined (foldSites R o (siteListOf R D) b) := rfl

end Determinism

/-! ## Invariance under duplicate removal -/

/-- Replaying over a deduplicated compatible bundle is the same replay. -/
theorem replay_dedupArcs (l : List StoredArc) (hc : Compatible l) (F : Cell → Prop) (e₀ : LatticeHalfEdge) (fuel : Nat) :
    replay (tile3 (dedupArcs l) F) e₀ fuel = replay (tile3 l F) e₀ fuel :=
  replay_ext _ _ (tile3_ext (dedupArcs l) l F (tileAt_dedupArcs l hc)) e₀ fuel

/-- Two closed replays over membership-equivalent compatible bundles, at any budgets, coincide. -/
theorem replay_eq_of_closed (l l' : List StoredArc) (hc' : Compatible l')
    (hmem : ∀ a, a ∈ l ↔ a ∈ l') (F : Cell → Prop) (e₀ : LatticeHalfEdge) (fuel fuel' : Nat)
    (h : (replay (tile3 l F) e₀ fuel).outcome = .closed) (h' : (replay (tile3 l' F) e₀ fuel').outcome = .closed) :
    replay (tile3 l F) e₀ fuel = replay (tile3 l' F) e₀ fuel' := by
  have hg : ∀ x, tile3 l F x = tile3 l' F x := tile3_ext l l' F (tileAt_ext l l' hc' hmem)
  have hg' : tile3 l F = tile3 l' F := funext hg
  rw [hg'] at h ⊢
  exact replayFrom_closed_fuel_eq _ e₀ fuel fuel' e₀ [] h h'

end TurmiteLean.Parity
