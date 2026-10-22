import TurmiteLean.Parity.PrefixTraversal

/-!
# The reconstruction follows the first directed period of Γ_{i+2} exactly

At an actual return of a block-aligned start realising the record, with any presentation of the old domain:
every state of Γ_{i+2} lies in a presented cell (`onGamma2_mem` — the one-lap confinement
`gammaCells_succ_subset`, cells(Γ_{i+2}) ⊆ cells(Γ_{i+1}) ∪ cells(Φ_i), with the realisation of the two stored
collections), the recovered rotor there is the actual T_{i+2} rotor (K1 through F0 and F1,
`recoverRotor2_eq`), so the local step on a state of Γ_{i+2} is the actual frozen step (`stepOpt_eq_Q`): no
domain failure and no missing geometry occur on the curve. The traversal from the census `axisEdge` therefore
records the itinerary of Γ_{i+2} state by state (`traverse_period`, with the period `Lap (lapIter (i+2) σ₀)`
appearing only in the proof) and closes at the first positive return.

**The budget suffices** (`period_le_budget`): one directed period has `lap.length` states, each in a presented
cell, each cell carrying at most two (`occurrences_eq_visitCount`, `visitCount_le_two`); a list over `D`
with every element counted at most twice has length at most `2 * D.length` (`length_le_two_mul`) — the
conservative presentation-derived bound, duplicates in `D` only loosening it. Hence `reconstructGamma R D`
is closed (`reconstruct_closed`), its recorded path is exactly the first directed period
(`reconstruct_eq`, `reconstruct_path`, `reconstruct_length`), its states are exactly the entry half-edges of
Γ_{i+2} — complete arc coverage (`reconstruct_mem`) — pairwise distinct, so no premature repetition
(`reconstruct_nodup`). No oddness of the return and no reflection symmetry enter.
-/

namespace TurmiteLean.Parity
open Classical

/-- The itinerary states a, …, b − 1, oldest first. -/
noncomputable def segment (σ : SymbolField) (a b : Nat) : List LatticeHalfEdge :=
  (List.range (b - a)).map (fun k => itinerary σ (a + k))

theorem segment_cons (σ : SymbolField) (a b : Nat) (h : a < b) :
    segment σ a b = itinerary σ a :: segment σ (a + 1) b := by
  unfold segment
  have hb : b - a = (b - (a + 1)) + 1 := by omega
  rw [hb, List.range_succ_eq_map, List.map_cons, List.map_map]
  show itinerary σ (a + 0) :: _ = itinerary σ a :: _
  rw [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro k _
  show itinerary σ (a + (k + 1)) = itinerary σ (a + 1 + k)
  rw [show a + (k + 1) = a + 1 + k by omega]

theorem segment_zero (σ : SymbolField) (L : Nat) : segment σ 0 L = (List.range L).map (itinerary σ) := by
  unfold segment
  rw [Nat.sub_zero]
  apply List.map_congr_left
  intro k _
  show itinerary σ (0 + k) = itinerary σ k
  rw [Nat.zero_add]

theorem segment_length (σ : SymbolField) (a b : Nat) : (segment σ a b).length = b - a := by
  unfold segment
  rw [List.length_map, List.length_range]

/-! ## Counting: a list over a presentation with every cell at most twice -/

theorem length_le_two_mul : ∀ (D l : List Cell), (∀ c ∈ l, c ∈ D) →
    (∀ c, l.countP (fun c' => decide (c' = c)) ≤ 2) → l.length ≤ 2 * D.length
  | [], l, hmem, _ => by
    cases l with
    | nil => exact Nat.le_refl 0
    | cons a l => exact absurd (hmem a (List.mem_cons_self ..)) (by intro h; cases h)
  | d :: D, l, hmem, hcount => by
    have hsplit : l.length = l.countP (fun c' => decide (c' = d)) +
        l.countP (fun c' => decide (¬ (decide (c' = d) = true))) :=
      List.length_eq_countP_add_countP (fun c' => decide (c' = d))
    have h1 : l.countP (fun c' => decide (c' = d)) ≤ 2 := hcount d
    have h2 : (l.filter (fun c' => decide (¬ (decide (c' = d) = true)))).length ≤ 2 * D.length := by
      apply length_le_two_mul D
      · intro c hc
        obtain ⟨hcl, hcd⟩ := List.mem_filter.mp hc
        have hcd' : decide (¬ (decide (c = d) = true)) = true := hcd
        have hne : ¬ (decide (c = d) = true) := decide_eq_true_iff.mp hcd'
        rcases List.mem_cons.mp (hmem c hcl) with h | h
        · exact absurd (decide_eq_true_iff.mpr h) hne
        · exact h
      · intro c
        exact Nat.le_trans (List.Sublist.countP_le List.filter_sublist) (hcount c)
    rw [List.countP_eq_length_filter (p := fun c' => decide (¬ (decide (c' = d) = true)))] at hsplit
    simp only [List.length_cons]
    omega

/-! ## The actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- Confinement, from the stored collections: a cell of Γ_{i+2} carries a Γ_{i+1} arc or a Φ_i arc. -/
theorem gamma2_cell_old (hR : RealisesArcs R σ₀ i) (x : Cell) (hx : GammaCell (lapIter (i + 2) σ₀) x) :
    HasArc R.arcs1 x ∨ HasArc R.arcsFos x := by
  have hx' : GammaCells σ₀ (i + 1 + 1) x := hx
  rcases gammaCells_succ_subset σ₀ (i + 1) x hx' with h | h
  · exact Or.inl ((hR.hasArc1_iff x).mpr h)
  · exact Or.inr ((hR.hasArcFos_iff x).mpr h)

theorem gamma2_cell_mem (hR : RealisesArcs R σ₀ i) (hD : PresentsOld R D) (x : Cell)
    (hx : GammaCell (lapIter (i + 2) σ₀) x) : x ∈ D :=
  (hD x).mpr (gamma2_cell_old hR x hx)

/-- Every state of Γ_{i+2} lies in a presented cell. -/
theorem onGamma2_mem (hR : RealisesArcs R σ₀ i) (hD : PresentsOld R D) (e : LatticeHalfEdge)
    (he : OnGamma (lapIter (i + 2) σ₀) e) : e.cell ∈ D :=
  gamma2_cell_mem hR hD e.cell ⟨e.side, he⟩

/-- **On a state of Γ_{i+2} the local step is the actual frozen step** of the T_{i+2} tiling: the presented
cell is material, the recovered rotor is the T_{i+2} rotor, no failure occurs. -/
theorem stepOpt_eq_Q (hR : RealisesArcs R σ₀ i) (hD : PresentsOld R D) (e : LatticeHalfEdge)
    (he : OnGamma (lapIter (i + 2) σ₀) e) :
    stepOpt R D e = some ((tiling (lapIter (i + 2) σ₀)).curveGraph.Q e) := by
  have hcell := onGamma2_mem hR hD e he
  rw [stepOpt_some R D e hcell _ (hR.recoverRotor2_eq e.cell (presented_material hD hcell))]
  rw [← tiling_apply]
  rfl

/-- **The traversal records the itinerary of Γ_{i+2} and closes at the first positive return.** The period
appears only here, as a proof object. -/
theorem traverse_period (hR : RealisesArcs R σ₀ i) (hD : PresentsOld R D)
    (lap : Lap (lapIter (i + 2) σ₀)) :
    ∀ (fuel n : Nat) (path : List LatticeHalfEdge), n < lap.length → lap.length - n ≤ fuel →
      traverseFrom R D axisEdge fuel (itinerary (lapIter (i + 2) σ₀) n) path =
        ⟨.closed, (segment (lapIter (i + 2) σ₀) n lap.length).reverse ++ path⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro n path hn hf
    omega
  | succ fuel ih =>
    intro n path hn hf
    have hon : OnGamma (lapIter (i + 2) σ₀) (itinerary (lapIter (i + 2) σ₀) n) := itinerary_onGamma _ n
    have hcell := onGamma2_mem hR hD _ hon
    have hr := hR.recoverRotor2_eq (itinerary (lapIter (i + 2) σ₀) n).cell (presented_material hD hcell)
    have hnext : cross ⟨(itinerary (lapIter (i + 2) σ₀) n).cell,
        (Tile.ofRotor (oddColour (itinerary (lapIter (i + 2) σ₀) n).cell)
          (rotorOf (lapIter (i + 2) σ₀ (itinerary (lapIter (i + 2) σ₀) n).cell))).mate
          (itinerary (lapIter (i + 2) σ₀) n).side⟩ = itinerary (lapIter (i + 2) σ₀) (n + 1) := by
      rw [← tiling_apply]
      rfl
    by_cases hc : n + 1 = lap.length
    · have hclose : itinerary (lapIter (i + 2) σ₀) (n + 1) = axisEdge := by
        rw [hc]
        exact lap.period
      rw [traverseFrom_closed R D axisEdge fuel _ path hcell _ hr (by rw [hnext]; exact hclose)]
      have hseg : segment (lapIter (i + 2) σ₀) n lap.length = [itinerary (lapIter (i + 2) σ₀) n] := by
        unfold segment
        rw [show lap.length - n = 1 by omega]
        rfl
      rw [hseg]
      rfl
    · have hn1 : n + 1 < lap.length := by omega
      have hne : itinerary (lapIter (i + 2) σ₀) (n + 1) ≠ axisEdge :=
        lap.not_axis_of_lt (n + 1) (Nat.succ_pos n) hn1
      rw [traverseFrom_cont R D axisEdge fuel _ path hcell _ hr (by rw [hnext]; exact hne), hnext,
        ih (n + 1) (itinerary (lapIter (i + 2) σ₀) n :: path) hn1 (by omega),
        segment_cons _ n lap.length hn, List.reverse_cons, List.append_assoc]
      rfl

/-- **The presentation-derived budget bounds the period**: every state of the period lies in a presented
cell and a cell carries at most two states. -/
theorem period_le_budget (hR : RealisesArcs R σ₀ i) (hD : PresentsOld R D) (lap : Lap (lapIter (i + 2) σ₀)) :
    lap.length ≤ budget D := by
  have hmem : ∀ c ∈ (List.range lap.length).map (fun k => (itinerary (lapIter (i + 2) σ₀) k).cell), c ∈ D := by
    intro c hc
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hc
    rw [← hk]
    exact onGamma2_mem hR hD _ (itinerary_onGamma _ k)
  have hcount : ∀ c, ((List.range lap.length).map (fun k => (itinerary (lapIter (i + 2) σ₀) k).cell)).countP
      (fun c' => decide (c' = c)) ≤ 2 := by
    intro c
    rw [List.countP_map]
    have h := lap.occurrences_eq_visitCount c
    unfold Lap.occurrences visitsBefore at h
    show (List.range lap.length).countP (fun k => decide ((itinerary (lapIter (i + 2) σ₀) k).cell = c)) ≤ 2
    rw [h]
    exact visitCount_le_two _ c
  have := length_le_two_mul D _ hmem hcount
  rw [List.length_map, List.length_range] at this
  exact this

/-- **The reconstruction**: closed, with the first directed period recorded. -/
theorem reconstruct_eq (hR : RealisesArcs R σ₀ i) (hD : PresentsOld R D)
    (lap : Lap (lapIter (i + 2) σ₀)) :
    reconstructGamma R D = ⟨.closed, (segment (lapIter (i + 2) σ₀) 0 lap.length).reverse⟩ := by
  have h := traverse_period hR hD lap (budget D) 0 [] lap.positive
    (by have := period_le_budget hR hD lap; omega)
  rw [itinerary_zero, List.append_nil] at h
  exact h

theorem reconstruct_closed (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) :
    (reconstructGamma R D).outcome = .closed := by
  obtain ⟨lap⟩ := exists_lap (finiteOrigin_iter (i + 2) σ₀ hb.finiteRotorSupport)
  rw [reconstruct_eq hR hD lap]

/-- The recorded path, oldest first, is the itinerary of one period. -/
theorem reconstruct_path (hR : RealisesArcs R σ₀ i) (hD : PresentsOld R D)
    (lap : Lap (lapIter (i + 2) σ₀)) :
    (reconstructGamma R D).path.reverse = (List.range lap.length).map (itinerary (lapIter (i + 2) σ₀)) := by
  rw [reconstruct_eq hR hD lap]
  show ((segment _ 0 lap.length).reverse).reverse = _
  rw [List.reverse_reverse, segment_zero]

theorem reconstruct_length (hR : RealisesArcs R σ₀ i) (hD : PresentsOld R D)
    (lap : Lap (lapIter (i + 2) σ₀)) : (reconstructGamma R D).path.length = lap.length := by
  rw [← List.length_reverse, reconstruct_path hR hD lap, List.length_map, List.length_range]

/-- **Complete arc coverage**: the recorded states are exactly the entry half-edges of Γ_{i+2}. -/
theorem reconstruct_mem (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (e : LatticeHalfEdge) :
    e ∈ (reconstructGamma R D).path ↔
      (TruchetOrientation.isEntry e = true ∧ OnGamma (lapIter (i + 2) σ₀) e) := by
  obtain ⟨lap⟩ := exists_lap (finiteOrigin_iter (i + 2) σ₀ hb.finiteRotorSupport)
  rw [← List.mem_reverse, reconstruct_path hR hD lap, List.mem_map]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨itinerary_entry _ k, itinerary_onGamma _ k⟩
  · rintro ⟨he, hon⟩
    obtain ⟨n, hn, hne⟩ := (lap.onGamma_entry_iff e he).mp hon
    exact ⟨n, List.mem_range.mpr hn, hne⟩

/-- **No premature repetition**: the recorded states are pairwise distinct. -/
theorem reconstruct_nodup (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) :
    (reconstructGamma R D).path.Nodup := by
  obtain ⟨lap⟩ := exists_lap (finiteOrigin_iter (i + 2) σ₀ hb.finiteRotorSupport)
  have hrev : (reconstructGamma R D).path.reverse.Pairwise (fun a b => a ≠ b) := by
    rw [reconstruct_path hR hD lap, List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb' hab
    rw [List.getElem_range, List.getElem_range]
    intro heq
    have := lap.injective a b (by rw [List.length_range] at ha; exact ha)
      (by rw [List.length_range] at hb'; exact hb') heq
    omega
  show List.Pairwise _ _
  exact List.Pairwise.imp (fun h => Ne.symm h) (List.pairwise_reverse.mp hrev)

end Actual

end TurmiteLean.Parity
