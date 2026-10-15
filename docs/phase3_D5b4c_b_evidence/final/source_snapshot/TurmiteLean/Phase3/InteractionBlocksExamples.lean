import TurmiteLean.Phase3.InteractionBlocks
import TurmiteLean.Phase3.RoutingHypergraphExamples
import TurmiteLean.Phase2.LocalSwitchExamples

namespace TurmiteLean.Phase3.InteractionBlocksExamples
open Phase2 SegmentExtraction SequentialRepairing GeometricExamples ReconstructionExamples SwitchExamples

def noSites (F : ExchangedCells) : SiteSelection F := ⟨[],by simp⟩

instance cellDecidableEq (F : ExchangedCells) : DecidableEq F.CellIn :=
  inferInstanceAs (DecidableEq {c : Cell // F.Contains c})

/-- The exact physical configuration of D5a C1, without any marked-curve hypothesis. -/
abbrev c1F : ExchangedCells := ⟨[(0,0),(0,1)],by decide⟩
def c1Old : Configuration := toggle (toggle blank (-1,0)) (-1,1)
def c1X : c1F.CellIn := ⟨(0,0),by decide⟩
def c1Y : c1F.CellIn := ⟨(0,1),by decide⟩
def c1Selection : SiteSelection c1F := ⟨[c1X,c1Y],by decide⟩
def c1Reverse : SiteSelection c1F := ⟨[c1Y,c1X],by decide⟩

instance c1EntryDecidable (p : c1F.Port) : Decidable (IsEntry c1F p) :=
  inferInstanceAs (Decidable (entryFlag c1F p = true))

def c1Length (i : Fin 2) (s : Fin 4) : Nat :=
  if i = 0 then (if s = 0 then 0 else if s = 2 then 8 else 2)
  else (if s = 2 then 0 else if s = 0 then 8 else 2)

def c1Endpoint (i : Fin 2) (s : Fin 4) : c1F.Port :=
  indexedPort c1F ((if i = 0 then 1 else 0) : Fin 2) (if s = 0 then 2 else if s = 2 then 0 else s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem c1_first_returns (i : Fin 2) (s : Fin 4) :
    FirstReturn c1Old c1F (indexedPort c1F i s) (c1Endpoint i s) (c1Length i s) := by
  have hc : ∀ i : Fin 2, ∀ s : Fin 4,
      trajectory c1Old (c1F.global (indexedPort c1F i s)) (c1Length i s) = c1F.global (c1Endpoint i s) ∧
      ∀ k : Fin (c1Length i s), ¬ c1F.Contains (trajectory c1Old (c1F.global (indexedPort c1F i s)) k.val).cell := by decide
  exact ⟨(hc i s).1,fun k hk => (hc i s).2 ⟨k,hk⟩⟩

theorem c1_terminates : Terminates c1Old c1F := by
  intro p
  obtain ⟨i,s,rfl⟩ := indexed_port_cover c1F p
  exact ⟨c1Length i s, (c1_first_returns i s).1 ▸ (c1Endpoint i s).cell.property⟩

def c1ComputedMate (p : c1F.Port) : c1F.Port :=
  c1Endpoint (if p.cell.val = (0,0) then 0 else 1) (Side.enumeration.toFun p.side)

theorem c1_extracted_matching (p : c1F.Port) : (matching c1Old c1F c1_terminates).mate p = c1ComputedMate p := by
  obtain ⟨i,s,rfl⟩ := indexed_port_cover c1F p
  have hc : ∀ i : Fin 2, ∀ s : Fin 4, c1ComputedMate (indexedPort c1F i s) = c1Endpoint i s := by decide
  exact ((segment_endpoint_iff c1Old c1F c1_terminates _ _).mp ⟨_,c1_first_returns i s⟩).trans (hc i s).symm

def c1Entry (i : Fin 4) : EntryPort c1F :=
  if i = 0 then ⟨indexedPort c1F (0 : Fin 2) 0,by decide⟩ else
  if i = 1 then ⟨indexedPort c1F (0 : Fin 2) 2,by decide⟩ else
  if i = 2 then ⟨indexedPort c1F (1 : Fin 2) 1,by decide⟩ else ⟨indexedPort c1F (1 : Fin 2) 3,by decide⟩

def c1Label (p : c1F.Port) : Fin 4 :=
  if p.cell.val = (0,0) then (if p.side = .north then 0 else 1) else (if p.side = .east then 2 else 3)

noncomputable def c1Interval (i : Fin 4) : Interval c1Old c1F c1_terminates :=
  intervalOfEntry c1Old c1F c1_terminates (c1Entry i)

theorem c1_entry_label (i : Fin 4) : c1Label (c1Entry i).val = i := by
  have hc : ∀ i : Fin 4, c1Label (c1Entry i).val = i := by decide
  exact hc i

theorem c1_entry_cover (p : EntryPort c1F) : c1Entry (c1Label p.val) = p := by
  have hc : ∀ i : Fin 2, ∀ s : Fin 4, entryFlag c1F (indexedPort c1F i s) = true →
      c1F.global (c1Entry (c1Label (indexedPort c1F i s))).val = c1F.global (indexedPort c1F i s) := by decide
  obtain ⟨i,s,he⟩ := indexed_port_cover c1F p.val
  apply Subtype.ext
  apply c1F.global_injective
  rw [he]
  exact hc i s (he ▸ p.property)

theorem c1_interval_cover (J : Interval c1Old c1F c1_terminates) :
    J = c1Interval (c1Label (intervalEnd c1Old c1F c1_terminates J).val) :=
  (intervalOfEntry_entry c1Old c1F c1_terminates J).symm.trans
    (congrArg (intervalOfEntry c1Old c1F c1_terminates) (c1_entry_cover _).symm)

theorem c1_intervals_distinct {i j : Fin 4} (distinct : i ≠ j) : c1Interval i ≠ c1Interval j := by
  apply intervals_of_distinct_entries
  intro he
  exact distinct ((c1_entry_label i).symm.trans ((congrArg (fun p : EntryPort c1F => c1Label p.val) he).trans (c1_entry_label j)))

def c1OldNext (i : Fin 4) : Fin 4 := if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 0 else 1
def c1FinalNext (i : Fin 4) : Fin 4 := if i = 0 then 3 else if i = 1 then 2 else if i = 2 then 1 else 0
def c1Parity (i : Fin 4) : Fin 2 := if i = 0 ∨ i = 2 then 0 else 1
def c1FinalLabel (i : Fin 4) : Fin 2 := if i = 0 ∨ i = 3 then 0 else 1

theorem c1_successor_from_physical_pairing (U : Configuration) (f : Fin 4 → Fin 4)
    (physical : ∀ i, c1ComputedMate ((localMatching U c1F).mate (c1Entry i).val) = (c1Entry (f i)).val)
    (i : Fin 4) : currentSuccessor c1Old c1F c1_terminates U (c1Interval i) = c1Interval (f i) := by
  apply bijection_injective (intervalEntryBijection c1Old c1F c1_terminates)
  change intervalEnd c1Old c1F c1_terminates (currentSuccessor _ _ _ U (c1Interval i)) = intervalEnd _ _ _ (c1Interval (f i))
  rw [current_successor_end]
  apply Subtype.ext
  change (matching c1Old c1F c1_terminates).mate ((localMatching U c1F).mate
    (intervalEntry _ _ _ (intervalOfEntry _ _ _ (c1Entry i))).val) =
      (intervalEntry _ _ _ (intervalOfEntry _ _ _ (c1Entry (f i)))).val
  rw [intervalEntry_of_entry, intervalEntry_of_entry, c1_extracted_matching]
  exact physical i

theorem c1_old_successor (i : Fin 4) : currentSuccessor c1Old c1F c1_terminates c1Old (c1Interval i) = c1Interval (c1OldNext i) :=
  c1_successor_from_physical_pairing c1Old c1OldNext (by decide) i

theorem c1_final_successor (i : Fin 4) :
    currentSuccessor c1Old c1F c1_terminates (selectedConfiguration c1Old c1Selection) (c1Interval i) = c1Interval (c1FinalNext i) :=
  c1_successor_from_physical_pairing _ c1FinalNext (by decide) i

noncomputable def c1IntervalLabel (J : Interval c1Old c1F c1_terminates) : Fin 4 :=
  c1Label (intervalEnd c1Old c1F c1_terminates J).val

theorem c1_interval_label (i : Fin 4) : c1IntervalLabel (c1Interval i) = i := by
  change c1Label (intervalEntry _ _ _ (intervalOfEntry _ _ _ (c1Entry i))).val = i
  rw [intervalEntry_of_entry, c1_entry_label]

theorem c1_native_classification (U : Configuration) (next : Fin 4 → Fin 4) (label : Fin 4 → Fin 2)
    (table : ∀ i, currentSuccessor c1Old c1F c1_terminates U (c1Interval i) = c1Interval (next i))
    (preserves : ∀ i, label (next i) = label i)
    (complete : ∀ i j, label i = label j → i = j ∨ next i = j) (i j : Fin 4) :
    CurrentIntervalOrbit c1Old c1F c1_terminates U (c1Interval i) (c1Interval j) ↔ label i = label j := by
  have hs (J : Interval c1Old c1F c1_terminates) :
      label (c1IntervalLabel (currentSuccessor c1Old c1F c1_terminates U J)) = label (c1IntervalLabel J) := by
    obtain ⟨k,hk⟩ : ∃ k, J = c1Interval k := ⟨c1IntervalLabel J,c1_interval_cover J⟩
    rw [hk,table,c1_interval_label,c1_interval_label]
    exact preserves k
  have hp (n : Nat) (J : Interval c1Old c1F c1_terminates) :
      label (c1IntervalLabel (currentIntervalPower c1Old c1F c1_terminates U n J)) = label (c1IntervalLabel J) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [current_interval_power_succ,hs,ih]
  constructor
  · rintro ⟨m,n,he⟩
    have hl := (hp m (c1Interval i)).symm.trans
      ((congrArg (fun J => label (c1IntervalLabel J)) he).trans (hp n (c1Interval j)))
    simpa only [c1_interval_label] using hl
  · intro he
    rcases complete i j he with he | he
    · subst j
      exact current_interval_orbit_refl _ _ _ _ _
    · exact ⟨1,0,(table i).trans (congrArg c1Interval he)⟩

theorem c1_old_orbits (i j : Fin 4) :
    CurrentIntervalOrbit c1Old c1F c1_terminates c1Old (c1Interval i) (c1Interval j) ↔ c1Parity i = c1Parity j :=
  c1_native_classification c1Old c1OldNext c1Parity c1_old_successor (by decide) (by decide) i j

theorem c1_final_orbits (i j : Fin 4) :
    CurrentIntervalOrbit c1Old c1F c1_terminates (selectedConfiguration c1Old c1Selection)
      (c1Interval i) (c1Interval j) ↔ c1FinalLabel i = c1FinalLabel j :=
  c1_native_classification _ c1FinalNext c1FinalLabel c1_final_successor (by decide) (by decide) i j

theorem c1_native_count (U : Configuration) (label : Fin 4 → Fin 2)
    (classification : ∀ i j, CurrentIntervalOrbit c1Old c1F c1_terminates U (c1Interval i) (c1Interval j) ↔ label i = label j)
    (covers : ∀ k : Fin 2, label (if k = 0 then 0 else 1) = k) :
    HasCardinality (CurrentIntervalOrbitClass c1Old c1F c1_terminates U) 2 := by
  refine ⟨Examples.quotientClassification (currentIntervalOrbitSetoid c1Old c1F c1_terminates U)
    (fun J => label (c1IntervalLabel J)) (fun k => c1Interval (if k = 0 then 0 else 1)) ?_ ?_⟩
  · intro J K
    obtain ⟨i,hi⟩ : ∃ i, J = c1Interval i := ⟨c1IntervalLabel J,c1_interval_cover J⟩
    obtain ⟨j,hj⟩ : ∃ j, K = c1Interval j := ⟨c1IntervalLabel K,c1_interval_cover K⟩
    rw [hi,hj,c1_interval_label,c1_interval_label]
    exact classification i j
  · intro k
    rw [c1_interval_label]
    exact covers k

theorem c1_two_old_and_final_orbits :
    HasCardinality (CurrentIntervalOrbitClass c1Old c1F c1_terminates c1Old) 2 ∧
      HasCardinality (CurrentIntervalOrbitClass c1Old c1F c1_terminates (selectedConfiguration c1Old c1Selection)) 2 :=
  ⟨c1_native_count c1Old c1Parity c1_old_orbits (by decide),c1_native_count _ c1FinalLabel c1_final_orbits (by decide)⟩

theorem c1_site_labels :
    siteInterval c1Old c1F c1_terminates c1X false = c1Interval 0 ∧
    siteInterval c1Old c1F c1_terminates c1X true = c1Interval 1 ∧
    siteInterval c1Old c1F c1_terminates c1Y false = c1Interval 2 ∧
    siteInterval c1Old c1F c1_terminates c1Y true = c1Interval 3 := by
  have entryEq (a b : EntryPort c1F) (he : c1F.global a.val = c1F.global b.val) : a = b :=
    Subtype.ext (c1F.global_injective he)
  exact ⟨congrArg (intervalOfEntry c1Old c1F c1_terminates) (entryEq _ _ (by decide)),
    congrArg (intervalOfEntry c1Old c1F c1_terminates) (entryEq _ _ (by decide)),
    congrArg (intervalOfEntry c1Old c1F c1_terminates) (entryEq _ _ (by decide)),
    congrArg (intervalOfEntry c1Old c1F c1_terminates) (entryEq _ _ (by decide))⟩

def c1SelectedX : SelectedSite c1Selection := ⟨c1X,by simp [c1Selection]⟩
def c1SelectedY : SelectedSite c1Selection := ⟨c1Y,by simp [c1Selection]⟩

theorem c1_parallel_sites :
    c1SelectedX ≠ c1SelectedY ∧
      siteVertexOf c1Old c1F c1_terminates c1Old c1Selection (c1SelectedX,false) =
        siteVertexOf c1Old c1F c1_terminates c1Old c1Selection (c1SelectedY,false) ∧
      siteVertexOf c1Old c1F c1_terminates c1Old c1Selection (c1SelectedX,true) =
        siteVertexOf c1Old c1F c1_terminates c1Old c1Selection (c1SelectedY,true) ∧
      siteVertexOf c1Old c1F c1_terminates c1Old c1Selection (c1SelectedX,false) ≠
        siteVertexOf c1Old c1F c1_terminates c1Old c1Selection (c1SelectedX,true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    have bad := congrArg (fun x : SelectedSite c1Selection => x.val.val) he
    have hn : (0,0) ≠ ((0,1) : Cell) := by decide
    exact hn bad
  · change currentIntervalOrbitClass c1Old c1F c1_terminates c1Old (siteInterval _ _ _ c1X false) =
      currentIntervalOrbitClass c1Old c1F c1_terminates c1Old (siteInterval _ _ _ c1Y false)
    rw [c1_site_labels.1,c1_site_labels.2.2.1]
    exact (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mpr ((c1_old_orbits 0 2).mpr (by decide))
  · change currentIntervalOrbitClass c1Old c1F c1_terminates c1Old (siteInterval _ _ _ c1X true) =
      currentIntervalOrbitClass c1Old c1F c1_terminates c1Old (siteInterval _ _ _ c1Y true)
    rw [c1_site_labels.2.1,c1_site_labels.2.2.2]
    exact (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mpr ((c1_old_orbits 1 3).mpr (by decide))
  · intro he
    change currentIntervalOrbitClass c1Old c1F c1_terminates c1Old (siteInterval _ _ _ c1X false) =
      currentIntervalOrbitClass c1Old c1F c1_terminates c1Old (siteInterval _ _ _ c1X true) at he
    have native := (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mp he
    rw [c1_site_labels.1,c1_site_labels.2.1] at native
    have bad := (c1_old_orbits 0 1).mp native
    have hn : c1Parity 0 ≠ c1Parity 1 := by decide
    exact hn bad

theorem c1_one_block (J K : Interval c1Old c1F c1_terminates) :
    blockOf c1Old c1F c1_terminates c1Old c1Selection J = blockOf c1Old c1F c1_terminates c1Old c1Selection K := by
  have edge : blockOf c1Old c1F c1_terminates c1Old c1Selection (c1Interval 1) =
      blockOf c1Old c1F c1_terminates c1Old c1Selection (c1Interval 0) := by
    have he := interaction_factor_invariant c1Old c1F c1_terminates c1Old c1Selection c1SelectedX
      (siteInterval c1Old c1F c1_terminates c1X false)
    change blockOf c1Old c1F c1_terminates c1Old c1Selection
      (intervalEndSwitch c1Old c1F c1_terminates c1X (siteInterval _ _ _ c1X false)) = _ at he
    rw [site_factor_first,c1_site_labels.1,c1_site_labels.2.1] at he
    exact he
  have each (i : Fin 4) : blockOf c1Old c1F c1_terminates c1Old c1Selection (c1Interval i) =
      blockOf c1Old c1F c1_terminates c1Old c1Selection (c1Interval 0) := by
    have hc : ∀ i : Fin 4, c1Parity i = c1Parity 0 ∨ c1Parity i = c1Parity 1 := by decide
    rcases hc i with hi | hi
    · exact congrArg (interactionComponent c1Old c1F c1_terminates c1Old c1Selection)
        ((currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mpr ((c1_old_orbits i 0).mpr hi))
    · exact (congrArg (interactionComponent c1Old c1F c1_terminates c1Old c1Selection)
        ((currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mpr ((c1_old_orbits i 1).mpr hi))).trans edge
  rw [c1_interval_cover J,c1_interval_cover K]
  exact (each _).trans (each _).symm

theorem c1_one_interaction_component : HasCardinality (InteractionComponent c1Old c1F c1_terminates c1Old c1Selection) 1 := by
  refine ⟨⟨fun _ => 0,fun _ => blockOf c1Old c1F c1_terminates c1Old c1Selection (c1Interval 0),?_,?_⟩⟩
  · intro κ
    obtain ⟨J,hJ⟩ := interaction_block_representative _ _ _ _ _ κ
    exact (c1_one_block _ J).trans hJ
  · intro i
    have hc : ∀ i : Fin 1, (0 : Fin 1) = i := by decide
    exact hc i

theorem c1_final_orbit_map_not_injective :
    ∃ O P : CurrentIntervalOrbitClass c1Old c1F c1_terminates (selectedConfiguration c1Old c1Selection),
      O ≠ P ∧ nativeToInteraction c1Old c1F c1_terminates c1Old c1Selection O =
        nativeToInteraction c1Old c1F c1_terminates c1Old c1Selection P := by
  refine ⟨currentIntervalOrbitClass _ _ _ _ (c1Interval 0), currentIntervalOrbitClass _ _ _ _ (c1Interval 1), ?_,c1_one_block _ _⟩
  intro he
  have bad := (c1_final_orbits 0 1).mp ((currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mp he)
  have hn : c1FinalLabel 0 ≠ c1FinalLabel 1 := by decide
  exact hn bad

theorem c1_final_agrees : AgreeOutside c1Old (selectedConfiguration c1Old c1Selection) c1F := by
  intro c hc
  have hx : c ≠ (0,0) := by
    intro he
    subst c
    exact hc (by decide)
  have hy : c ≠ (0,1) := by
    intro he
    subst c
    exact hc (by decide)
  change (SequentialRepairing.singleton (0,1)).switchConfiguration
    ((SequentialRepairing.singleton (0,0)).switchConfiguration c1Old) c = c1Old c
  simp [SequentialRepairing.singleton,ExchangedCells.switchConfiguration,ExchangedCells.Contains,hx,hy]

theorem c1_two_actual_final_curves :
    HasCardinality (c1F.AffectedComponents (selectedConfiguration c1Old c1Selection)) 2 := by
  obtain ⟨e⟩ := c1_two_old_and_final_orbits.2
  exact ⟨(currentIntervalOrbitReconstructionBijection c1Old c1F c1_terminates _ c1_final_agrees).symm.trans e⟩

def c1FactorX (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 1 then 0 else i
def c1FactorY (i : Fin 4) : Fin 4 := if i = 2 then 3 else if i = 3 then 2 else i

theorem c1_factor_from_entries (x : c1F.CellIn) (f : Fin 4 → Fin 4)
    (table : ∀ i, c1F.global (cellEntryMap c1F x (c1Entry i)).val = c1F.global (c1Entry (f i)).val)
    (i : Fin 4) : intervalEndSwitch c1Old c1F c1_terminates x (c1Interval i) = c1Interval (f i) := by
  apply bijection_injective (intervalEntryBijection c1Old c1F c1_terminates)
  change intervalEnd _ _ _ (intervalEndSwitch _ _ _ x (c1Interval i)) = intervalEnd _ _ _ (c1Interval (f i))
  rw [interval_end_switch_end]
  change cellEntryMap c1F x (intervalEntry _ _ _ (intervalOfEntry _ _ _ (c1Entry i))) =
    intervalEntry _ _ _ (intervalOfEntry _ _ _ (c1Entry (f i)))
  rw [intervalEntry_of_entry,intervalEntry_of_entry]
  exact Subtype.ext (c1F.global_injective (table i))

theorem c1_factor_tables (i : Fin 4) :
    intervalEndSwitch c1Old c1F c1_terminates c1X (c1Interval i) = c1Interval (c1FactorX i) ∧
      intervalEndSwitch c1Old c1F c1_terminates c1Y (c1Interval i) = c1Interval (c1FactorY i) :=
  ⟨c1_factor_from_entries c1X c1FactorX (by decide) i,c1_factor_from_entries c1Y c1FactorY (by decide) i⟩

theorem c1_selected_orders_perm : c1Selection.sites.Perm c1Reverse.sites := List.Perm.swap _ _ []

theorem c1_orders_same_permutation_blocks :
    currentSegmentPermutation c1Old c1F c1_terminates (selectedConfiguration c1Old c1Selection) =
      currentSegmentPermutation c1Old c1F c1_terminates (selectedConfiguration c1Old c1Reverse) ∧
    (∀ J K : Interval c1Old c1F c1_terminates,
      blockOf c1Old c1F c1_terminates c1Old c1Selection J = blockOf c1Old c1F c1_terminates c1Old c1Selection K ↔
      blockOf c1Old c1F c1_terminates c1Old c1Reverse J = blockOf c1Old c1F c1_terminates c1Old c1Reverse K) :=
  ⟨selected_bijection_order_independent _ _ _ _ _ _ c1_selected_orders_perm,
    interaction_blocks_order_independent _ _ _ _ _ _ c1_selected_orders_perm⟩

theorem empty_no_components (T U : Configuration)
    (κ : InteractionComponent T empty (empty_terminates T) U (noSites empty)) : False := by
  induction κ using Quotient.inductionOn with
  | h O =>
    induction O using Quotient.inductionOn with
    | h J => exact no_interval_of_empty T empty (empty_terminates T) rfl J

theorem empty_selection_no_edges (F : ExchangedCells) (x : SelectedSite (noSites F)) : False := by
  have hit := x.property
  simp [noSites] at hit

theorem single_blank_fixed_power (n : Nat) (i : Fin 2) :
    currentIntervalPower blank single (blank_terminates single) blank n (singleInterval blank (blank_terminates single) i) =
      singleInterval blank (blank_terminates single) i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [current_interval_power_succ,ih,singleton_blank_before]

theorem single_blank_distinct_base_orbits :
    ¬ CurrentIntervalOrbit blank single (blank_terminates single) blank
      (singleInterval blank (blank_terminates single) 0) (singleInterval blank (blank_terminates single) 1) := by
  rintro ⟨m,n,he⟩
  rw [single_blank_fixed_power,single_blank_fixed_power] at he
  exact intervals_of_distinct_entries _ _ _ _ _ LocalIncidenceExamples.single_visit_distinct he

theorem empty_selection_isolated :
    blockOf blank single (blank_terminates single) blank (noSites single) (singleInterval blank (blank_terminates single) 0) ≠
      blockOf blank single (blank_terminates single) blank (noSites single) (singleInterval blank (blank_terminates single) 1) := by
  intro he
  exact single_blank_distinct_base_orbits ((empty_selection_block_iff_native _ _ _ _ _ rfl _ _).mp he)

def singleCell : single.CellIn := ⟨(0,0),by decide⟩
def singleSelection : SiteSelection single := ⟨[singleCell],by simp⟩
def singleSelected : SelectedSite singleSelection := ⟨singleCell,by simp [singleSelection]⟩

theorem single_join_loop_incidence :
    currentIntervalOrbitClass blank single (blank_terminates single) blank (singleInterval blank (blank_terminates single) 0) ≠
      currentIntervalOrbitClass blank single (blank_terminates single) blank (singleInterval blank (blank_terminates single) 1) ∧
    currentIntervalOrbitClass sharedOld single shared_terminates sharedOld (singleInterval sharedOld shared_terminates 0) =
      currentIntervalOrbitClass sharedOld single shared_terminates sharedOld (singleInterval sharedOld shared_terminates 1) ∧
    SiteAdjacent blank single (blank_terminates single) blank singleSelection
      (currentIntervalOrbitClass blank single (blank_terminates single) blank (singleInterval blank (blank_terminates single) 0))
      (currentIntervalOrbitClass blank single (blank_terminates single) blank (singleInterval blank (blank_terminates single) 1)) ∧
    SiteAdjacent sharedOld single shared_terminates sharedOld singleSelection
      (currentIntervalOrbitClass sharedOld single shared_terminates sharedOld (singleInterval sharedOld shared_terminates 0))
      (currentIntervalOrbitClass sharedOld single shared_terminates sharedOld (singleInterval sharedOld shared_terminates 0)) := by
  have shared : currentIntervalOrbitClass sharedOld single shared_terminates sharedOld (singleInterval sharedOld shared_terminates 0) =
      currentIntervalOrbitClass sharedOld single shared_terminates sharedOld (singleInterval sharedOld shared_terminates 1) :=
    (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mpr ⟨1,0,singleton_shared_before 0⟩
  refine ⟨fun he => single_blank_distinct_base_orbits ((currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mp he),shared,?_,?_⟩
  · exact ⟨singleSelected,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨singleSelected,Or.inl ⟨rfl,shared⟩⟩

def adjacentSelection : SiteSelection adjacent := ⟨[adjX,adjY],by decide⟩
def adjacentSelectedX : SelectedSite adjacentSelection := ⟨adjX,by simp [adjacentSelection]⟩
def adjacentSelectedY : SelectedSite adjacentSelection := ⟨adjY,by simp [adjacentSelection]⟩

theorem adjacent_empty_interval_and_distinct_sites :
    FirstReturn blank adjacent (adjEntry 3).val adjacentEast 0 ∧
      adjInterval 3 ≠ adjInterval 2 ∧ adjacentSelectedX ≠ adjacentSelectedY ∧
      intervalEndSwitch blank adjacent (blank_terminates adjacent) adjY (adjInterval 3) = adjInterval 2 ∧
      blockOf blank adjacent (blank_terminates adjacent) blank adjacentSelection (adjInterval 3) =
        blockOf blank adjacent (blank_terminates adjacent) blank adjacentSelection (adjInterval 2) := by
  refine ⟨adjacent_empty_D.1,adj_intervals_distinct (by decide),?_,adjacent_end_y_table 3,?_⟩
  · intro he
    have hc := congrArg (fun x : SelectedSite adjacentSelection => x.val.val) he
    have hn : (0,0) ≠ ((1,0) : Cell) := by decide
    exact hn hc
  · have hb := interaction_factor_invariant blank adjacent (blank_terminates adjacent) blank adjacentSelection adjacentSelectedY (adjInterval 3)
    change blockOf _ _ _ _ _ (intervalEndSwitch _ _ _ adjY (adjInterval 3)) = _ at hb
    rw [adjacent_end_y_table] at hb
    exact hb.symm

theorem shared_cell_identities_not_collapsed :
    (oldVisitArc blank single (singleEntry 0)).val ≠ (oldVisitArc blank single (singleEntry 1)).val ∧
      blank.arcCell (oldVisitArc blank single (singleEntry 0)).val = blank.arcCell (oldVisitArc blank single (singleEntry 1)).val ∧
      blockOf blank single (blank_terminates single) blank (noSites single) (singleInterval blank (blank_terminates single) 0) ≠
        blockOf blank single (blank_terminates single) blank (noSites single) (singleInterval blank (blank_terminates single) 1) :=
  ⟨(LocalIncidenceExamples.singleton_actual_arcs blank).1,(LocalIncidenceExamples.singleton_actual_arcs blank).2,empty_selection_isolated⟩

def sepX : separated.CellIn := ⟨(0,0),by decide⟩
def sepY : separated.CellIn := ⟨(4,0),by decide⟩
def sepXY : SiteSelection separated := ⟨[sepX,sepY],by decide⟩
def sepYX : SiteSelection separated := ⟨[sepY,sepX],by decide⟩
def sepMixed : Configuration := toggle blank (0,0)

theorem sep_mixed_agrees : AgreeOutside blank sepMixed separated := by
  intro c hc
  have hn : c ≠ (0,0) := by
    intro he
    subst c
    exact hc (by decide)
  exact (SequentialRepairing.singleton (0,0)).unchanged_off_set blank c
    (by simpa [SequentialRepairing.singleton,ExchangedCells.Contains] using hn)

theorem sep_mixed_first_successor :
    currentSuccessor blank separated (blank_terminates separated) sepMixed
      (siteInterval blank separated (blank_terminates separated) sepX false) =
        siteInterval blank separated (blank_terminates separated) sepX true := by
  apply bijection_injective (intervalEntryBijection blank separated (blank_terminates separated))
  change intervalEnd _ _ _ (currentSuccessor _ _ _ _ (siteInterval _ _ _ _ _)) = intervalEnd _ _ _ (siteInterval _ _ _ _ _)
  rw [current_successor_end]
  apply Subtype.ext
  change (matching blank separated (blank_terminates separated)).mate ((localMatching sepMixed separated).mate
    (intervalEntry _ _ _ (intervalOfEntry _ _ _ (cellFirstEntry separated sepX))).val) =
      (intervalEntry _ _ _ (intervalOfEntry _ _ _ (cellSecondEntry separated sepX))).val
  rw [intervalEntry_of_entry,intervalEntry_of_entry,computed_matches_extraction]
  apply separated.global_injective
  decide

theorem sep_mixed_far_fixed (b : Bool) :
    currentSuccessor blank separated (blank_terminates separated) sepMixed
      (siteInterval blank separated (blank_terminates separated) sepY b) =
        siteInterval blank separated (blank_terminates separated) sepY b := by
  apply current_parallel_interval_fixed
  rw [computed_matches_extraction]
  apply separated.global_injective
  cases b <;> decide

theorem sep_mixed_far_not_native :
    ¬ CurrentIntervalOrbit blank separated (blank_terminates separated) sepMixed
      (siteInterval blank separated (blank_terminates separated) sepY false)
      (siteInterval blank separated (blank_terminates separated) sepY true) := by
  have hp (n : Nat) (b : Bool) :
      currentIntervalPower blank separated (blank_terminates separated) sepMixed n (siteInterval _ _ _ sepY b) = siteInterval _ _ _ sepY b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [current_interval_power_succ,ih,sep_mixed_far_fixed]
  rintro ⟨m,n,he⟩
  rw [hp,hp] at he
  exact site_intervals_distinct _ _ _ _ he

/-- Same final product, but opposite orders start with different actual surgery types. -/
theorem orders_same_final_different_first_event :
    currentSegmentPermutation blank separated (blank_terminates separated) (selectedConfiguration sepMixed sepXY) =
      currentSegmentPermutation blank separated (blank_terminates separated) (selectedConfiguration sepMixed sepYX) ∧
    (∀ J K : Interval blank separated (blank_terminates separated),
      blockOf blank separated (blank_terminates separated) sepMixed sepXY J =
        blockOf blank separated (blank_terminates separated) sepMixed sepXY K ↔
      blockOf blank separated (blank_terminates separated) sepMixed sepYX J =
        blockOf blank separated (blank_terminates separated) sepMixed sepYX K) ∧
    LocalSurgery.Split sepMixed (0,0) ∧ LocalSurgery.Join sepMixed (4,0) := by
  have perm : sepXY.sites.Perm sepYX.sites := List.Perm.swap _ _ []
  refine ⟨selected_bijection_order_independent _ _ _ _ _ _ perm,
    interaction_blocks_order_independent _ _ _ _ _ _ perm,?_,?_⟩
  · exact (current_split_iff_interval_orbit blank separated (blank_terminates separated) sepMixed sep_mixed_agrees sepX).mpr
      ⟨1,0,sep_mixed_first_successor⟩
  · intro split
    exact sep_mixed_far_not_native ((current_split_iff_interval_orbit blank separated (blank_terminates separated)
      sepMixed sep_mixed_agrees sepY).mp split)

end TurmiteLean.Phase3.InteractionBlocksExamples
