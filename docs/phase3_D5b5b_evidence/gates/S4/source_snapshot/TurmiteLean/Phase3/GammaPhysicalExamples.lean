import TurmiteLean.Phase3.GammaStarExamples

namespace TurmiteLean.Phase3.GammaPhysicalExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing GeometricExamples ReconstructionExamples
open InteractionBlocksExamples GammaStarExamples

/-- Finite table helper; every table/coverage premise is discharged by a physical frame below. -/
theorem finite_native_classification (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (U : Configuration)
    {n k : Nat} (point : Fin n → Interval T F h) (index : Interval T F h → Fin n)
    (cover : ∀ J, point (index J) = J) (index_point : ∀ i, index (point i) = i)
    (next : Fin n → Fin n) (colour : Fin n → Fin k)
    (table : ∀ i, currentSuccessor T F h U (point i) = point (next i))
    (preserves : ∀ i, colour (next i) = colour i)
    (complete : ∀ i j, colour i = colour j → i = j ∨ next i = j ∨ next (next i) = j ∨ next (next (next i)) = j)
    (i j : Fin n) : CurrentIntervalOrbit T F h U (point i) (point j) ↔ colour i = colour j := by
  have hs (J : Interval T F h) : colour (index (currentSuccessor T F h U J)) = colour (index J) := by
    calc
      colour (index (currentSuccessor T F h U J)) = colour (index (currentSuccessor T F h U (point (index J)))) :=
        congrArg (fun L => colour (index L)) (congrArg (currentSuccessor T F h U) (cover J).symm)
      _ = colour (next (index J)) := by rw [table,index_point]
      _ = colour (index J) := preserves _
  have hp (m : Nat) (J : Interval T F h) : colour (index (currentIntervalPower T F h U m J)) = colour (index J) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [current_interval_power_succ,hs,ih]
  constructor
  · rintro ⟨m,l,he⟩
    have hc := (hp m (point i)).symm.trans ((congrArg (fun J => colour (index J)) he).trans (hp l (point j)))
    simpa only [index_point] using hc
  · intro hc
    rcases complete i j hc with he | he | he | he
    · subst j
      exact current_interval_orbit_refl T F h U _
    · exact ⟨1,0,(table i).trans (congrArg point he)⟩
    · refine ⟨2,0,?_⟩
      change currentSuccessor T F h U (currentSuccessor T F h U (point i)) = point j
      rw [table,table]
      exact congrArg point he
    · refine ⟨3,0,?_⟩
      change currentSuccessor T F h U (currentSuccessor T F h U (currentSuccessor T F h U (point i))) = point j
      rw [table,table,table]
      exact congrArg point he

abbrev tripleF : ExchangedCells := ⟨[(0,0),(0,1),(0,2)],by decide⟩
def tripleOld : Configuration := toggle (toggle (toggle (toggle blank (-1,0)) (-1,1)) (1,1)) (1,2)
def tripleCell (i : Fin 3) : tripleF.CellIn := (indexedPort tripleF i 0).cell

def tripleLength (i : Fin 3) (s : Fin 4) : Nat :=
  if i = 0 then (if s = 0 then 0 else if s = 3 then 2 else 7)
  else if i = 1 then (if s = 0 ∨ s = 2 then 0 else 2)
  else (if s = 2 then 0 else if s = 1 then 2 else 7)

def tripleEndpoint (i : Fin 3) (s : Fin 4) : tripleF.Port :=
  if i = 0 then
    if s = 0 then indexedPort tripleF (1 : Fin 3) 2 else
    if s = 1 then indexedPort tripleF (2 : Fin 3) 0 else
    if s = 2 then indexedPort tripleF (2 : Fin 3) 3 else indexedPort tripleF (1 : Fin 3) 3
  else if i = 1 then
    if s = 0 then indexedPort tripleF (2 : Fin 3) 2 else
    if s = 1 then indexedPort tripleF (2 : Fin 3) 1 else
    if s = 2 then indexedPort tripleF (0 : Fin 3) 0 else indexedPort tripleF (0 : Fin 3) 3
  else
    if s = 0 then indexedPort tripleF (0 : Fin 3) 1 else
    if s = 1 then indexedPort tripleF (1 : Fin 3) 1 else
    if s = 2 then indexedPort tripleF (1 : Fin 3) 0 else indexedPort tripleF (0 : Fin 3) 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem triple_first_returns (i : Fin 3) (s : Fin 4) :
    FirstReturn tripleOld tripleF (indexedPort tripleF i s) (tripleEndpoint i s) (tripleLength i s) := by
  have hc : ∀ i : Fin 3, ∀ s : Fin 4,
      trajectory tripleOld (tripleF.global (indexedPort tripleF i s)) (tripleLength i s) = tripleF.global (tripleEndpoint i s) ∧
      ∀ m : Fin (tripleLength i s), ¬ tripleF.Contains (trajectory tripleOld (tripleF.global (indexedPort tripleF i s)) m.val).cell := by decide
  exact ⟨(hc i s).1,fun m hm => (hc i s).2 ⟨m,hm⟩⟩

theorem triple_terminates : Terminates tripleOld tripleF := by
  intro p
  obtain ⟨i,s,rfl⟩ := indexed_port_cover tripleF p
  exact ⟨tripleLength i s,(triple_first_returns i s).1 ▸ (tripleEndpoint i s).cell.property⟩

def tripleComputedMate (p : tripleF.Port) : tripleF.Port :=
  tripleEndpoint (if p.cell.val = (0,0) then 0 else if p.cell.val = (0,1) then 1 else 2) (Side.enumeration.toFun p.side)

theorem triple_extracted_matching (p : tripleF.Port) : (matching tripleOld tripleF triple_terminates).mate p = tripleComputedMate p := by
  obtain ⟨i,s,rfl⟩ := indexed_port_cover tripleF p
  have hc : ∀ i : Fin 3, ∀ s : Fin 4, tripleComputedMate (indexedPort tripleF i s) = tripleEndpoint i s := by decide
  exact ((segment_endpoint_iff tripleOld tripleF triple_terminates _ _).mp ⟨_,triple_first_returns i s⟩).trans (hc i s).symm

instance tripleEntryDecidable (p : tripleF.Port) : Decidable (IsEntry tripleF p) :=
  inferInstanceAs (Decidable (entryFlag tripleF p = true))

def tripleEntry (i : Fin 6) : EntryPort tripleF :=
  if i = 0 then ⟨indexedPort tripleF (0 : Fin 3) 0,by decide⟩ else
  if i = 1 then ⟨indexedPort tripleF (0 : Fin 3) 2,by decide⟩ else
  if i = 2 then ⟨indexedPort tripleF (1 : Fin 3) 1,by decide⟩ else
  if i = 3 then ⟨indexedPort tripleF (1 : Fin 3) 3,by decide⟩ else
  if i = 4 then ⟨indexedPort tripleF (2 : Fin 3) 0,by decide⟩ else ⟨indexedPort tripleF (2 : Fin 3) 2,by decide⟩

def tripleLabel (p : tripleF.Port) : Fin 6 :=
  if p.cell.val = (0,0) then (if p.side = .north then 0 else 1) else
  if p.cell.val = (0,1) then (if p.side = .east then 2 else 3) else (if p.side = .north then 4 else 5)

noncomputable def tripleInterval (T : Configuration) (h : Terminates T tripleF) (i : Fin 6) : Interval T tripleF h :=
  intervalOfEntry T tripleF h (tripleEntry i)

theorem triple_entry_label (i : Fin 6) : tripleLabel (tripleEntry i).val = i := by
  have hc : ∀ i : Fin 6, tripleLabel (tripleEntry i).val = i := by decide
  exact hc i

theorem triple_entry_cover (p : EntryPort tripleF) : tripleEntry (tripleLabel p.val) = p := by
  have hc : ∀ i : Fin 3, ∀ s : Fin 4, entryFlag tripleF (indexedPort tripleF i s) = true →
      tripleF.global (tripleEntry (tripleLabel (indexedPort tripleF i s))).val = tripleF.global (indexedPort tripleF i s) := by decide
  obtain ⟨i,s,he⟩ := indexed_port_cover tripleF p.val
  apply Subtype.ext
  apply tripleF.global_injective
  rw [he]
  exact hc i s (he ▸ p.property)

noncomputable def tripleIndex (T : Configuration) (h : Terminates T tripleF) (J : Interval T tripleF h) : Fin 6 :=
  tripleLabel (intervalEnd T tripleF h J).val

theorem triple_index_at (T : Configuration) (h : Terminates T tripleF) (i : Fin 6) : tripleIndex T h (tripleInterval T h i) = i := by
  change tripleLabel (intervalEntry _ _ _ (intervalOfEntry _ _ _ (tripleEntry i))).val = i
  rw [intervalEntry_of_entry,triple_entry_label]

theorem triple_interval_cover (T : Configuration) (h : Terminates T tripleF) (J : Interval T tripleF h) :
    tripleInterval T h (tripleIndex T h J) = J :=
  (congrArg (intervalOfEntry T tripleF h) (triple_entry_cover (intervalEnd T tripleF h J))).trans (intervalOfEntry_entry T tripleF h J)

def tripleOldNext (i : Fin 6) : Fin 6 :=
  if i = 0 then 4 else if i = 1 then 3 else if i = 2 then 0 else if i = 3 then 5 else if i = 4 then 2 else 1

def tripleFinalNext (i : Fin 6) : Fin 6 :=
  if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 5 else if i = 3 then 0 else if i = 4 then 1 else 2

def tripleParity (i : Fin 6) : Fin 2 := if i = 0 ∨ i = 2 ∨ i = 4 then 0 else 1

theorem triple_successor_from_physical_pairing (T : Configuration) (h : Terminates T tripleF)
    (extracted : ∀ p, (matching T tripleF h).mate p = tripleComputedMate p) (U : Configuration) (next : Fin 6 → Fin 6)
    (physical : ∀ i, tripleComputedMate ((localMatching U tripleF).mate (tripleEntry i).val) = (tripleEntry (next i)).val)
    (i : Fin 6) : currentSuccessor T tripleF h U (tripleInterval T h i) = tripleInterval T h (next i) := by
  apply bijection_injective (intervalEntryBijection T tripleF h)
  change intervalEnd T tripleF h (currentSuccessor _ _ _ U (tripleInterval T h i)) = intervalEnd _ _ _ (tripleInterval T h (next i))
  rw [current_successor_end]
  apply Subtype.ext
  change (matching T tripleF h).mate ((localMatching U tripleF).mate
    (intervalEntry _ _ _ (intervalOfEntry _ _ _ (tripleEntry i))).val) = intervalEntry _ _ _ (intervalOfEntry _ _ _ (tripleEntry (next i)))
  rw [intervalEntry_of_entry,intervalEntry_of_entry,extracted]
  exact physical i

theorem triple_old_successor (i : Fin 6) : currentSuccessor tripleOld tripleF triple_terminates tripleOld
    (tripleInterval tripleOld triple_terminates i) = tripleInterval tripleOld triple_terminates (tripleOldNext i) :=
  triple_successor_from_physical_pairing tripleOld triple_terminates triple_extracted_matching tripleOld tripleOldNext (by decide) i

theorem triple_final_successor (i : Fin 6) : currentSuccessor tripleOld tripleF triple_terminates (tripleF.switchConfiguration tripleOld)
    (tripleInterval tripleOld triple_terminates i) = tripleInterval tripleOld triple_terminates (tripleFinalNext i) :=
  triple_successor_from_physical_pairing tripleOld triple_terminates triple_extracted_matching _ tripleFinalNext (by decide) i

theorem triple_old_orbits (i j : Fin 6) : CurrentIntervalOrbit tripleOld tripleF triple_terminates tripleOld
    (tripleInterval tripleOld triple_terminates i) (tripleInterval tripleOld triple_terminates j) ↔ tripleParity i = tripleParity j :=
  finite_native_classification tripleOld tripleF triple_terminates tripleOld _ _ (triple_interval_cover _ _) (triple_index_at _ _)
    tripleOldNext tripleParity triple_old_successor (by decide) (by decide) i j

noncomputable def tripleGamma : MarkedOldOrbit tripleOld tripleF triple_terminates :=
  ownerOld tripleOld tripleF triple_terminates (tripleInterval tripleOld triple_terminates 0)

theorem triple_owner_iff (i : Fin 6) :
    ownerOld tripleOld tripleF triple_terminates (tripleInterval tripleOld triple_terminates i) = tripleGamma ↔ tripleParity i = 0 := by
  change currentIntervalOrbitClass tripleOld tripleF triple_terminates tripleOld (tripleInterval _ _ i) =
    currentIntervalOrbitClass tripleOld tripleF triple_terminates tripleOld (tripleInterval _ _ 0) ↔ _
  rw [currentIntervalOrbitClass_eq_iff,triple_old_orbits]
  rfl

def tripleGammaLabel (i : Fin 3) : Fin 6 := if i = 0 then 0 else if i = 1 then 2 else 4
def tripleCompanionLabel (i : Fin 3) : Fin 6 := if i = 0 then 1 else if i = 1 then 3 else 5
def tripleNextSite (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 2 else 0

theorem triple_site_entries (i : Fin 3) : cellFirstEntry tripleF (tripleCell i) = tripleEntry (tripleGammaLabel i) ∧
    cellSecondEntry tripleF (tripleCell i) = tripleEntry (tripleCompanionLabel i) := by
  have hc : ∀ i : Fin 3, cellFirstEntry tripleF (tripleCell i) = tripleEntry (tripleGammaLabel i) ∧
    cellSecondEntry tripleF (tripleCell i) = tripleEntry (tripleCompanionLabel i) := by decide
  exact hc i

theorem triple_single_cell (i : Fin 3) : SinglePredicate tripleOld tripleF triple_terminates tripleGamma (tripleCell i) := by
  refine Or.inl ⟨?_,?_⟩
  · change ownerOld tripleOld tripleF triple_terminates (intervalOfEntry _ _ _ (cellFirstEntry tripleF (tripleCell i))) = _
    rw [(triple_site_entries i).1]
    apply (triple_owner_iff _).mpr
    have hc : ∀ i : Fin 3, tripleParity (tripleGammaLabel i) = 0 := by decide
    exact hc i
  · change ownerOld tripleOld tripleF triple_terminates (intervalOfEntry _ _ _ (cellSecondEntry tripleF (tripleCell i))) ≠ _
    rw [(triple_site_entries i).2]
    intro he
    have hc : ∀ i : Fin 3, tripleParity (tripleCompanionLabel i) ≠ 0 := by decide
    exact hc i ((triple_owner_iff _).mp he)

theorem triple_cell_cover (x : tripleF.CellIn) : ∃ i : Fin 3, tripleCell i = x :=
  ⟨tripleF.cellEnumeration.invFun x,tripleF.cellEnumeration.right_inv x⟩

theorem triple_star : Star tripleOld tripleF triple_terminates tripleGamma := by
  intro x
  obtain ⟨i,rfl⟩ := triple_cell_cover x
  rcases triple_single_cell i with hi | hi
  · exact Or.inl hi.1
  · exact Or.inr hi.1

noncomputable def tripleSingle (i : Fin 3) : SingleSite tripleOld tripleF triple_terminates tripleGamma :=
  ⟨tripleCell i,triple_single_cell i⟩

noncomputable def tripleCompanion : Companion tripleOld tripleF triple_terminates tripleGamma :=
  ⟨ownerOld tripleOld tripleF triple_terminates (tripleInterval tripleOld triple_terminates 1),
    fun he => (by decide : tripleParity 1 ≠ 0) ((triple_owner_iff 1).mp he)⟩

theorem triple_single_roles (i : Fin 3) : gammaVisit tripleOld tripleF triple_terminates tripleGamma (tripleSingle i) =
      tripleEntry (tripleGammaLabel i) ∧
    companionVisit tripleOld tripleF triple_terminates tripleGamma (tripleSingle i) = tripleEntry (tripleCompanionLabel i) := by
  have first : ownerOld tripleOld tripleF triple_terminates (siteInterval tripleOld tripleF triple_terminates (tripleCell i) false) = tripleGamma := by
    rcases triple_single_cell i with hf | hz
    · exact hf.1
    · have hc : ∀ i : Fin 3, tripleParity (tripleGammaLabel i) = 0 := by decide
      exact False.elim (hz.2 (by
        change ownerOld tripleOld tripleF triple_terminates (intervalOfEntry _ _ _ (cellFirstEntry tripleF (tripleCell i))) = _
        rw [(triple_site_entries i).1]
        exact (triple_owner_iff _).mpr (hc i)))
  have hv := gamma_visit_first _ _ _ _ (tripleSingle i) first
  refine ⟨hv.trans (triple_site_entries i).1,?_⟩
  change oppositeEntry tripleF (gammaVisit _ _ _ _ (tripleSingle i)) = _
  rw [hv]
  exact (triple_site_entries i).2

theorem triple_companion_at_site (i : Fin 3) : companionOf tripleOld tripleF triple_terminates tripleGamma (tripleSingle i) = tripleCompanion := by
  apply Subtype.ext
  change ownerOldVisit tripleOld tripleF triple_terminates (companionVisit _ _ _ _ (tripleSingle i)) = _
  rw [(triple_single_roles i).2]
  apply (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mpr
  apply (triple_old_orbits _ 1).mpr
  have hc : ∀ i : Fin 3, tripleParity (tripleCompanionLabel i) = tripleParity 1 := by decide
  exact hc i

noncomputable def tripleCompanionSite (i : Fin 3) : CompanionSite tripleOld tripleF triple_terminates tripleGamma tripleCompanion :=
  ⟨tripleSingle i,triple_companion_at_site i⟩

theorem triple_companion_outgoing (i : Fin 3) : outgoingOld tripleOld tripleF triple_terminates (tripleEntry (tripleCompanionLabel i)) =
    tripleInterval tripleOld triple_terminates (tripleCompanionLabel (tripleNextSite i)) := by
  have hc : ∀ i : Fin 3, tripleOldNext (tripleCompanionLabel i) = tripleCompanionLabel (tripleNextSite i) := by decide
  exact (old_visit_flanks _ _ _ _).symm.trans ((triple_old_successor _).trans (congrArg (tripleInterval tripleOld triple_terminates) (hc i)))

theorem triple_site_rotation (i : Fin 3) :
    (companionSiteRotation tripleOld tripleF triple_terminates tripleGamma triple_star tripleCompanion).toFun (tripleCompanionSite i) =
      tripleCompanionSite (tripleNextSite i) := by
  apply bijection_injective (companionVisitSiteBijection _ _ _ _ triple_star tripleCompanion).symm
  apply Subtype.ext
  change companionVisit _ _ _ _ ((companionSiteRotation _ _ _ _ triple_star tripleCompanion).toFun (tripleCompanionSite i)).val =
    companionVisit _ _ _ _ (tripleSingle (tripleNextSite i))
  rw [companion_site_rotation_visit]
  change oldEndVisit tripleOld tripleF triple_terminates (outgoingOld tripleOld tripleF triple_terminates
    (companionVisit _ _ _ _ (tripleSingle i))) = companionVisit _ _ _ _ (tripleSingle (tripleNextSite i))
  rw [(triple_single_roles i).2,(triple_single_roles (tripleNextSite i)).2,triple_companion_outgoing]
  exact intervalEntry_of_entry _ _ _ _

theorem triple_sites_one_two_distinct : tripleCompanionSite 1 ≠ tripleCompanionSite 2 := by
  intro he
  have hc := congrArg (fun x : CompanionSite tripleOld tripleF triple_terminates tripleGamma tripleCompanion => x.val.val.val) he
  change (0,1) = (0,2) at hc
  exact (by decide : ((0,1) : Cell) ≠ (0,2)) hc

theorem triple_rotation_forward_inverse_differ :
    (companionSiteRotation tripleOld tripleF triple_terminates tripleGamma triple_star tripleCompanion).toFun (tripleCompanionSite 0) ≠
      (companionSiteRotation tripleOld tripleF triple_terminates tripleGamma triple_star tripleCompanion).invFun (tripleCompanionSite 0) := by
  let r := companionSiteRotation tripleOld tripleF triple_terminates tripleGamma triple_star tripleCompanion
  have inverse : r.invFun (tripleCompanionSite 0) = tripleCompanionSite 2 := by
    have he := congrArg r.invFun (triple_site_rotation 2)
    rw [r.left_inv] at he
    exact he.symm
  intro equal
  have forward := triple_site_rotation 0
  exact triple_sites_one_two_distinct (forward.symm.trans (equal.trans inverse))

def tripleFinalColour (i : Fin 6) : Fin 3 := if i = 0 ∨ i = 3 then 0 else if i = 1 ∨ i = 4 then 1 else 2

theorem triple_final_orbits (i j : Fin 6) : CurrentIntervalOrbit tripleOld tripleF triple_terminates (tripleF.switchConfiguration tripleOld)
    (tripleInterval tripleOld triple_terminates i) (tripleInterval tripleOld triple_terminates j) ↔ tripleFinalColour i = tripleFinalColour j :=
  finite_native_classification tripleOld tripleF triple_terminates _ _ _ (triple_interval_cover _ _) (triple_index_at _ _)
    tripleFinalNext tripleFinalColour triple_final_successor (by decide) (by decide) i j

theorem triple_three_final_native_orbits : HasCardinality
    (CurrentIntervalOrbitClass tripleOld tripleF triple_terminates (tripleF.switchConfiguration tripleOld)) 3 := by
  refine ⟨Examples.quotientClassification (currentIntervalOrbitSetoid tripleOld tripleF triple_terminates _)
    (fun J => tripleFinalColour (tripleIndex tripleOld triple_terminates J))
    (fun k => tripleInterval tripleOld triple_terminates (if k = 0 then 0 else if k = 1 then 1 else 2)) ?_ ?_⟩
  · intro J K
    rw [← triple_interval_cover tripleOld triple_terminates J, ← triple_interval_cover tripleOld triple_terminates K]
    rw [triple_index_at,triple_index_at]
    exact triple_final_orbits _ _
  · intro k
    rw [triple_index_at]
    have hc : ∀ k : Fin 3, tripleFinalColour (if k = 0 then 0 else if k = 1 then 1 else 2) = k := by decide
    exact hc k

theorem triple_three_actual_final_curves : HasCardinality (tripleF.AffectedComponents (tripleF.switchConfiguration tripleOld)) 3 := by
  obtain ⟨e⟩ := triple_three_final_native_orbits
  exact ⟨(currentIntervalOrbitReconstructionBijection tripleOld tripleF triple_terminates _
    (fun c hn => tripleF.unchanged_off_set tripleOld c hn)).symm.trans e⟩

def twoPieceOld : Configuration := toggle (toggle tripleOld (tripleCell 1).val) (tripleCell 2).val

theorem two_piece_agrees : AgreeOutside tripleOld twoPieceOld tripleF :=
  current_toggle_agrees tripleOld tripleF _
    (current_toggle_agrees tripleOld tripleF tripleOld (fun _ _ => rfl) (tripleCell 1)) (tripleCell 2)

theorem two_piece_terminates : Terminates twoPieceOld tripleF :=
  termination_transport tripleOld twoPieceOld tripleF two_piece_agrees triple_terminates

theorem two_piece_first_returns (i : Fin 3) (s : Fin 4) :
    FirstReturn twoPieceOld tripleF (indexedPort tripleF i s) (tripleEndpoint i s) (tripleLength i s) :=
  firstReturn_transport tripleOld twoPieceOld tripleF two_piece_agrees (triple_first_returns i s)

theorem two_piece_extracted_matching (p : tripleF.Port) : (matching twoPieceOld tripleF two_piece_terminates).mate p = tripleComputedMate p := by
  rw [segment_matching_transport tripleOld twoPieceOld tripleF two_piece_agrees triple_terminates two_piece_terminates,
    triple_extracted_matching]

def twoPieceOldNext (i : Fin 6) : Fin 6 :=
  if i = 0 then 4 else if i = 1 then 3 else if i = 2 then 5 else if i = 3 then 0 else if i = 4 then 1 else 2

def twoPieceOldColour (i : Fin 6) : Fin 2 := if i = 2 ∨ i = 5 then 1 else 0
def twoPieceSelfNext (i : Fin 6) : Fin 6 :=
  if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 5 else if i = 3 then 0 else if i = 4 then 1 else 2
def twoPieceSelfColour (i : Fin 6) : Fin 3 := if i = 0 ∨ i = 3 then 0 else if i = 1 ∨ i = 4 then 1 else 2

theorem two_piece_old_successor (i : Fin 6) : currentSuccessor twoPieceOld tripleF two_piece_terminates twoPieceOld
    (tripleInterval twoPieceOld two_piece_terminates i) = tripleInterval twoPieceOld two_piece_terminates (twoPieceOldNext i) :=
  triple_successor_from_physical_pairing twoPieceOld two_piece_terminates two_piece_extracted_matching twoPieceOld twoPieceOldNext (by decide) i

theorem two_piece_self_successor (i : Fin 6) : currentSuccessor twoPieceOld tripleF two_piece_terminates (toggle twoPieceOld (tripleCell 0).val)
    (tripleInterval twoPieceOld two_piece_terminates i) = tripleInterval twoPieceOld two_piece_terminates (twoPieceSelfNext i) :=
  triple_successor_from_physical_pairing twoPieceOld two_piece_terminates two_piece_extracted_matching _ twoPieceSelfNext (by decide) i

theorem two_piece_old_orbits (i j : Fin 6) : CurrentIntervalOrbit twoPieceOld tripleF two_piece_terminates twoPieceOld
    (tripleInterval twoPieceOld two_piece_terminates i) (tripleInterval twoPieceOld two_piece_terminates j) ↔ twoPieceOldColour i = twoPieceOldColour j :=
  finite_native_classification twoPieceOld tripleF two_piece_terminates twoPieceOld _ _ (triple_interval_cover _ _) (triple_index_at _ _)
    twoPieceOldNext twoPieceOldColour two_piece_old_successor (by decide) (by decide) i j

theorem two_piece_self_orbits (i j : Fin 6) : CurrentIntervalOrbit twoPieceOld tripleF two_piece_terminates (toggle twoPieceOld (tripleCell 0).val)
    (tripleInterval twoPieceOld two_piece_terminates i) (tripleInterval twoPieceOld two_piece_terminates j) ↔ twoPieceSelfColour i = twoPieceSelfColour j :=
  finite_native_classification twoPieceOld tripleF two_piece_terminates _ _ _ (triple_interval_cover _ _) (triple_index_at _ _)
    twoPieceSelfNext twoPieceSelfColour two_piece_self_successor (by decide) (by decide) i j

noncomputable def twoPieceGamma : MarkedOldOrbit twoPieceOld tripleF two_piece_terminates :=
  ownerOld twoPieceOld tripleF two_piece_terminates (tripleInterval twoPieceOld two_piece_terminates 0)

theorem two_piece_owner_iff (i : Fin 6) : ownerOld twoPieceOld tripleF two_piece_terminates (tripleInterval twoPieceOld two_piece_terminates i) =
    twoPieceGamma ↔ twoPieceOldColour i = 0 := by
  change currentIntervalOrbitClass twoPieceOld tripleF two_piece_terminates twoPieceOld (tripleInterval _ _ i) =
    currentIntervalOrbitClass twoPieceOld tripleF two_piece_terminates twoPieceOld (tripleInterval _ _ 0) ↔ _
  rw [currentIntervalOrbitClass_eq_iff,two_piece_old_orbits]
  rfl

theorem two_piece_site_first_iff (i : Fin 3) : ownerOld twoPieceOld tripleF two_piece_terminates
    (siteInterval twoPieceOld tripleF two_piece_terminates (tripleCell i) false) = twoPieceGamma ↔ twoPieceOldColour (tripleGammaLabel i) = 0 := by
  change ownerOld twoPieceOld tripleF two_piece_terminates (intervalOfEntry _ _ _ (cellFirstEntry tripleF (tripleCell i))) = _ ↔ _
  rw [(triple_site_entries i).1]
  exact two_piece_owner_iff _

theorem two_piece_site_second_iff (i : Fin 3) : ownerOld twoPieceOld tripleF two_piece_terminates
    (siteInterval twoPieceOld tripleF two_piece_terminates (tripleCell i) true) = twoPieceGamma ↔ twoPieceOldColour (tripleCompanionLabel i) = 0 := by
  change ownerOld twoPieceOld tripleF two_piece_terminates (intervalOfEntry _ _ _ (cellSecondEntry tripleF (tripleCell i))) = _ ↔ _
  rw [(triple_site_entries i).2]
  exact two_piece_owner_iff _

theorem two_piece_star : Star twoPieceOld tripleF two_piece_terminates twoPieceGamma := by
  intro x
  obtain ⟨i,rfl⟩ := triple_cell_cover x
  have hc : ∀ i : Fin 3, twoPieceOldColour (tripleGammaLabel i) = 0 ∨ twoPieceOldColour (tripleCompanionLabel i) = 0 := by decide
  exact (hc i).elim (fun hf => Or.inl ((two_piece_site_first_iff i).mpr hf))
    (fun hz => Or.inr ((two_piece_site_second_iff i).mpr hz))

theorem two_piece_self_cell_iff (i : Fin 3) : SelfPredicate twoPieceOld tripleF two_piece_terminates twoPieceGamma (tripleCell i) ↔ i = 0 := by
  change (_ ∧ _) ↔ _
  rw [two_piece_site_first_iff,two_piece_site_second_iff]
  have hc : ∀ i : Fin 3, (twoPieceOldColour (tripleGammaLabel i) = 0 ∧ twoPieceOldColour (tripleCompanionLabel i) = 0) ↔ i = 0 := by decide
  exact hc i

theorem all_f_cells_triple : allFCells tripleF = [tripleCell 0,tripleCell 1,tripleCell 2] := rfl

theorem two_piece_self_selection : (selfSelection twoPieceOld tripleF two_piece_terminates twoPieceGamma).sites = [tripleCell 0] := by
  classical
  simp [selfSelection,all_f_cells_triple,two_piece_self_cell_iff]

theorem two_piece_self_configuration : selfConfiguration twoPieceOld tripleF two_piece_terminates twoPieceGamma =
    toggle twoPieceOld (tripleCell 0).val := by
  change toggleSites twoPieceOld (selfSelection _ _ _ _).sites = _
  rw [two_piece_self_selection]
  rfl

def tripleOpposite (i : Fin 6) : Fin 6 :=
  if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else if i = 3 then 2 else if i = 4 then 5 else 4

theorem triple_opposite_table (i : Fin 6) : oppositeEntry tripleF (tripleEntry i) = tripleEntry (tripleOpposite i) := by
  have hc : ∀ i : Fin 6, oppositeEntry tripleF (tripleEntry i) = tripleEntry (tripleOpposite i) := by decide
  exact hc i

theorem two_piece_outgoing_two : outgoingOld twoPieceOld tripleF two_piece_terminates (tripleEntry 2) = tripleInterval twoPieceOld two_piece_terminates 5 :=
  (old_visit_flanks _ _ _ _).symm.trans (two_piece_old_successor 2)

theorem two_piece_outgoing_four : outgoingOld twoPieceOld tripleF two_piece_terminates (tripleEntry 4) = tripleInterval twoPieceOld two_piece_terminates 1 :=
  (old_visit_flanks _ _ _ _).symm.trans (two_piece_old_successor 4)

theorem two_piece_companion_flanks : leftOldFlank twoPieceOld tripleF two_piece_terminates (tripleInterval twoPieceOld two_piece_terminates 5) =
      tripleInterval twoPieceOld two_piece_terminates 3 ∧
    rightOldFlank twoPieceOld tripleF two_piece_terminates (tripleInterval twoPieceOld two_piece_terminates 5) =
      tripleInterval twoPieceOld two_piece_terminates 1 := by
  constructor
  · change incomingOld _ _ _ (oppositeEntry tripleF (oldStartVisit _ _ _ (tripleInterval _ _ 5))) = _
    rw [← two_piece_outgoing_two,outgoing_old_start_visit,triple_opposite_table]
    rfl
  · change outgoingOld _ _ _ (oppositeEntry tripleF (intervalEnd _ _ _ (tripleInterval _ _ 5))) = _
    rw [show intervalEnd twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 5) = tripleEntry 5 from intervalEntry_of_entry _ _ _ _,
      triple_opposite_table]
    exact two_piece_outgoing_four

noncomputable def twoPieceGammaInterval (i : Fin 6) (owner : twoPieceOldColour i = 0) : GammaInterval twoPieceOld tripleF two_piece_terminates twoPieceGamma :=
  ⟨tripleInterval twoPieceOld two_piece_terminates i,(two_piece_owner_iff i).mpr owner⟩

theorem two_piece_flank_pieces_distinct :
    pieceOf _ _ _ _ (twoPieceGammaInterval 3 rfl) ≠ pieceOf _ _ _ _ (twoPieceGammaInterval 1 rfl) := by
  intro equal
  have hn := (gamma_piece_native_iff _ _ _ _ _ _).mp ((gamma_piece_class_eq_iff _ _ _ _ _ _).mp equal)
  change CurrentIntervalOrbit twoPieceOld tripleF two_piece_terminates (selfConfiguration _ _ _ _) (tripleInterval _ _ 3) (tripleInterval _ _ 1) at hn
  rw [two_piece_self_configuration] at hn
  exact (by decide : twoPieceSelfColour 3 ≠ twoPieceSelfColour 1) ((two_piece_self_orbits 3 1).mp hn)

theorem two_piece_outgoing_end_factor_moves : intervalEndSwitch twoPieceOld tripleF two_piece_terminates (tripleCell 0)
      (tripleInterval twoPieceOld two_piece_terminates 0) = tripleInterval twoPieceOld two_piece_terminates 1 ∧
    tripleInterval twoPieceOld two_piece_terminates 0 ≠ tripleInterval twoPieceOld two_piece_terminates 1 := by
  constructor
  · exact site_factor_first _ _ _ (tripleCell 0)
  · intro equal
    have he := congrArg (tripleIndex twoPieceOld two_piece_terminates) equal
    rw [triple_index_at,triple_index_at] at he
    exact (by decide : (0 : Fin 6) ≠ 1) he

theorem two_piece_single_y : SinglePredicate twoPieceOld tripleF two_piece_terminates twoPieceGamma (tripleCell 1) :=
  (single_iff_not_self _ _ _ _ two_piece_star _).mpr (fun hs => (by decide : (1 : Fin 3) ≠ 0) ((two_piece_self_cell_iff 1).mp hs))

theorem two_piece_single_z : SinglePredicate twoPieceOld tripleF two_piece_terminates twoPieceGamma (tripleCell 2) :=
  (single_iff_not_self _ _ _ _ two_piece_star _).mpr (fun hs => (by decide : (2 : Fin 3) ≠ 0) ((two_piece_self_cell_iff 2).mp hs))

noncomputable def twoPieceSingleY : SingleSite twoPieceOld tripleF two_piece_terminates twoPieceGamma := ⟨tripleCell 1,two_piece_single_y⟩
noncomputable def twoPieceSingleZ : SingleSite twoPieceOld tripleF two_piece_terminates twoPieceGamma := ⟨tripleCell 2,two_piece_single_z⟩

noncomputable def twoPieceCompanion : Companion twoPieceOld tripleF two_piece_terminates twoPieceGamma :=
  ⟨ownerOld twoPieceOld tripleF two_piece_terminates (tripleInterval twoPieceOld two_piece_terminates 2),
    fun he => (by decide : twoPieceOldColour 2 ≠ 0) ((two_piece_owner_iff 2).mp he)⟩

theorem two_piece_single_roles :
    gammaVisit twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleY = tripleEntry 3 ∧
    companionVisit twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleY = tripleEntry 2 ∧
    gammaVisit twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleZ = tripleEntry 4 ∧
    companionVisit twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleZ = tripleEntry 5 := by
  have hy : gammaVisit twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleY = tripleEntry 3 := by
    have hn : ownerOld twoPieceOld tripleF two_piece_terminates (siteInterval _ _ _ (tripleCell 1) false) ≠ twoPieceGamma :=
      fun he => (by decide : twoPieceOldColour (tripleGammaLabel 1) ≠ 0) ((two_piece_site_first_iff 1).mp he)
    exact (gamma_visit_second _ _ _ _ twoPieceSingleY hn).trans (triple_site_entries 1).2
  have hz : gammaVisit twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleZ = tripleEntry 4 :=
    (gamma_visit_first _ _ _ _ twoPieceSingleZ ((two_piece_site_first_iff 2).mpr rfl)).trans (triple_site_entries 2).1
  refine ⟨hy,?_,hz,?_⟩
  · change oppositeEntry tripleF (gammaVisit _ _ _ _ twoPieceSingleY) = _
    rw [hy,triple_opposite_table]
    rfl
  · change oppositeEntry tripleF (gammaVisit _ _ _ _ twoPieceSingleZ) = _
    rw [hz,triple_opposite_table]
    rfl

theorem two_piece_companion_sites : companionOf twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleY = twoPieceCompanion ∧
    companionOf twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleZ = twoPieceCompanion := by
  constructor
  · apply Subtype.ext
    change ownerOldVisit twoPieceOld tripleF two_piece_terminates (companionVisit _ _ _ _ twoPieceSingleY) = _
    rw [two_piece_single_roles.2.1]
    rfl
  · apply Subtype.ext
    change ownerOldVisit twoPieceOld tripleF two_piece_terminates (companionVisit _ _ _ _ twoPieceSingleZ) = _
    rw [two_piece_single_roles.2.2.2]
    exact (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mpr ((two_piece_old_orbits 5 2).mpr rfl)

noncomputable def twoPieceSiteY : CompanionSite twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceCompanion :=
  ⟨twoPieceSingleY,two_piece_companion_sites.1⟩
noncomputable def twoPieceSiteZ : CompanionSite twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceCompanion :=
  ⟨twoPieceSingleZ,two_piece_companion_sites.2⟩

theorem two_piece_incoming_labels : gammaIncoming twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleY =
      twoPieceGammaInterval 3 rfl ∧
    gammaIncoming twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleZ = twoPieceGammaInterval 4 rfl ∧
    gammaOutgoing twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleZ = twoPieceGammaInterval 1 rfl := by
  constructor
  · apply Subtype.ext
    change incomingOld _ _ _ (gammaVisit _ _ _ _ twoPieceSingleY) = _
    rw [two_piece_single_roles.1]
    rfl
  constructor
  · apply Subtype.ext
    change incomingOld _ _ _ (gammaVisit _ _ _ _ twoPieceSingleZ) = _
    rw [two_piece_single_roles.2.2.1]
    rfl
  · apply Subtype.ext
    change outgoingOld _ _ _ (gammaVisit _ _ _ _ twoPieceSingleZ) = _
    rw [two_piece_single_roles.2.2.1]
    exact two_piece_outgoing_four

theorem two_piece_site_pieces_distinct : sitePiece twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleY ≠
    sitePiece twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleZ := by
  intro he
  have equal := he.trans (site_piece_outgoing _ _ _ _ twoPieceSingleZ)
  change pieceOf _ _ _ _ (gammaIncoming _ _ _ _ twoPieceSingleY) = pieceOf _ _ _ _ (gammaOutgoing _ _ _ _ twoPieceSingleZ) at equal
  rw [two_piece_incoming_labels.1,two_piece_incoming_labels.2.2] at equal
  exact two_piece_flank_pieces_distinct equal

theorem two_piece_non_unary_edge : PieceIncidence twoPieceOld tripleF two_piece_terminates twoPieceGamma
      (sitePiece _ _ _ _ twoPieceSingleY) twoPieceCompanion ∧
    PieceIncidence twoPieceOld tripleF two_piece_terminates twoPieceGamma (sitePiece _ _ _ _ twoPieceSingleZ) twoPieceCompanion ∧
    sitePiece twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleY ≠ sitePiece _ _ _ _ twoPieceSingleZ :=
  ⟨⟨twoPieceSiteY,rfl⟩,⟨twoPieceSiteZ,rfl⟩,two_piece_site_pieces_distinct⟩

theorem two_piece_site_component_connected : PieceConnected twoPieceOld tripleF two_piece_terminates twoPieceGamma
    (sitePiece _ _ _ _ twoPieceSingleY) (sitePiece _ _ _ _ twoPieceSingleZ) :=
  same_companion_piece_connected _ _ _ _ twoPieceCompanion twoPieceSiteY twoPieceSiteZ

end TurmiteLean.Phase3.GammaPhysicalExamples
