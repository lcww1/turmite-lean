import TurmiteLean.Phase3.GammaStar
import TurmiteLean.Phase3.GammaPieces
import TurmiteLean.Phase3.CompanionIncidence
import TurmiteLean.Phase3.CompanionHypergraph
import TurmiteLean.Phase3.InteractionBlocksExamples

namespace TurmiteLean.Phase3.GammaStarExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing GeometricExamples
open SwitchExamples LocalIncidenceExamples InteractionBlocksExamples

noncomputable def singleBlankGamma (i : Fin 2) : MarkedOldOrbit blank single (blank_terminates single) :=
  ownerOld blank single (blank_terminates single) (singleInterval blank (blank_terminates single) i)

theorem single_cell_unique (x : single.CellIn) : x = singleCell := by
  apply Subtype.ext
  change x.val = (0,0)
  simpa [single, ExchangedCells.Contains] using x.property

theorem single_blank_star (i : Fin 2) : Star blank single (blank_terminates single) (singleBlankGamma i) := by
  intro x
  rw [single_cell_unique x]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem single_blank_single (i : Fin 2) :
    SinglePredicate blank single (blank_terminates single) (singleBlankGamma i) singleCell := by
  have hn : ownerOld blank single (blank_terminates single) (singleInterval blank (blank_terminates single) 0) ≠
      ownerOld blank single (blank_terminates single) (singleInterval blank (blank_terminates single) 1) :=
    fun he => single_blank_distinct_base_orbits ((currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mp he)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact Or.inl ⟨rfl,Ne.symm hn⟩
  · exact Or.inr ⟨rfl,hn⟩

noncomputable def singleSharedGamma : MarkedOldOrbit sharedOld single shared_terminates :=
  ownerOld sharedOld single shared_terminates (singleInterval sharedOld shared_terminates 0)

theorem single_shared_owner_equal :
    ownerOld sharedOld single shared_terminates (singleInterval sharedOld shared_terminates 1) = singleSharedGamma := by
  have he := owner_old_successor sharedOld single shared_terminates (singleInterval sharedOld shared_terminates 0)
  rw [singleton_shared_before] at he
  exact he

theorem single_shared_self (x : single.CellIn) : SelfPredicate sharedOld single shared_terminates singleSharedGamma x := by
  rw [single_cell_unique x]
  exact ⟨rfl,single_shared_owner_equal⟩

theorem single_shared_star : Star sharedOld single shared_terminates singleSharedGamma :=
  fun x => Or.inl (single_shared_self x).1

theorem single_shared_distinct_gamma_arcs :
    oldVisitArc sharedOld single (singleEntry 0) ≠ oldVisitArc sharedOld single (singleEntry 1) ∧
    ownerOldArc sharedOld single shared_terminates (oldVisitArc sharedOld single (singleEntry 0)) = singleSharedGamma ∧
    ownerOldArc sharedOld single shared_terminates (oldVisitArc sharedOld single (singleEntry 1)) = singleSharedGamma := by
  refine ⟨fun he => single_visit_distinct (old_visit_arc_injective _ _ he),?_,?_⟩
  · rw [owner_old_arc_at_visit]
    rfl
  · rw [owner_old_arc_at_visit]
    exact single_shared_owner_equal

theorem empty_no_marking (T : Configuration) (γ : MarkedOldOrbit T empty (empty_terminates T)) : False :=
  no_marked_old_orbit_of_empty T empty (empty_terminates T) γ rfl

noncomputable def c1Gamma : MarkedOldOrbit c1Old c1F c1_terminates :=
  ownerOld c1Old c1F c1_terminates (c1Interval 0)

theorem c1_owner_iff (i : Fin 4) :
    ownerOld c1Old c1F c1_terminates (c1Interval i) = c1Gamma ↔ c1Parity i = 0 := by
  change currentIntervalOrbitClass c1Old c1F c1_terminates c1Old (c1Interval i) =
    currentIntervalOrbitClass c1Old c1F c1_terminates c1Old (c1Interval 0) ↔ _
  rw [currentIntervalOrbitClass_eq_iff, c1_old_orbits]
  rfl

theorem c1_cell_cover (x : c1F.CellIn) : x = c1X ∨ x = c1Y := by
  have hx : x.val = (0,0) ∨ x.val = (0,1) := by
    simpa [c1F, ExchangedCells.Contains] using x.property
  exact hx.elim (fun he => Or.inl (Subtype.ext he)) (fun he => Or.inr (Subtype.ext he))

theorem c1_single (x : c1F.CellIn) : SinglePredicate c1Old c1F c1_terminates c1Gamma x := by
  rcases c1_cell_cover x with rfl | rfl
  · refine Or.inl ⟨?_,?_⟩
    · rw [c1_site_labels.1]
      exact (c1_owner_iff 0).mpr rfl
    · rw [c1_site_labels.2.1]
      exact fun he => (by decide : c1Parity 1 ≠ 0) ((c1_owner_iff 1).mp he)
  · refine Or.inl ⟨?_,?_⟩
    · rw [c1_site_labels.2.2.1]
      exact (c1_owner_iff 2).mpr rfl
    · rw [c1_site_labels.2.2.2]
      exact fun he => (by decide : c1Parity 3 ≠ 0) ((c1_owner_iff 3).mp he)

theorem c1_star : Star c1Old c1F c1_terminates c1Gamma := by
  intro x
  rcases c1_single x with hx | hx
  · exact Or.inl hx.1
  · exact Or.inr hx.1

noncomputable def adjacentGamma (i : Fin 4) : MarkedOldOrbit blank adjacent (blank_terminates adjacent) :=
  ownerOld blank adjacent (blank_terminates adjacent) (adjInterval i)

def adjOldLabel (i : Fin 4) : Fin 3 := if i = 0 ∨ i = 3 then 0 else if i = 1 then 1 else 2

noncomputable def adjOldColour (J : Interval blank adjacent (blank_terminates adjacent)) : Fin 3 :=
  adjOldLabel (adjLabel (intervalEnd blank adjacent (blank_terminates adjacent) J).val)

theorem adj_old_colour_at (i : Fin 4) : adjOldColour (adjInterval i) = adjOldLabel i := by
  unfold adjOldColour adjInterval
  rw [show intervalEnd blank adjacent (blank_terminates adjacent)
      (intervalOfEntry blank adjacent (blank_terminates adjacent) (adjEntry i)) = adjEntry i from
      intervalEntry_of_entry _ _ _ _, adj_entry_label]

theorem adj_old_colour_successor (J : Interval blank adjacent (blank_terminates adjacent)) :
    adjOldColour (currentSuccessor blank adjacent (blank_terminates adjacent) blank J) = adjOldColour J := by
  obtain ⟨i,rfl⟩ := adj_interval_cover J
  rw [adjacent_none_table, adj_old_colour_at, adj_old_colour_at]
  have hc : ∀ i, adjOldLabel (piNone i) = adjOldLabel i := by decide
  exact hc i

theorem adj_old_colour_power (n : Nat) (J : Interval blank adjacent (blank_terminates adjacent)) :
    adjOldColour (currentIntervalPower blank adjacent (blank_terminates adjacent) blank n J) = adjOldColour J := by
  induction n with
  | zero => rfl
  | succ n ih => rw [current_interval_power_succ, adj_old_colour_successor, ih]

theorem adj_owner_colour (i j : Fin 4) (owner : adjacentGamma i = adjacentGamma j) :
    adjOldLabel i = adjOldLabel j := by
  obtain ⟨m,n,he⟩ := (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mp owner
  have hc := congrArg adjOldColour he
  rw [adj_old_colour_power, adj_old_colour_power, adj_old_colour_at, adj_old_colour_at] at hc
  exact hc

theorem adjacent_zero_owner_three : adjacentGamma 3 = adjacentGamma 0 := by
  have he := owner_old_successor blank adjacent (blank_terminates adjacent) (adjInterval 0)
  rw [adjacent_none_table] at he
  exact he

theorem adjacent_site_tables :
    siteInterval blank adjacent (blank_terminates adjacent) adjX false = adjInterval 0 ∧
    siteInterval blank adjacent (blank_terminates adjacent) adjX true = adjInterval 1 ∧
    siteInterval blank adjacent (blank_terminates adjacent) adjY false = adjInterval 2 ∧
    siteInterval blank adjacent (blank_terminates adjacent) adjY true = adjInterval 3 := by
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

theorem adjacent_cell_cover (x : adjacent.CellIn) : x = adjX ∨ x = adjY := by
  have hx : x.val = (0,0) ∨ x.val = (1,0) := by
    simpa [adjacent, ExchangedCells.Contains] using x.property
  exact hx.elim (fun he => Or.inl (Subtype.ext he)) (fun he => Or.inr (Subtype.ext he))

theorem adjacent_star_positive : Star blank adjacent (blank_terminates adjacent) (adjacentGamma 0) := by
  intro x
  rcases adjacent_cell_cover x with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr adjacent_zero_owner_three

theorem adjacent_single_positive (x : adjacent.CellIn) :
    SinglePredicate blank adjacent (blank_terminates adjacent) (adjacentGamma 0) x := by
  rcases adjacent_cell_cover x with rfl | rfl
  · exact Or.inl ⟨rfl,fun he => (by decide : adjOldLabel 1 ≠ adjOldLabel 0) (adj_owner_colour 1 0 he)⟩
  · exact Or.inr ⟨adjacent_zero_owner_three,
      fun he => (by decide : adjOldLabel 2 ≠ adjOldLabel 0) (adj_owner_colour 2 0 he)⟩

theorem adjacent_star_negative : ¬ Star blank adjacent (blank_terminates adjacent) (adjacentGamma 1) := by
  intro hs
  rcases hs adjY with he | he
  · exact (by decide : adjOldLabel 2 ≠ adjOldLabel 1) (adj_owner_colour 2 1 he)
  · exact (by decide : adjOldLabel 3 ≠ adjOldLabel 1) (adj_owner_colour 3 1 he)

theorem c1_no_self (x : c1F.CellIn) : ¬ SelfPredicate c1Old c1F c1_terminates c1Gamma x :=
  fun hs => self_not_single _ _ _ _ x hs (c1_single x)

theorem c1_self_selection_empty : (selfSelection c1Old c1F c1_terminates c1Gamma).sites = [] :=
  self_selection_nil _ _ _ _ c1_no_self

theorem c1_self_configuration_old : selfConfiguration c1Old c1F c1_terminates c1Gamma = c1Old :=
  self_configuration_empty _ _ _ _ c1_no_self

theorem c1_one_gamma_piece : HasCardinality (GammaPiece c1Old c1F c1_terminates c1Gamma) 1 :=
  gamma_no_self_cardinality _ _ _ _ c1_no_self

theorem adjacent_one_gamma_piece : HasCardinality (GammaPiece blank adjacent (blank_terminates adjacent) (adjacentGamma 0)) 1 :=
  gamma_no_self_cardinality _ _ _ _ (fun x hs => self_not_single _ _ _ _ x hs (adjacent_single_positive x))

theorem all_f_cells_single : allFCells single = [singleCell] := rfl

theorem single_shared_selection : (selfSelection sharedOld single shared_terminates singleSharedGamma).sites = [singleCell] := by
  classical
  simp [selfSelection, all_f_cells_single, single_shared_self]

theorem single_shared_self_configuration : selfConfiguration sharedOld single shared_terminates singleSharedGamma =
    single.switchConfiguration sharedOld := by
  change toggleSites sharedOld (selfSelection sharedOld single shared_terminates singleSharedGamma).sites = _
  rw [single_shared_selection]
  rfl

theorem single_shared_gamma_all (J : Interval sharedOld single shared_terminates) :
    ownerOld sharedOld single shared_terminates J = singleSharedGamma := by
  obtain ⟨i,rfl⟩ := single_interval_cover sharedOld shared_terminates J
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rfl
  · exact single_shared_owner_equal

theorem single_shared_no_companion (K : Companion sharedOld single shared_terminates singleSharedGamma) : False := by
  obtain ⟨J,hJ⟩ := marked_old_representative sharedOld single shared_terminates K.val
  exact K.property (hJ.symm.trans (single_shared_gamma_all J))

theorem single_shared_self_fixed (J : Interval sharedOld single shared_terminates) :
    currentSuccessor sharedOld single shared_terminates (selfConfiguration sharedOld single shared_terminates singleSharedGamma) J = J := by
  rw [single_shared_self_configuration]
  obtain ⟨i,rfl⟩ := single_interval_cover sharedOld shared_terminates J
  exact singleton_shared_after i

theorem single_shared_self_power_fixed (n : Nat) (J : Interval sharedOld single shared_terminates) :
    currentIntervalPower sharedOld single shared_terminates (selfConfiguration sharedOld single shared_terminates singleSharedGamma) n J = J := by
  induction n with
  | zero => rfl
  | succ n ih => rw [current_interval_power_succ, ih, single_shared_self_fixed]

theorem single_shared_piece_relation (J K : GammaInterval sharedOld single shared_terminates singleSharedGamma) :
    GammaPieceOrbit sharedOld single shared_terminates singleSharedGamma J K ↔ J = K := by
  constructor
  · intro hr
    obtain ⟨m,n,he⟩ := (gamma_piece_native_iff _ _ _ _ J K).mp hr
    rw [single_shared_self_power_fixed, single_shared_self_power_fixed] at he
    exact Subtype.ext he
  · rintro rfl
    exact gamma_piece_orbit_refl _ _ _ _ J

noncomputable def singleSharedInterval (i : Fin 2) : GammaInterval sharedOld single shared_terminates singleSharedGamma :=
  ⟨singleInterval sharedOld shared_terminates i, single_shared_gamma_all _⟩

noncomputable def singleSharedLabel (J : Interval sharedOld single shared_terminates) : Fin 2 :=
  if (intervalEnd sharedOld single shared_terminates J).val.side = .north then 0 else 1

theorem single_shared_label_at (i : Fin 2) : singleSharedLabel (singleInterval sharedOld shared_terminates i) = i := by
  unfold singleSharedLabel
  rw [show intervalEnd sharedOld single shared_terminates (singleInterval sharedOld shared_terminates i) = singleEntry i from
    intervalEntry_of_entry _ _ _ _]
  have hc : ∀ i : Fin 2, (if (singleEntry i).val.side = .north then (0 : Fin 2) else 1) = i := by decide
  exact hc i

noncomputable def singleSharedPieceLabel : GammaPiece sharedOld single shared_terminates singleSharedGamma → Fin 2 :=
  Quotient.lift (fun J => singleSharedLabel J.val)
    (fun J K hr => congrArg (fun L => singleSharedLabel L.val) ((single_shared_piece_relation J K).mp hr))

theorem single_shared_piece_label_injective {P Q : GammaPiece sharedOld single shared_terminates singleSharedGamma}
    (equal : singleSharedPieceLabel P = singleSharedPieceLabel Q) : P = Q := by
  induction P using Quotient.inductionOn with
  | h J =>
    induction Q using Quotient.inductionOn with
    | h K =>
      obtain ⟨i,hJ⟩ := single_interval_cover sharedOld shared_terminates J.val
      obtain ⟨j,hK⟩ := single_interval_cover sharedOld shared_terminates K.val
      change singleSharedLabel J.val = singleSharedLabel K.val at equal
      rw [hJ,hK,single_shared_label_at,single_shared_label_at] at equal
      exact Quotient.sound (s := gammaPieceSetoid _ _ _ _) ((single_shared_piece_relation J K).mpr
        (Subtype.ext (hJ.trans ((congrArg (singleInterval sharedOld shared_terminates) equal).trans hK.symm))))

theorem single_shared_piece_label_surjective (i : Fin 2) : ∃ P, singleSharedPieceLabel P = i :=
  ⟨pieceOf _ _ _ _ (singleSharedInterval i),single_shared_label_at i⟩

theorem single_shared_two_gamma_pieces : HasCardinality (GammaPiece sharedOld single shared_terminates singleSharedGamma) 2 :=
  ⟨canonicalBijection singleSharedPieceLabel single_shared_piece_label_injective single_shared_piece_label_surjective⟩

noncomputable def c1SingleX : SingleSite c1Old c1F c1_terminates c1Gamma := ⟨c1X,c1_single c1X⟩
noncomputable def c1SingleY : SingleSite c1Old c1F c1_terminates c1Gamma := ⟨c1Y,c1_single c1Y⟩

noncomputable def c1Companion : Companion c1Old c1F c1_terminates c1Gamma :=
  ⟨ownerOld c1Old c1F c1_terminates (c1Interval 1),
    fun he => (by decide : c1Parity 1 ≠ 0) ((c1_owner_iff 1).mp he)⟩

theorem c1_single_visits :
    gammaVisit c1Old c1F c1_terminates c1Gamma c1SingleX = c1Entry 0 ∧
    companionVisit c1Old c1F c1_terminates c1Gamma c1SingleX = c1Entry 1 ∧
    gammaVisit c1Old c1F c1_terminates c1Gamma c1SingleY = c1Entry 2 ∧
    companionVisit c1Old c1F c1_terminates c1Gamma c1SingleY = c1Entry 3 := by
  have hx : gammaVisit c1Old c1F c1_terminates c1Gamma c1SingleX = cellFirstEntry c1F c1X :=
    gamma_visit_first _ _ _ _ c1SingleX rfl
  have hy : gammaVisit c1Old c1F c1_terminates c1Gamma c1SingleY = cellFirstEntry c1F c1Y :=
    gamma_visit_first _ _ _ _ c1SingleY (by
      change ownerOld c1Old c1F c1_terminates (siteInterval c1Old c1F c1_terminates c1Y false) = c1Gamma
      rw [c1_site_labels.2.2.1]
      exact (c1_owner_iff 2).mpr rfl)
  have ports : cellFirstEntry c1F c1X = c1Entry 0 ∧ cellSecondEntry c1F c1X = c1Entry 1 ∧
      cellFirstEntry c1F c1Y = c1Entry 2 ∧ cellSecondEntry c1F c1Y = c1Entry 3 := by decide
  refine ⟨hx.trans ports.1,?_,hy.trans ports.2.2.1,?_⟩
  · change oppositeEntry c1F (gammaVisit _ _ _ _ c1SingleX) = _
    rw [hx]
    exact ports.2.1
  · change oppositeEntry c1F (gammaVisit _ _ _ _ c1SingleY) = _
    rw [hy]
    exact ports.2.2.2

theorem c1_companion_sites : companionOf c1Old c1F c1_terminates c1Gamma c1SingleX = c1Companion ∧
    companionOf c1Old c1F c1_terminates c1Gamma c1SingleY = c1Companion := by
  constructor
  · apply Subtype.ext
    change ownerOldVisit c1Old c1F c1_terminates (companionVisit _ _ _ _ c1SingleX) = _
    rw [c1_single_visits.2.1]
    rfl
  · apply Subtype.ext
    change ownerOldVisit c1Old c1F c1_terminates (companionVisit _ _ _ _ c1SingleY) = _
    rw [c1_single_visits.2.2.2]
    exact (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mpr ((c1_old_orbits 3 1).mpr rfl)

noncomputable def c1CompanionSiteX : CompanionSite c1Old c1F c1_terminates c1Gamma c1Companion :=
  ⟨c1SingleX,c1_companion_sites.1⟩

noncomputable def c1CompanionSiteY : CompanionSite c1Old c1F c1_terminates c1Gamma c1Companion :=
  ⟨c1SingleY,c1_companion_sites.2⟩

theorem c1_old_outgoing_one : outgoingOld c1Old c1F c1_terminates (c1Entry 1) = c1Interval 3 :=
  (old_visit_flanks _ _ _ (c1Entry 1)).symm.trans (c1_old_successor 1)

theorem c1_old_outgoing_three : outgoingOld c1Old c1F c1_terminates (c1Entry 3) = c1Interval 1 :=
  (old_visit_flanks _ _ _ (c1Entry 3)).symm.trans (c1_old_successor 3)

theorem c1_site_rotation :
    (companionSiteRotation c1Old c1F c1_terminates c1Gamma c1_star c1Companion).toFun c1CompanionSiteX = c1CompanionSiteY ∧
    (companionSiteRotation c1Old c1F c1_terminates c1Gamma c1_star c1Companion).toFun c1CompanionSiteY = c1CompanionSiteX := by
  constructor
  · apply bijection_injective (companionVisitSiteBijection _ _ _ _ c1_star c1Companion).symm
    apply Subtype.ext
    change companionVisit _ _ _ _ ((companionSiteRotation _ _ _ _ c1_star c1Companion).toFun c1CompanionSiteX).val =
      companionVisit _ _ _ _ c1SingleY
    rw [companion_site_rotation_visit]
    change oldEndVisit c1Old c1F c1_terminates (outgoingOld c1Old c1F c1_terminates
      (companionVisit _ _ _ _ c1SingleX)) = companionVisit _ _ _ _ c1SingleY
    rw [c1_single_visits.2.1, c1_single_visits.2.2.2, c1_old_outgoing_one]
    exact intervalEntry_of_entry _ _ _ _
  · apply bijection_injective (companionVisitSiteBijection _ _ _ _ c1_star c1Companion).symm
    apply Subtype.ext
    change companionVisit _ _ _ _ ((companionSiteRotation _ _ _ _ c1_star c1Companion).toFun c1CompanionSiteY).val =
      companionVisit _ _ _ _ c1SingleX
    rw [companion_site_rotation_visit]
    change oldEndVisit c1Old c1F c1_terminates (outgoingOld c1Old c1F c1_terminates
      (companionVisit _ _ _ _ c1SingleY)) = companionVisit _ _ _ _ c1SingleX
    rw [c1_single_visits.2.2.2, c1_single_visits.2.1, c1_old_outgoing_three]
    exact intervalEntry_of_entry _ _ _ _

theorem c1_same_site_flanks :
    pieceOf _ _ _ _ (gammaIncoming c1Old c1F c1_terminates c1Gamma c1SingleX) =
      pieceOf _ _ _ _ (gammaOutgoing c1Old c1F c1_terminates c1Gamma c1SingleX) ∧
    pieceOf _ _ _ _ (gammaIncoming c1Old c1F c1_terminates c1Gamma c1SingleY) =
      pieceOf _ _ _ _ (gammaOutgoing c1Old c1F c1_terminates c1Gamma c1SingleY) :=
  ⟨single_site_flanks_same_piece _ _ _ _ _,single_site_flanks_same_piece _ _ _ _ _⟩

noncomputable def singleBlankSite : SingleSite blank single (blank_terminates single) (singleBlankGamma 0) :=
  ⟨singleCell,single_blank_single 0⟩

noncomputable def singleBlankCompanion : Companion blank single (blank_terminates single) (singleBlankGamma 0) :=
  companionOf _ _ _ _ singleBlankSite

noncomputable def singleBlankCompanionSite : CompanionSite blank single (blank_terminates single) (singleBlankGamma 0) singleBlankCompanion :=
  ⟨singleBlankSite,rfl⟩

theorem single_companion_site_unique
    (x : CompanionSite blank single (blank_terminates single) (singleBlankGamma 0) singleBlankCompanion) : x = singleBlankCompanionSite := by
  apply Subtype.ext
  apply Subtype.ext
  exact single_cell_unique x.val.val

theorem single_site_rotation_fixed :
    (companionSiteRotation blank single (blank_terminates single) (singleBlankGamma 0)
      (single_blank_star 0) singleBlankCompanion).toFun singleBlankCompanionSite = singleBlankCompanionSite :=
  single_companion_site_unique _

noncomputable def adjacentSingleY : SingleSite blank adjacent (blank_terminates adjacent) (adjacentGamma 0) :=
  ⟨adjY,adjacent_single_positive adjY⟩

theorem adjacent_empty_same_site :
    FirstReturn blank adjacent (adjEntry 3).val adjacentEast 0 ∧
    (gammaIncoming blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacentSingleY).val = adjInterval 3 ∧
    (gammaOutgoing blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacentSingleY).val = adjInterval 0 ∧
    sitePiece blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacentSingleY =
      pieceOf _ _ _ _ (gammaOutgoing blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacentSingleY) := by
  have hn : ownerOld blank adjacent (blank_terminates adjacent) (siteInterval blank adjacent (blank_terminates adjacent) adjY false) ≠
      adjacentGamma 0 := fun he => (by decide : adjOldLabel 2 ≠ adjOldLabel 0) (adj_owner_colour 2 0 he)
  have hv := gamma_visit_second _ _ _ _ adjacentSingleY hn
  have port : cellSecondEntry adjacent adjY = adjEntry 3 := by decide
  refine ⟨adjacent_empty_D.1,?_,?_,site_piece_outgoing _ _ _ _ _⟩
  · change incomingOld _ _ _ (gammaVisit _ _ _ _ adjacentSingleY) = _
    rw [hv]
    change incomingOld _ _ _ (cellSecondEntry adjacent adjY) = _
    rw [port]
    rfl
  · change outgoingOld _ _ _ (gammaVisit _ _ _ _ adjacentSingleY) = _
    rw [hv]
    change outgoingOld _ _ _ (cellSecondEntry adjacent adjY) = _
    rw [port,adjacent_outgoing_table]
    rfl

theorem single_shared_two_piece_components : HasCardinality (PieceComponent sharedOld single shared_terminates singleSharedGamma) 2 := by
  obtain ⟨e⟩ := single_shared_two_gamma_pieces
  exact ⟨(noCompanionPieceBijection _ _ _ _ single_shared_no_companion).trans e⟩

theorem c1_one_piece_component : HasCardinality (PieceComponent c1Old c1F c1_terminates c1Gamma) 1 :=
  piece_singleton_cardinality _ _ _ _ (gamma_no_self_one_piece _ _ _ _ c1_no_self)

theorem c1_repeated_companion_darts :
    (⟨c1Companion,c1CompanionSiteX⟩ : CompanionDart c1Old c1F c1_terminates c1Gamma) ≠ ⟨c1Companion,c1CompanionSiteY⟩ ∧
    pieceVertexOf c1Old c1F c1_terminates c1Gamma ⟨c1Companion,c1CompanionSiteX⟩ =
      pieceVertexOf c1Old c1F c1_terminates c1Gamma ⟨c1Companion,c1CompanionSiteY⟩ ∧
    companionEdgeOf c1Old c1F c1_terminates c1Gamma ⟨c1Companion,c1CompanionSiteX⟩ =
      companionEdgeOf c1Old c1F c1_terminates c1Gamma ⟨c1Companion,c1CompanionSiteY⟩ := by
  refine ⟨?_,gamma_no_self_one_piece _ _ _ _ c1_no_self _ _,rfl⟩
  intro he
  have hc := congrArg (fun d : CompanionDart c1Old c1F c1_terminates c1Gamma => d.2.val.val.val) he
  change (0,0) = (0,1) at hc
  exact (by decide : ((0,0) : Cell) ≠ (0,1)) hc

theorem single_unary_attachment :
    PieceIncidence blank single (blank_terminates single) (singleBlankGamma 0)
      (sitePiece _ _ _ _ singleBlankSite) singleBlankCompanion ∧
    ∀ P, PieceIncidence blank single (blank_terminates single) (singleBlankGamma 0) P singleBlankCompanion → P = sitePiece _ _ _ _ singleBlankSite := by
  refine ⟨⟨singleBlankCompanionSite,rfl⟩,?_⟩
  rintro P ⟨x,hx⟩
  rw [single_companion_site_unique x] at hx
  exact hx.symm

noncomputable def adjacentSingleX : SingleSite blank adjacent (blank_terminates adjacent) (adjacentGamma 0) :=
  ⟨adjX,adjacent_single_positive adjX⟩

noncomputable def adjacentCompanionX : Companion blank adjacent (blank_terminates adjacent) (adjacentGamma 0) :=
  companionOf _ _ _ _ adjacentSingleX
noncomputable def adjacentCompanionY : Companion blank adjacent (blank_terminates adjacent) (adjacentGamma 0) :=
  companionOf _ _ _ _ adjacentSingleY
noncomputable def adjacentCompanionSiteX : CompanionSite blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacentCompanionX :=
  ⟨adjacentSingleX,rfl⟩
noncomputable def adjacentCompanionSiteY : CompanionSite blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacentCompanionY :=
  ⟨adjacentSingleY,rfl⟩

theorem adjacent_companion_labels : adjacentCompanionX.val = adjacentGamma 1 ∧ adjacentCompanionY.val = adjacentGamma 2 := by
  constructor
  · change ownerOldVisit blank adjacent (blank_terminates adjacent) (oppositeEntry adjacent (gammaVisit _ _ _ _ adjacentSingleX)) = _
    rw [gamma_visit_first _ _ _ _ adjacentSingleX rfl]
    rfl
  · have hn : ownerOld blank adjacent (blank_terminates adjacent) (siteInterval _ _ _ adjY false) ≠ adjacentGamma 0 :=
      fun he => (by decide : adjOldLabel 2 ≠ adjOldLabel 0) (adj_owner_colour 2 0 he)
    change ownerOldVisit blank adjacent (blank_terminates adjacent) (oppositeEntry adjacent (gammaVisit _ _ _ _ adjacentSingleY)) = _
    rw [gamma_visit_second _ _ _ _ adjacentSingleY hn]
    change ownerOldVisit blank adjacent (blank_terminates adjacent) (oppositeEntry adjacent (oppositeEntry adjacent (cellFirstEntry adjacent adjY))) = _
    rw [opposite_old_visit_involutive]
    rfl

theorem adjacent_distinct_identical_hyperedges : adjacentCompanionX ≠ adjacentCompanionY ∧
    ∀ P : GammaPiece blank adjacent (blank_terminates adjacent) (adjacentGamma 0),
      PieceIncidence _ _ _ _ P adjacentCompanionX ↔ PieceIncidence _ _ _ _ P adjacentCompanionY := by
  refine ⟨?_,?_⟩
  · intro he
    have hc := congrArg Subtype.val he
    rw [adjacent_companion_labels.1,adjacent_companion_labels.2] at hc
    exact (by decide : adjOldLabel 1 ≠ adjOldLabel 2) (adj_owner_colour 1 2 hc)
  · intro P
    have none : ∀ x, ¬ SelfPredicate blank adjacent (blank_terminates adjacent) (adjacentGamma 0) x :=
      fun x hs => self_not_single _ _ _ _ x hs (adjacent_single_positive x)
    exact ⟨fun _ => ⟨adjacentCompanionSiteY,gamma_no_self_one_piece _ _ _ _ none _ _⟩,
      fun _ => ⟨adjacentCompanionSiteX,gamma_no_self_one_piece _ _ _ _ none _ _⟩⟩

theorem c1_all_selection_configuration : selectedConfiguration c1Old c1Selection = c1F.switchConfiguration c1Old := by
  funext c
  rw [selectedConfiguration,attachment_toggles_value c1F _ _ c1Selection.nodup]
  have hit : (∃ x ∈ c1Selection.sites, x.val = c) ↔ c1F.Contains c := by
    constructor
    · rintro ⟨x,_,rfl⟩
      exact x.property
    · intro hc
      have hy : c = (0,0) ∨ c = (0,1) := by
        simpa only [c1F,ExchangedCells.Contains,List.mem_cons,List.not_mem_nil,or_false] using hc
      rcases hy with rfl | rfl
      · exact ⟨c1X,by decide,rfl⟩
      · exact ⟨c1Y,by decide,rfl⟩
  simp only [hit]
  rfl

theorem c1_final_classification (i j : Fin 4) :
    CurrentIntervalOrbit c1Old c1F c1_terminates (c1F.switchConfiguration c1Old) (c1Interval i) (c1Interval j) ↔
      c1FinalLabel i = c1FinalLabel j := by
  rw [← c1_all_selection_configuration]
  exact c1_final_orbits i j

theorem c1_one_component_two_final_curves :
    Star c1Old c1F c1_terminates c1Gamma ∧
    HasCardinality (PieceComponent c1Old c1F c1_terminates c1Gamma) 1 ∧
    HasCardinality (c1F.AffectedComponents (c1F.switchConfiguration c1Old)) 2 := by
  refine ⟨c1_star,c1_one_piece_component,?_⟩
  rw [← c1_all_selection_configuration]
  exact c1_two_actual_final_curves

theorem c1_final_to_piece_not_injective :
    ∃ O P : CurrentIntervalOrbitClass c1Old c1F c1_terminates (c1F.switchConfiguration c1Old),
      O ≠ P ∧ finalToPieceComponent c1Old c1F c1_terminates c1Gamma c1_star O =
        finalToPieceComponent c1Old c1F c1_terminates c1Gamma c1_star P := by
  refine ⟨currentIntervalOrbitClass _ _ _ _ (c1Interval 0),currentIntervalOrbitClass _ _ _ _ (c1Interval 1),?_,?_⟩
  · intro he
    exact (by decide : c1FinalLabel 0 ≠ c1FinalLabel 1)
      ((c1_final_classification 0 1).mp ((currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mp he))
  · obtain ⟨e⟩ := c1_one_piece_component
    apply bijection_injective e
    exact Fin.ext (by have a := (e.toFun (finalToPieceComponent _ _ _ _ c1_star (currentIntervalOrbitClass _ _ _ _ (c1Interval 0)))).isLt
                      have b := (e.toFun (finalToPieceComponent _ _ _ _ c1_star (currentIntervalOrbitClass _ _ _ _ (c1Interval 1)))).isLt
                      omega)

/-- Distinct actual affected curve identities have the same attachment component. -/
theorem c1_affected_to_piece_not_injective :
    ∃ A B : c1F.AffectedComponents (c1F.switchConfiguration c1Old), A ≠ B ∧
      affectedCurveToPieceComponent c1Old c1F c1_terminates c1Gamma c1_star A =
        affectedCurveToPieceComponent c1Old c1F c1_terminates c1Gamma c1_star B := by
  obtain ⟨O,P,ne,eq⟩ := c1_final_to_piece_not_injective
  let e := currentIntervalOrbitReconstructionBijection c1Old c1F c1_terminates _ (c1F.unchanged_off_set c1Old)
  refine ⟨e.toFun O,e.toFun P,fun he => ne (bijection_injective e he),?_⟩
  change finalToPieceComponent _ _ _ _ c1_star (e.invFun (e.toFun O)) =
    finalToPieceComponent _ _ _ _ c1_star (e.invFun (e.toFun P))
  rw [e.left_inv,e.left_inv]
  exact eq

theorem single_shared_isolated (P : GammaPiece sharedOld single shared_terminates singleSharedGamma)
    (x : SingleSite sharedOld single shared_terminates singleSharedGamma) : sitePiece _ _ _ _ x ≠ P :=
  False.elim (self_not_single _ _ _ _ x.val (single_shared_self x.val) x.property)

theorem single_shared_isolated_final_orbit (P : GammaPiece sharedOld single shared_terminates singleSharedGamma) :
    ∃ O : CurrentIntervalOrbitClass sharedOld single shared_terminates (single.switchConfiguration sharedOld),
      ∀ J : Interval sharedOld single shared_terminates,
        currentIntervalOrbitClass _ _ _ (single.switchConfiguration sharedOld) J = O ↔
          currentIntervalOrbitClass _ _ _ (selfConfiguration _ _ _ singleSharedGamma) J = gammaPieceInSelf _ _ _ _ P :=
  isolated_piece_one_final_orbit _ _ _ _ single_shared_star P (single_shared_isolated P)

/-- Two isolated blocks and their different physical curves still meet the same cell. -/
theorem single_shared_different_curves_same_cell :
    (single.switchConfiguration sharedOld).curveComponent (single.global (singleEntry 0).val) ≠
      (single.switchConfiguration sharedOld).curveComponent (single.global (singleEntry 1).val) ∧
    (singleEntry 0).val.cell = (singleEntry 1).val.cell := by
  refine ⟨?_,singleton_shared_distinct_same_cell.2⟩
  intro he
  let e := currentIntervalOrbitReconstructionBijection sharedOld single shared_terminates _ (single.unchanged_off_set sharedOld)
  have hn : currentIntervalOrbitClass sharedOld single shared_terminates (single.switchConfiguration sharedOld) (singleInterval sharedOld shared_terminates 0) =
      currentIntervalOrbitClass sharedOld single shared_terminates (single.switchConfiguration sharedOld) (singleInterval sharedOld shared_terminates 1) := by
    apply bijection_injective e
    apply Subtype.ext
    have h0 := current_reconstruction_class sharedOld single shared_terminates (single.switchConfiguration sharedOld)
      (single.unchanged_off_set sharedOld) (singleInterval sharedOld shared_terminates 0)
    have h1 := current_reconstruction_class sharedOld single shared_terminates (single.switchConfiguration sharedOld)
      (single.unchanged_off_set sharedOld) (singleInterval sharedOld shared_terminates 1)
    rw [show intervalEnd sharedOld single shared_terminates (singleInterval sharedOld shared_terminates 0) = singleEntry 0
      from intervalEntry_of_entry _ _ _ _] at h0
    rw [show intervalEnd sharedOld single shared_terminates (singleInterval sharedOld shared_terminates 1) = singleEntry 1
      from intervalEntry_of_entry _ _ _ _] at h1
    exact h0.trans (he.trans h1.symm)
  obtain ⟨m,n,hm⟩ := (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mp hn
  rw [← single_shared_self_configuration,single_shared_self_power_fixed,single_shared_self_power_fixed] at hm
  exact singleton_shared_distinct_same_cell.1 hm

end TurmiteLean.Phase3.GammaStarExamples
