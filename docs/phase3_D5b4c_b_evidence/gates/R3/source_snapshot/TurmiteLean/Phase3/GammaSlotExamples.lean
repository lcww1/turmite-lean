import TurmiteLean.Phase3.GammaSlots
import TurmiteLean.Phase3.GammaPhysicalExamples

namespace TurmiteLean.Phase3.GammaSlotExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing GeometricExamples SwitchExamples
open LocalIncidenceExamples InteractionBlocksExamples GammaStarExamples GammaPhysicalExamples

theorem unary_occupied_slot : CompanionSlotPredicate blank single (blank_terminates single) (singleBlankGamma 0)
    singleBlankCompanion (gammaIncoming _ _ _ _ singleBlankSite) := ⟨singleBlankCompanionSite,rfl⟩

theorem unary_slot_rotation_identity (I : GammaInterval blank single (blank_terminates single) (singleBlankGamma 0)) :
    (companionSlotRotation _ _ _ _ (single_blank_star 0) singleBlankCompanion).toFun I = I := by
  apply companion_slot_rotation_eq_id_of_sites_fixed
  intro x
  rw [single_companion_site_unique x]
  exact single_site_rotation_fixed

theorem c1_slots_distinct : gammaIncoming c1Old c1F c1_terminates c1Gamma c1SingleX ≠ gammaIncoming _ _ _ _ c1SingleY := by
  intro he
  have hx := gammaIncoming_injective _ _ _ _ he
  have hc := congrArg (fun x : SingleSite c1Old c1F c1_terminates c1Gamma => x.val.val) hx
  exact (by decide : ((0,0) : Cell) ≠ (0,1)) hc

theorem c1_slot_rotation :
    (companionSlotRotation c1Old c1F c1_terminates c1Gamma c1_star c1Companion).toFun (gammaIncoming _ _ _ _ c1SingleX) =
      gammaIncoming _ _ _ _ c1SingleY ∧
    (companionSlotRotation c1Old c1F c1_terminates c1Gamma c1_star c1Companion).toFun (gammaIncoming _ _ _ _ c1SingleY) =
      gammaIncoming _ _ _ _ c1SingleX := by
  constructor
  · exact (companion_slot_rotation_on _ _ _ _ c1_star c1Companion c1CompanionSiteX).trans
      (congrArg (fun x : CompanionSite c1Old c1F c1_terminates c1Gamma c1Companion => gammaIncoming _ _ _ _ x.val) c1_site_rotation.1)
  · exact (companion_slot_rotation_on _ _ _ _ c1_star c1Companion c1CompanionSiteY).trans
      (congrArg (fun x : CompanionSite c1Old c1F c1_terminates c1Gamma c1Companion => gammaIncoming _ _ _ _ x.val) c1_site_rotation.2)

theorem c1_product_uses_one_companion : companionEnumeration c1Old c1F c1_terminates c1Gamma = [c1Companion] := by
  have cover (K : Companion c1Old c1F c1_terminates c1Gamma) : K = c1Companion := by
    obtain ⟨x,_⟩ := companion_site_nonempty _ _ _ _ c1_star K
    rcases c1_cell_cover x.val.val with hx | hy
    · have he : x.val = c1SingleX := Subtype.ext hx
      exact x.property.symm.trans ((congrArg (companionOf _ _ _ _) he).trans c1_companion_sites.1)
    · have he : x.val = c1SingleY := Subtype.ext hy
      exact x.property.symm.trans ((congrArg (companionOf _ _ _ _) he).trans c1_companion_sites.2)
  have perm := (List.perm_ext_iff_of_nodup (companion_enumeration_nodup _ _ _ _) (by simp : [c1Companion].Nodup)).mpr
    (fun K => ⟨fun _ => by simp [cover K],fun _ => companion_enumeration_mem _ _ _ _ c1_star K⟩)
  have hl := perm.length_eq
  cases he : companionEnumeration c1Old c1F c1_terminates c1Gamma with
  | nil => rw [he] at hl; simp at hl
  | cons K L =>
    rw [he] at hl
    have hn : L.length = 0 := by simp only [List.length_cons,List.length_nil] at hl; omega
    rw [List.eq_nil_of_length_eq_zero hn,cover K]

theorem adjacent_identical_support_disjoint_slots : adjacentCompanionX ≠ adjacentCompanionY ∧
    ∀ I : GammaInterval blank adjacent (blank_terminates adjacent) (adjacentGamma 0),
      CompanionSlotPredicate _ _ _ _ adjacentCompanionX I → ¬ CompanionSlotPredicate _ _ _ _ adjacentCompanionY I :=
  ⟨adjacent_distinct_identical_hyperedges.1,
    companion_slot_disjoint _ _ _ _ _ _ adjacent_distinct_identical_hyperedges.1⟩

theorem adjacent_empty_slot :
    (gammaIncoming blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacentSingleY).val = adjInterval 3 ∧
      FirstReturn blank adjacent (adjEntry 3).val adjacentEast 0 :=
  ⟨adjacent_empty_same_site.2.1,adjacent_empty_D.1⟩

theorem triple_slot_rotation (i : Fin 3) :
    (companionSlotRotation tripleOld tripleF triple_terminates tripleGamma triple_star tripleCompanion).toFun
      (gammaIncoming _ _ _ _ (tripleSingle i)) = gammaIncoming _ _ _ _ (tripleSingle (tripleNextSite i)) := by
  exact (companion_slot_rotation_on _ _ _ _ triple_star tripleCompanion (tripleCompanionSite i)).trans
    (congrArg (fun x : CompanionSite tripleOld tripleF triple_terminates tripleGamma tripleCompanion => gammaIncoming _ _ _ _ x.val)
      (triple_site_rotation i))

theorem two_piece_site_rotation_y :
    (companionSiteRotation twoPieceOld tripleF two_piece_terminates twoPieceGamma two_piece_star twoPieceCompanion).toFun twoPieceSiteY = twoPieceSiteZ := by
  apply bijection_injective (companionVisitSiteBijection _ _ _ _ two_piece_star twoPieceCompanion).symm
  apply Subtype.ext
  change companionVisit _ _ _ _ ((companionSiteRotation _ _ _ _ two_piece_star twoPieceCompanion).toFun twoPieceSiteY).val =
    companionVisit _ _ _ _ twoPieceSingleZ
  rw [companion_site_rotation_visit]
  change oldEndVisit twoPieceOld tripleF two_piece_terminates (outgoingOld _ _ _ (companionVisit _ _ _ _ twoPieceSingleY)) = _
  rw [two_piece_single_roles.2.1,two_piece_outgoing_two,two_piece_single_roles.2.2.2]
  exact intervalEntry_of_entry _ _ _ _

theorem two_piece_site_rotation_z :
    (companionSiteRotation twoPieceOld tripleF two_piece_terminates twoPieceGamma two_piece_star twoPieceCompanion).toFun twoPieceSiteZ = twoPieceSiteY := by
  apply bijection_injective (companionVisitSiteBijection _ _ _ _ two_piece_star twoPieceCompanion).symm
  apply Subtype.ext
  change companionVisit _ _ _ _ ((companionSiteRotation _ _ _ _ two_piece_star twoPieceCompanion).toFun twoPieceSiteZ).val =
    companionVisit _ _ _ _ twoPieceSingleY
  rw [companion_site_rotation_visit]
  change oldEndVisit twoPieceOld tripleF two_piece_terminates (outgoingOld _ _ _ (companionVisit _ _ _ _ twoPieceSingleZ)) = _
  rw [two_piece_single_roles.2.2.2,two_piece_single_roles.2.1]
  have out : outgoingOld twoPieceOld tripleF two_piece_terminates (tripleEntry 5) = tripleInterval twoPieceOld two_piece_terminates 2 :=
    (old_visit_flanks _ _ _ _).symm.trans (two_piece_old_successor 5)
  rw [out]
  exact intervalEntry_of_entry _ _ _ _

theorem two_piece_slot_rotation :
    (companionSlotRotation twoPieceOld tripleF two_piece_terminates twoPieceGamma two_piece_star twoPieceCompanion).toFun
      (gammaIncoming _ _ _ _ twoPieceSingleY) = gammaIncoming _ _ _ _ twoPieceSingleZ ∧
    sitePiece twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceSingleY ≠ sitePiece _ _ _ _ twoPieceSingleZ := by
  refine ⟨?_,two_piece_site_pieces_distinct⟩
  exact (companion_slot_rotation_on _ _ _ _ two_piece_star twoPieceCompanion twoPieceSiteY).trans
    (congrArg (fun x : CompanionSite twoPieceOld tripleF two_piece_terminates twoPieceGamma twoPieceCompanion => gammaIncoming _ _ _ _ x.val)
      two_piece_site_rotation_y)

theorem shared_no_companion_product (I : GammaInterval sharedOld single shared_terminates singleSharedGamma) :
    companionEnumeration sharedOld single shared_terminates singleSharedGamma = [] ∧
      (companionSlotProduct _ _ _ _ single_shared_star).toFun I = I :=
  ⟨companion_enumeration_empty _ _ _ _ single_shared_no_companion,
    companion_slot_product_no_companions _ _ _ _ single_shared_star single_shared_no_companion I⟩

end TurmiteLean.Phase3.GammaSlotExamples
