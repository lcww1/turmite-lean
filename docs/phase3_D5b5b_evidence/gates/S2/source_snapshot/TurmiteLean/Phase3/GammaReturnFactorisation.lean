import TurmiteLean.Phase3.GammaSlots
import TurmiteLean.Phase3.GammaReturn
import TurmiteLean.Phase3.CompanionHypergraph

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (γ : MarkedOldOrbit T F h)

theorem single_factor_off_self (x : SingleSite T F h γ) (J : Interval T F h)
    (self : SelfPredicate T F h γ (intervalEnd T F h J).val.cell) :
    intervalEndSwitch T F h x.val J = J := by
  classical
  by_cases he : intervalEndSwitch T F h x.val J = J
  · exact he
  · have cell := (interval_end_switch_support T F h x.val J).mp he
    have cells : (intervalEnd T F h J).val.cell = x.val := Subtype.ext cell
    exact False.elim (self_not_single T F h γ x.val (cells ▸ self) x.property)

theorem single_product_off_self (xs : List F.CellIn)
    (selected : ∀ x ∈ xs, SinglePredicate T F h γ x) (J : Interval T F h)
    (self : SelfPredicate T F h γ (intervalEnd T F h J).val.cell) :
    endSwitchProduct T F h (xs.map Subtype.val) J = J := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change endSwitchAt T F h x.val (endSwitchProduct T F h (xs.map Subtype.val) J) = J
    rw [ih (fun y hy => selected y (by simp [hy])),end_switch_at_selected_cell]
    exact single_factor_off_self T F h γ ⟨x,selected x (by simp)⟩ J self

variable (star : Star T F h γ)

theorem final_successor_off_slots (star : Star T F h γ) (I : GammaInterval T F h γ)
    (off : ¬ ∃ x : SingleSite T F h γ, gammaIncoming T F h γ x = I) :
    currentSuccessor T F h (F.switchConfiguration T) I.val = ((gammaRestriction T F h γ).toFun I).val := by
  rw [← self_then_single_configuration T F h γ star]
  change currentSuccessor T F h (toggleSites (selfConfiguration T F h γ) (singleSelection T F h γ).sites) I.val = _
  rw [selected_successor_factorisation,
    single_product_off_self T F h γ _ (fun x hx => (single_selection_mem T F h γ x).mp hx) I.val
      (gamma_off_slots_self T F h γ I off)]
  rfl

theorem gamma_return_off_slots (I : GammaInterval T F h γ)
    (off : ¬ ∃ x : SingleSite T F h γ, gammaIncoming T F h γ x = I) :
    (gammaReturnPermutation T F h γ star).toFun I = (gammaRestriction T F h γ).toFun I :=
  gamma_return_from_one_step T F h γ star I _ (final_successor_off_slots T F h γ star I off)

theorem gamma_return_at_slot (K : Companion T F h γ) (x : CompanionSite T F h γ K) :
    (gammaReturnPermutation T F h γ star).toFun (gammaIncoming T F h γ x.val) =
      (gammaRestriction T F h γ).toFun (gammaIncoming T F h γ ((companionSiteRotation T F h γ star K).toFun x).val) := by
  have route := companion_attachment_routing T F h γ star K x
  apply gamma_return_from_two_steps T F h γ star
  · rw [route.1,owner_old_outgoing]
    exact companion_visit_owner_ne T F h γ x.val
  · rw [route.1,route.2,single_site_successor]

theorem gamma_return_factorisation_pointwise (I : GammaInterval T F h γ) :
    (gammaReturnPermutation T F h γ star).toFun I =
      (gammaRestriction T F h γ).toFun ((companionSlotProduct T F h γ star).toFun I) := by
  classical
  by_cases slot : ∃ x : SingleSite T F h γ, gammaIncoming T F h γ x = I
  · obtain ⟨x,rfl⟩ := slot
    let K := companionOf T F h γ x
    let y : CompanionSite T F h γ K := ⟨x,rfl⟩
    exact (gamma_return_at_slot T F h γ star K y).trans
      (congrArg (gammaRestriction T F h γ).toFun (companion_slot_product_on T F h γ star K y).symm)
  · rw [companion_slot_product_off T F h γ star I slot]
    exact gamma_return_off_slots T F h γ star I slot

theorem gamma_return_inverse_factorisation (I : GammaInterval T F h γ) :
    (gammaReturnPermutation T F h γ star).invFun I =
      (companionSlotProduct T F h γ star).invFun ((gammaRestriction T F h γ).invFun I) := by
  apply bijection_injective (gammaReturnPermutation T F h γ star)
  rw [(gammaReturnPermutation T F h γ star).right_inv,gamma_return_factorisation_pointwise,
    (companionSlotProduct T F h γ star).right_inv,(gammaRestriction T F h γ).right_inv]

/-- Right-to-left composition: the companion slot product acts first. -/
theorem gamma_return_factorisation :
    gammaReturnPermutation T F h γ star =
      (companionSlotProduct T F h γ star).trans (gammaRestriction T F h γ) := by
  apply phase2_bijection_ext
  · funext I
    exact gamma_return_factorisation_pointwise T F h γ star I
  · funext I
    exact gamma_return_inverse_factorisation T F h γ star I

end TurmiteLean.Phase3
