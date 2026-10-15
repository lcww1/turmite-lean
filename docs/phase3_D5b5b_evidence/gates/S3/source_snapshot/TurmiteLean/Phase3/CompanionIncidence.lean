import TurmiteLean.Phase3.GammaPieces

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (γ : MarkedOldOrbit T F h)

noncomputable def companionOf (x : SingleSite T F h γ) : Companion T F h γ :=
  ⟨ownerOldVisit T F h (companionVisit T F h γ x), companion_visit_owner_ne T F h γ x⟩

abbrev CompanionSite (K : Companion T F h γ) := {x : SingleSite T F h γ // companionOf T F h γ x = K}
abbrev CompanionVisit (K : Companion T F h γ) := {v : OldVisit F // ownerOldVisit T F h v = K.val}

/-- A non-γ old visit determines its physical Single site under explicit STAR. -/
noncomputable def singleSiteOfNonGammaVisit (star : Star T F h γ) (v : OldVisit F)
    (nonGamma : ownerOldVisit T F h v ≠ γ) : SingleSite T F h γ := by
  have notSelf : ¬ SelfPredicate T F h γ v.val.cell := by
    intro hs
    rcases (cell_entry_pair F v.val.cell v).mp rfl with hf | hz
    · exact nonGamma (hf ▸ hs.1)
    · exact nonGamma (hz ▸ hs.2)
  exact ⟨v.val.cell, ((star_site_classification T F h γ star v.val.cell).1).resolve_left notSelf⟩

theorem single_site_of_visit_cell (star : Star T F h γ) (v : OldVisit F)
    (nonGamma : ownerOldVisit T F h v ≠ γ) :
    (singleSiteOfNonGammaVisit T F h γ star v nonGamma).val = v.val.cell := rfl

theorem single_site_of_visit_companion (star : Star T F h γ) (v : OldVisit F)
    (nonGamma : ownerOldVisit T F h v ≠ γ) :
    companionVisit T F h γ (singleSiteOfNonGammaVisit T F h γ star v nonGamma) = v :=
  (non_gamma_visit_unique T F h γ _ v rfl nonGamma).symm

theorem star_other_visit_gamma (star : Star T F h γ) (v : OldVisit F)
    (nonGamma : ownerOldVisit T F h v ≠ γ) : ownerOldVisit T F h (oppositeEntry F v) = γ := by
  rw [← single_site_of_visit_companion T F h γ star v nonGamma, companion_visit_opposite]
  exact gamma_visit_owner T F h γ _

noncomputable def visitFromCompanionSite (K : Companion T F h γ) (x : CompanionSite T F h γ K) : CompanionVisit T F h γ K :=
  ⟨companionVisit T F h γ x.val, congrArg Subtype.val x.property⟩

noncomputable def siteFromCompanionVisit (star : Star T F h γ) (K : Companion T F h γ)
    (v : CompanionVisit T F h γ K) : CompanionSite T F h γ K := by
  have hn : ownerOldVisit T F h v.val ≠ γ := fun he => K.property (v.property.symm.trans he)
  let x := singleSiteOfNonGammaVisit T F h γ star v.val hn
  refine ⟨x,Subtype.ext ?_⟩
  change ownerOldVisit T F h (companionVisit T F h γ x) = K.val
  rw [single_site_of_visit_companion]
  exact v.property

theorem companion_visit_site_left_inv (star : Star T F h γ) (K : Companion T F h γ)
    (v : CompanionVisit T F h γ K) :
    visitFromCompanionSite T F h γ K (siteFromCompanionVisit T F h γ star K v) = v := by
  apply Subtype.ext
  exact single_site_of_visit_companion T F h γ star v.val
    (fun he => K.property (v.property.symm.trans he))

theorem companion_visit_site_right_inv (star : Star T F h γ) (K : Companion T F h γ)
    (x : CompanionSite T F h γ K) :
    siteFromCompanionVisit T F h γ star K (visitFromCompanionSite T F h γ K x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact companion_visit_cell T F h γ x.val

noncomputable def companionVisitSiteBijection (star : Star T F h γ) (K : Companion T F h γ) :
    Bijection (CompanionVisit T F h γ K) (CompanionSite T F h γ K) where
  toFun := siteFromCompanionVisit T F h γ star K
  invFun := visitFromCompanionSite T F h γ K
  left_inv := companion_visit_site_left_inv T F h γ star K
  right_inv := companion_visit_site_right_inv T F h γ star K

theorem companion_site_nonempty (star : Star T F h γ) (K : Companion T F h γ) :
    ∃ _x : CompanionSite T F h γ K, True := by
  obtain ⟨J,hJ⟩ := marked_old_representative T F h K.val
  exact ⟨siteFromCompanionVisit T F h γ star K
    ⟨oldEndVisit T F h J,(owner_old_end_visit T F h J).trans hJ⟩, trivial⟩

noncomputable def gammaIncoming (x : SingleSite T F h γ) : GammaInterval T F h γ :=
  ⟨incomingOld T F h (gammaVisit T F h γ x), gamma_visit_owner T F h γ x⟩

noncomputable def gammaOutgoing (x : SingleSite T F h γ) : GammaInterval T F h γ :=
  ⟨outgoingOld T F h (gammaVisit T F h γ x),
    (owner_old_outgoing T F h _).trans (gamma_visit_owner T F h γ x)⟩

theorem gamma_visit_first (x : SingleSite T F h γ)
    (first : ownerOld T F h (siteInterval T F h x.val false) = γ) : gammaVisit T F h γ x = cellFirstEntry F x.val := by
  classical
  simp only [gammaVisit, first, ite_true]

theorem gamma_visit_second (x : SingleSite T F h γ)
    (notFirst : ownerOld T F h (siteInterval T F h x.val false) ≠ γ) : gammaVisit T F h γ x = cellSecondEntry F x.val := by
  classical
  simp only [gammaVisit, notFirst, ite_false]

theorem single_incoming_pair (x : SingleSite T F h γ) :
    ((gammaIncoming T F h γ x).val = siteInterval T F h x.val false ∧
      incomingOld T F h (companionVisit T F h γ x) = siteInterval T F h x.val true) ∨
    ((gammaIncoming T F h γ x).val = siteInterval T F h x.val true ∧
      incomingOld T F h (companionVisit T F h γ x) = siteInterval T F h x.val false) := by
  rcases x.property with hf | hz
  · have hv := gamma_visit_first T F h γ x hf.1
    exact Or.inl ⟨congrArg (incomingOld T F h) hv, congrArg (fun v => incomingOld T F h (oppositeEntry F v)) hv⟩
  · have hv := gamma_visit_second T F h γ x hz.2
    refine Or.inr ⟨congrArg (incomingOld T F h) hv,?_⟩
    change incomingOld T F h (oppositeEntry F (gammaVisit T F h γ x)) = _
    rw [hv]
    change incomingOld T F h (oppositeEntry F (oppositeEntry F (cellFirstEntry F x.val))) = _
    rw [opposite_old_visit_involutive]
    rfl

theorem self_factor_off_non_self (x : F.CellIn) (self : SelfPredicate T F h γ x) (J : Interval T F h)
    (off : ¬ SelfPredicate T F h γ (intervalEnd T F h J).val.cell) : intervalEndSwitch T F h x J = J := by
  apply Classical.byContradiction
  intro moved
  have cell : (intervalEnd T F h J).val.cell = x := Subtype.ext ((interval_end_switch_support T F h x J).mp moved)
  exact off (cell.symm ▸ self)

theorem self_product_off_non_self (xs : List F.CellIn) (self : ∀ x ∈ xs, SelfPredicate T F h γ x)
    (J : Interval T F h) (off : ¬ SelfPredicate T F h γ (intervalEnd T F h J).val.cell) :
    endSwitchProduct T F h (xs.map Subtype.val) J = J := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change endSwitchAt T F h x.val (endSwitchProduct T F h (xs.map Subtype.val) J) = _
    rw [ih (fun y hy => self y (by simp [hy])), end_switch_at_selected_cell]
    exact self_factor_off_non_self T F h γ x (self x (by simp)) J off

theorem self_non_self_successor (J : Interval T F h)
    (off : ¬ SelfPredicate T F h γ (intervalEnd T F h J).val.cell) :
    currentSuccessor T F h (selfConfiguration T F h γ) J = currentSuccessor T F h T J := by
  change currentSuccessor T F h (toggleSites T (selfSelection T F h γ).sites) J = _
  rw [selected_successor_factorisation,
    self_product_off_non_self T F h γ _ (fun x hx => (self_selection_mem T F h γ x).mp hx) J off]

theorem single_site_successor (x : SingleSite T F h γ) :
    (gammaRestriction T F h γ).toFun (gammaIncoming T F h γ x) = gammaOutgoing T F h γ x := by
  apply Subtype.ext
  have cell : (intervalEnd T F h (incomingOld T F h (gammaVisit T F h γ x))).val.cell = x.val := by
    rw [incoming_old_end]
    exact Subtype.ext (gamma_visit_cell T F h γ x)
  have off : ¬ SelfPredicate T F h γ (intervalEnd T F h (incomingOld T F h (gammaVisit T F h γ x))).val.cell :=
    fun hs => self_not_single T F h γ x.val (cell ▸ hs) x.property
  change currentSuccessor T F h (selfConfiguration T F h γ) (incomingOld T F h (gammaVisit T F h γ x)) = _
  rw [self_non_self_successor T F h γ _ off]
  exact old_visit_flanks T F h _

theorem single_site_flanks_same_piece (x : SingleSite T F h γ) :
    pieceOf T F h γ (gammaIncoming T F h γ x) = pieceOf T F h γ (gammaOutgoing T F h γ x) :=
  Quotient.sound (s := gammaPieceSetoid T F h γ) ⟨1,0,single_site_successor T F h γ x⟩

noncomputable def sitePiece (x : SingleSite T F h γ) : GammaPiece T F h γ := pieceOf T F h γ (gammaIncoming T F h γ x)

theorem site_piece_outgoing (x : SingleSite T F h γ) :
    sitePiece T F h γ x = pieceOf T F h γ (gammaOutgoing T F h γ x) := single_site_flanks_same_piece T F h γ x

/-- Old directed rotation on K visits: cross its old arc, then the surviving interval. -/
noncomputable def companionVisitNext (K : Companion T F h γ) (v : CompanionVisit T F h γ K) : CompanionVisit T F h γ K :=
  ⟨oldEndVisit T F h (outgoingOld T F h v.val),
    (owner_old_end_visit T F h _).trans ((owner_old_outgoing T F h v.val).trans v.property)⟩

noncomputable def companionVisitPrev (K : Companion T F h γ) (v : CompanionVisit T F h γ K) : CompanionVisit T F h γ K :=
  ⟨oldStartVisit T F h (incomingOld T F h v.val), (owner_old_start_visit T F h _).trans v.property⟩

theorem companion_visit_rotation_left_inv (K : Companion T F h γ) (v : CompanionVisit T F h γ K) :
    companionVisitPrev T F h γ K (companionVisitNext T F h γ K v) = v := by
  apply Subtype.ext
  change oldStartVisit T F h (incomingOld T F h (oldEndVisit T F h (outgoingOld T F h v.val))) = v.val
  rw [incoming_old_of_end, outgoing_old_start_visit]

theorem companion_visit_rotation_right_inv (K : Companion T F h γ) (v : CompanionVisit T F h γ K) :
    companionVisitNext T F h γ K (companionVisitPrev T F h γ K v) = v := by
  apply Subtype.ext
  change intervalEnd T F h (outgoingOld T F h (oldStartVisit T F h (incomingOld T F h v.val))) = v.val
  rw [outgoing_old_of_start, incoming_old_end]

noncomputable def companionVisitRotation (K : Companion T F h γ) :
    Bijection (CompanionVisit T F h γ K) (CompanionVisit T F h γ K) where
  toFun := companionVisitNext T F h γ K
  invFun := companionVisitPrev T F h γ K
  left_inv := companion_visit_rotation_left_inv T F h γ K
  right_inv := companion_visit_rotation_right_inv T F h γ K

theorem companion_visit_rotation_incoming (K : Companion T F h γ) (v : CompanionVisit T F h γ K) :
    incomingOld T F h (companionVisitNext T F h γ K v).val = currentSuccessor T F h T (incomingOld T F h v.val) := by
  change incomingOld T F h (oldEndVisit T F h (outgoingOld T F h v.val)) = _
  rw [incoming_old_of_end]
  exact (old_visit_flanks T F h v.val).symm

noncomputable def companionVisitPower (K : Companion T F h γ) : Nat → CompanionVisit T F h γ K → CompanionVisit T F h γ K
  | 0,v => v
  | n+1,v => companionVisitNext T F h γ K (companionVisitPower K n v)

theorem companion_visit_power_incoming (K : Companion T F h γ) (n : Nat) (v : CompanionVisit T F h γ K) :
    incomingOld T F h (companionVisitPower T F h γ K n v).val = currentIntervalPower T F h T n (incomingOld T F h v.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change incomingOld T F h (companionVisitNext T F h γ K (companionVisitPower T F h γ K n v)).val = _
    rw [companion_visit_rotation_incoming, ih]
    rfl

def CompanionVisitOrbit (K : Companion T F h γ) (v w : CompanionVisit T F h γ K) : Prop :=
  ∃ m n, companionVisitPower T F h γ K m v = companionVisitPower T F h γ K n w

theorem companion_visit_one_orbit (K : Companion T F h γ) (v w : CompanionVisit T F h γ K) :
    CompanionVisitOrbit T F h γ K v w := by
  have owners : ownerOld T F h (incomingOld T F h v.val) = ownerOld T F h (incomingOld T F h w.val) :=
    v.property.trans w.property.symm
  obtain ⟨m,n,he⟩ := (currentIntervalOrbitClass_eq_iff T F h T _ _).mp owners
  refine ⟨m,n,Subtype.ext ?_⟩
  have hi : incomingOld T F h (companionVisitPower T F h γ K m v).val =
      incomingOld T F h (companionVisitPower T F h γ K n w).val :=
    (companion_visit_power_incoming T F h γ K m v).trans
      (he.trans (companion_visit_power_incoming T F h γ K n w).symm)
  have hv := congrArg (intervalEnd T F h) hi
  rw [incoming_old_end, incoming_old_end] at hv
  exact hv

/-- Transport to physical sites; this is a site bijection, not a permutation of pieces. -/
noncomputable def companionSiteRotation (star : Star T F h γ) (K : Companion T F h γ) :
    Bijection (CompanionSite T F h γ K) (CompanionSite T F h γ K) :=
  (companionVisitSiteBijection T F h γ star K).symm.trans
    ((companionVisitRotation T F h γ K).trans (companionVisitSiteBijection T F h γ star K))

theorem companion_site_rotation_visit (star : Star T F h γ) (K : Companion T F h γ) (x : CompanionSite T F h γ K) :
    companionVisit T F h γ ((companionSiteRotation T F h γ star K).toFun x).val =
      oldEndVisit T F h (outgoingOld T F h (companionVisit T F h γ x.val)) := by
  change (visitFromCompanionSite T F h γ K
    ((companionVisitSiteBijection T F h γ star K).toFun
      (companionVisitNext T F h γ K (visitFromCompanionSite T F h γ K x)))).val = _
  exact congrArg Subtype.val ((companionVisitSiteBijection T F h γ star K).left_inv
    (companionVisitNext T F h γ K (visitFromCompanionSite T F h γ K x)))

theorem companion_attachment_routing (star : Star T F h γ) (K : Companion T F h γ) (x : CompanionSite T F h γ K) :
    currentSuccessor T F h (F.switchConfiguration T) (gammaIncoming T F h γ x.val).val =
        outgoingOld T F h (companionVisit T F h γ x.val) ∧
    currentSuccessor T F h (F.switchConfiguration T) (outgoingOld T F h (companionVisit T F h γ x.val)) =
      (gammaOutgoing T F h γ ((companionSiteRotation T F h γ star K).toFun x).val).val := by
  constructor
  · exact final_visit_routing T F h (gammaVisit T F h γ x.val)
  · rw [final_flanking_successor]
    change outgoingOld T F h (oppositeEntry F (oldEndVisit T F h (outgoingOld T F h (companionVisit T F h γ x.val)))) = _
    rw [← companion_site_rotation_visit T F h γ star K x, companion_visit_opposite]
    rfl

/-- Minimal local hypotheses: old ownership of the opposite visit at each endpoint. -/
theorem non_gamma_flanks_gamma (J : Interval T F h)
    (left : ownerOldVisit T F h (oppositeEntry F (oldStartVisit T F h J)) = γ)
    (right : ownerOldVisit T F h (oppositeEntry F (oldEndVisit T F h J)) = γ) :
    ownerOld T F h (leftOldFlank T F h J) = γ ∧ ownerOld T F h (rightOldFlank T F h J) = γ :=
  ⟨left,(owner_old_outgoing T F h _).trans right⟩

theorem star_non_gamma_flanks (star : Star T F h γ) (J : Interval T F h) (nonGamma : ownerOld T F h J ≠ γ) :
    ownerOld T F h (leftOldFlank T F h J) = γ ∧ ownerOld T F h (rightOldFlank T F h J) = γ := by
  apply non_gamma_flanks_gamma T F h γ J
  · apply star_other_visit_gamma T F h γ star
    rw [owner_old_start_visit]
    exact nonGamma
  · apply star_other_visit_gamma T F h γ star
    rw [owner_old_end_visit]
    exact nonGamma

end TurmiteLean.Phase3
