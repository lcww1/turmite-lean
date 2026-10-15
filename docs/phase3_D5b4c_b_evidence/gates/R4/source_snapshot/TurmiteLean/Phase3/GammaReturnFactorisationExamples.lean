import TurmiteLean.Phase3.GammaReturnFactorisation
import TurmiteLean.Phase3.GammaReturnExamples
import TurmiteLean.Phase3.GammaSlotExamples

namespace TurmiteLean.Phase3.GammaReturnFactorisationExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing GeometricExamples SwitchExamples
open LocalIncidenceExamples InteractionBlocksExamples GammaStarExamples GammaPhysicalExamples
open GammaReturnExamples GammaSlotExamples

/-- Example-only common-iterate controls, needed to count mutations before the R4 API. -/
def controlPower {A : Type} (f : A → A) : Nat → A → A
  | 0,x => x
  | n+1,x => f (controlPower f n x)

theorem control_add {A : Type} (f : A → A) (m n : Nat) (x : A) :
    controlPower f (m+n) x = controlPower f m (controlPower f n x) := by
  induction m with
  | zero => simp only [Nat.zero_add,controlPower]
  | succ m ih => simpa only [Nat.succ_add,controlPower] using congrArg f ih

def ControlOrbit {A : Type} (f : A → A) (x y : A) : Prop := ∃ m n, controlPower f m x = controlPower f n y

def controlSetoid {A : Type} (f : A → A) : Setoid A where
  r := ControlOrbit f
  iseqv := ⟨fun _ => ⟨0,0,rfl⟩,fun ⟨m,n,he⟩ => ⟨n,m,he.symm⟩,by
    rintro x y z ⟨m,n,hx⟩ ⟨k,l,hy⟩
    refine ⟨k+m,n+l,?_⟩
    rw [control_add,control_add,← hy,hx,← control_add,← control_add,Nat.add_comm k n]⟩

theorem control_fixed {A : Type} (f : A → A) (fixed : ∀ x, f x = x) (x y : A) : ControlOrbit f x y ↔ x = y := by
  have power (n : Nat) (z : A) : controlPower f n z = z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [controlPower,ih,fixed]
  exact ⟨fun ⟨m,n,he⟩ => (power m x).symm.trans (he.trans (power n y)),fun he => ⟨0,0,he⟩⟩

noncomputable def tripleSlot (i : Fin 3) : GammaInterval tripleOld tripleF triple_terminates tripleGamma :=
  gammaIncoming _ _ _ _ (tripleSingle i)

theorem triple_slot_value (i : Fin 3) : (tripleSlot i).val = tripleInterval tripleOld triple_terminates (tripleGammaLabel i) := by
  change incomingOld _ _ _ (gammaVisit _ _ _ _ (tripleSingle i)) = _
  rw [(triple_single_roles i).1]
  rfl

theorem triple_slot_cover (I : GammaInterval tripleOld tripleF triple_terminates tripleGamma) : ∃ i, tripleSlot i = I := by
  let j := tripleIndex tripleOld triple_terminates I.val
  have cover := triple_interval_cover tripleOld triple_terminates I.val
  have owns : tripleParity j = 0 := (triple_owner_iff j).mp ((congrArg (ownerOld _ _ _) cover).trans I.property)
  have indices : ∀ j : Fin 6, tripleParity j = 0 → ∃ i : Fin 3, tripleGammaLabel i = j := by decide
  obtain ⟨i,hi⟩ := indices j owns
  exact ⟨i,Subtype.ext ((triple_slot_value i).trans ((congrArg (tripleInterval tripleOld triple_terminates) hi).trans cover))⟩

theorem triple_slot_injective {i j : Fin 3} (he : tripleSlot i = tripleSlot j) : i = j := by
  have idx := congrArg (fun I : GammaInterval tripleOld tripleF triple_terminates tripleGamma => tripleIndex tripleOld triple_terminates I.val) he
  simp only [triple_slot_value,triple_index_at] at idx
  exact (by decide : ∀ i j : Fin 3, tripleGammaLabel i = tripleGammaLabel j → i = j) i j idx

noncomputable def tripleSlotBijection : Bijection (Fin 3) (GammaInterval tripleOld tripleF triple_terminates tripleGamma) :=
  canonicalBijection tripleSlot triple_slot_injective triple_slot_cover

theorem triple_physical_fixed (I : GammaInterval tripleOld tripleF triple_terminates tripleGamma) :
    (gammaReturnPermutation _ _ _ _ triple_star).toFun I = I := by
  obtain ⟨i,rfl⟩ := triple_slot_cover I
  exact (congrArg (gammaReturnPermutation _ _ _ _ triple_star).toFun
    (Subtype.ext (triple_slot_value i))).trans
      ((triple_return_fixed (tripleGammaLabel i) (by
        exact (by decide : ∀ i : Fin 3, tripleGammaFlag (tripleGammaLabel i) = true) i)).trans
        (Subtype.ext (triple_slot_value i)).symm)

noncomputable def tripleWrongDirection :=
  (companionSlotRotation tripleOld tripleF triple_terminates tripleGamma triple_star tripleCompanion).symm.trans
    (gammaRestriction tripleOld tripleF triple_terminates tripleGamma)

def triplePrevSite (i : Fin 3) : Fin 3 := if i = 0 then 2 else if i = 1 then 0 else 1

theorem triple_delta_slot (i : Fin 3) :
    (gammaRestriction tripleOld tripleF triple_terminates tripleGamma).toFun (tripleSlot i) = tripleSlot (triplePrevSite i) := by
  have factor := gamma_return_at_slot tripleOld tripleF triple_terminates tripleGamma triple_star tripleCompanion
    (tripleCompanionSite (triplePrevSite i))
  rw [triple_site_rotation] at factor
  have cancel : ∀ i : Fin 3, tripleNextSite (triplePrevSite i) = i := by decide
  rw [cancel] at factor
  exact factor.symm.trans (triple_physical_fixed _)

theorem triple_wrong_direction_table (i : Fin 3) : tripleWrongDirection.toFun (tripleSlot i) = tripleSlot (tripleNextSite i) := by
  have cancel : ∀ i : Fin 3, tripleNextSite (triplePrevSite i) = i := by decide
  have inv : (companionSlotRotation _ _ _ _ triple_star tripleCompanion).invFun (tripleSlot i) = tripleSlot (triplePrevSite i) := by
    apply bijection_injective (companionSlotRotation _ _ _ _ triple_star tripleCompanion)
    rw [(companionSlotRotation _ _ _ _ triple_star tripleCompanion).right_inv]
    exact ((triple_slot_rotation (triplePrevSite i)).trans (congrArg tripleSlot (cancel i))).symm
  change (gammaRestriction _ _ _ _).toFun ((companionSlotRotation _ _ _ _ triple_star tripleCompanion).invFun (tripleSlot i)) = _
  rw [inv,triple_delta_slot]
  exact congrArg tripleSlot ((by decide : ∀ i : Fin 3, triplePrevSite (triplePrevSite i) = tripleNextSite i) i)

theorem triple_correct_control_count : HasCardinality
    (Quotient (controlSetoid (gammaReturnPermutation tripleOld tripleF triple_terminates tripleGamma triple_star).toFun)) 3 := by
  refine ⟨Examples.quotientClassification _ tripleSlotBijection.invFun tripleSlot ?_ ?_⟩
  · intro I J
    exact (control_fixed _ triple_physical_fixed I J).trans
      ⟨congrArg tripleSlotBijection.invFun,fun he =>
        (tripleSlotBijection.right_inv I).symm.trans ((congrArg tripleSlot he).trans (tripleSlotBijection.right_inv J))⟩
  · exact tripleSlotBijection.left_inv

theorem triple_wrong_control_count : HasCardinality (Quotient (controlSetoid tripleWrongDirection.toFun)) 1 := by
  have related (I J : GammaInterval tripleOld tripleF triple_terminates tripleGamma) : ControlOrbit tripleWrongDirection.toFun I J := by
    obtain ⟨i,rfl⟩ := triple_slot_cover I
    obtain ⟨j,rfl⟩ := triple_slot_cover J
    have reach : ∀ i j : Fin 3, i = j ∨ tripleNextSite i = j ∨ tripleNextSite (tripleNextSite i) = j := by decide
    rcases reach i j with he | he | he
    · exact ⟨0,0,congrArg tripleSlot he⟩
    · exact ⟨1,0,(triple_wrong_direction_table i).trans (congrArg tripleSlot he)⟩
    · exact ⟨2,0,(congrArg tripleWrongDirection.toFun (triple_wrong_direction_table i)).trans
        ((triple_wrong_direction_table _).trans (congrArg tripleSlot he))⟩
  exact ⟨Examples.quotientClassification _ (fun _ => (0 : Fin 1)) (fun _ => tripleSlot 0)
    (fun I J => ⟨fun _ => rfl,fun _ => related I J⟩) (fun i => Fin.ext (by omega))⟩

noncomputable def twoPieceTheta := companionSlotProduct twoPieceOld tripleF two_piece_terminates twoPieceGamma two_piece_star
noncomputable def twoPieceDelta := gammaRestriction twoPieceOld tripleF two_piece_terminates twoPieceGamma
noncomputable def twoPiecePsi := gammaReturnPermutation twoPieceOld tripleF two_piece_terminates twoPieceGamma two_piece_star

/-- Only the two physical Single cells can supply slots. -/
theorem two_piece_off_zero : ¬ ∃ x : SingleSite twoPieceOld tripleF two_piece_terminates twoPieceGamma,
    gammaIncoming _ _ _ _ x = twoPieceInterval 0 rfl := by
  rintro ⟨x,he⟩
  have cell := (gamma_slot_cell _ _ _ _ x).symm.trans
    (congrArg (fun I : GammaInterval twoPieceOld tripleF two_piece_terminates twoPieceGamma => (intervalEnd _ _ _ I.val).val.cell) he)
  have entry : (intervalEnd twoPieceOld tripleF two_piece_terminates (twoPieceInterval 0 rfl).val).val.cell = tripleCell 0 := rfl
  rw [entry] at cell
  exact self_not_single _ _ _ _ _ ((cell ▸ (two_piece_self_cell_iff 0).mpr rfl)) x.property

theorem two_piece_theta_zero : twoPieceTheta.toFun (twoPieceInterval 0 rfl) = twoPieceInterval 0 rfl :=
  companion_slot_product_off _ _ _ _ two_piece_star _ two_piece_off_zero

theorem two_piece_theta_three : twoPieceTheta.toFun (twoPieceInterval 3 rfl) = twoPieceInterval 4 rfl := by
  have he := companion_slot_product_on _ _ _ _ two_piece_star twoPieceCompanion twoPieceSiteY
  rw [two_piece_site_rotation_y] at he
  change twoPieceTheta.toFun (gammaIncoming _ _ _ _ twoPieceSingleY) = gammaIncoming _ _ _ _ twoPieceSingleZ at he
  rw [two_piece_incoming_labels.1,two_piece_incoming_labels.2.1] at he
  exact he

theorem two_piece_delta_zero : twoPieceDelta.toFun (twoPieceInterval 0 rfl) = twoPieceInterval 3 rfl := by
  apply Subtype.ext
  change currentSuccessor _ _ _ (selfConfiguration _ _ _ _) _ = _
  rw [two_piece_self_configuration]
  exact two_piece_self_successor 0

theorem two_piece_wrong_order :
    (twoPieceDelta.trans twoPieceTheta).toFun (twoPieceInterval 0 rfl) = twoPieceInterval 4 rfl ∧
    twoPiecePsi.toFun (twoPieceInterval 0 rfl) = twoPieceInterval 3 rfl ∧
    twoPieceInterval 4 rfl ≠ twoPieceInterval 3 rfl := by
  refine ⟨?_,Subtype.ext (two_piece_return_table 0 rfl),?_⟩
  · change twoPieceTheta.toFun (twoPieceDelta.toFun _) = _
    rw [two_piece_delta_zero,two_piece_theta_three]
  · intro he
    have hi := congrArg (fun I : GammaInterval twoPieceOld tripleF two_piece_terminates twoPieceGamma => tripleIndex _ _ I.val) he
    simp only [twoPieceInterval,triple_index_at] at hi
    exact (by decide : (4 : Fin 6) ≠ 3) hi

theorem two_piece_same_piece : pieceOf _ _ _ _ (twoPieceInterval 0 rfl) = pieceOf _ _ _ _ (twoPieceInterval 3 rfl) := by
  apply (gamma_piece_class_eq_iff _ _ _ _ _ _).mpr
  apply (gamma_piece_native_iff _ _ _ _ _ _).mpr
  rw [two_piece_self_configuration]
  exact (two_piece_self_orbits 0 3).mpr rfl

theorem two_piece_not_descending :
    pieceOf _ _ _ _ (twoPieceInterval 0 rfl) = pieceOf _ _ _ _ (twoPieceInterval 3 rfl) ∧
    pieceOf _ _ _ _ (twoPieceTheta.toFun (twoPieceInterval 0 rfl)) ≠ pieceOf _ _ _ _ (twoPieceTheta.toFun (twoPieceInterval 3 rfl)) ∧
    pieceOf _ _ _ _ (twoPiecePsi.toFun (twoPieceInterval 0 rfl)) ≠ pieceOf _ _ _ _ (twoPiecePsi.toFun (twoPieceInterval 3 rfl)) := by
  refine ⟨two_piece_same_piece,?_,?_⟩
  · rw [two_piece_theta_zero,two_piece_theta_three]
    intro he
    have hn := (gamma_piece_native_iff _ _ _ _ _ _).mp ((gamma_piece_class_eq_iff _ _ _ _ _ _).mp he)
    rw [two_piece_self_configuration] at hn
    exact (by decide : twoPieceSelfColour 0 ≠ twoPieceSelfColour 4) ((two_piece_self_orbits 0 4).mp hn)
  · have first : twoPiecePsi.toFun (twoPieceInterval 0 rfl) = twoPieceInterval 3 rfl := Subtype.ext (two_piece_return_table 0 rfl)
    have second : twoPiecePsi.toFun (twoPieceInterval 3 rfl) = twoPieceInterval 1 rfl := Subtype.ext (two_piece_return_table 3 rfl)
    rw [first,second]
    exact two_piece_flank_pieces_distinct

theorem control_conjugacy {A B : Type} (f : A → A) (g : B → B) (e : Bijection A B)
    (commutes : ∀ x, e.toFun (f x) = g (e.toFun x)) (x y : A) :
    ControlOrbit f x y ↔ ControlOrbit g (e.toFun x) (e.toFun y) := by
  have powers (n : Nat) (z : A) : e.toFun (controlPower f n z) = controlPower g n (e.toFun z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [controlPower,commutes,ih]; rfl
  constructor
  · rintro ⟨m,n,he⟩
    exact ⟨m,n,(powers m x).symm.trans ((congrArg e.toFun he).trans (powers n y))⟩
  · rintro ⟨m,n,he⟩
    exact ⟨m,n,bijection_injective e ((powers m x).trans (he.trans (powers n y).symm))⟩

theorem two_piece_gamma_cover (I : GammaInterval twoPieceOld tripleF two_piece_terminates twoPieceGamma) :
    ∃ i, ∃ hi : twoPieceGammaFlag i = true, twoPieceInterval i hi = I := by
  let i := tripleIndex twoPieceOld two_piece_terminates I.val
  have cover := triple_interval_cover twoPieceOld two_piece_terminates I.val
  have hi := (two_piece_owners i).mp ((congrArg (ownerOld _ _ _) cover).trans I.property)
  exact ⟨i,hi,Subtype.ext cover⟩

theorem two_piece_control_related (I J : GammaInterval twoPieceOld tripleF two_piece_terminates twoPieceGamma) :
    ControlOrbit twoPiecePsi.toFun I J := by
  obtain ⟨i,hi,rfl⟩ := two_piece_gamma_cover I
  obtain ⟨j,hj,rfl⟩ := two_piece_gamma_cover J
  have stay : ∀ i : Fin 6, twoPieceGammaFlag i = true → twoPieceGammaFlag (twoPieceReturnNext i) = true := by decide
  have route (i : Fin 6) (hi : twoPieceGammaFlag i = true) :
      twoPiecePsi.toFun (twoPieceInterval i hi) = twoPieceInterval (twoPieceReturnNext i) (stay i hi) :=
    Subtype.ext (two_piece_return_table i hi)
  have reach : ∀ i j : Fin 6, twoPieceGammaFlag i = true → twoPieceGammaFlag j = true →
      i = j ∨ twoPieceReturnNext i = j ∨ twoPieceReturnNext (twoPieceReturnNext i) = j ∨
        twoPieceReturnNext (twoPieceReturnNext (twoPieceReturnNext i)) = j := by decide
  rcases reach i j hi hj with he | he | he | he
  · exact ⟨0,0,Subtype.ext (congrArg (tripleInterval twoPieceOld two_piece_terminates) he)⟩
  · exact ⟨1,0,(route i hi).trans (Subtype.ext (congrArg (tripleInterval twoPieceOld two_piece_terminates) he))⟩
  · refine ⟨2,0,?_⟩
    change twoPiecePsi.toFun (twoPiecePsi.toFun (twoPieceInterval i hi)) = twoPieceInterval j hj
    rw [route,route]
    exact Subtype.ext (congrArg (tripleInterval twoPieceOld two_piece_terminates) he)
  · refine ⟨3,0,?_⟩
    change twoPiecePsi.toFun (twoPiecePsi.toFun (twoPiecePsi.toFun (twoPieceInterval i hi))) = twoPieceInterval j hj
    rw [route,route,route]
    exact Subtype.ext (congrArg (tripleInterval twoPieceOld two_piece_terminates) he)

theorem control_one_count {A : Type} (f : A → A) (base : A) (all : ∀ x y, ControlOrbit f x y) :
    HasCardinality (Quotient (controlSetoid f)) 1 :=
  ⟨Examples.quotientClassification _ (fun _ => (0 : Fin 1)) (fun _ => base)
    (fun x y => ⟨fun _ => rfl,fun _ => all x y⟩) (fun i => Fin.ext (by omega))⟩

theorem two_piece_correct_and_wrong_counts :
    HasCardinality (Quotient (controlSetoid twoPiecePsi.toFun)) 1 ∧
    HasCardinality (Quotient (controlSetoid (twoPieceDelta.trans twoPieceTheta).toFun)) 1 := by
  refine ⟨control_one_count _ (twoPieceInterval 0 rfl) two_piece_control_related,
    control_one_count _ (twoPieceInterval 0 rfl) ?_⟩
  intro I J
  apply (control_conjugacy _ twoPiecePsi.toFun twoPieceDelta (fun L => ?_) I J).mpr
  · exact two_piece_control_related _ _
  · exact (gamma_return_factorisation_pointwise twoPieceOld tripleF two_piece_terminates twoPieceGamma two_piece_star (twoPieceDelta.toFun L)).symm

theorem adjacent_ids_retained : adjacentCompanionX ≠ adjacentCompanionY ∧
    ∀ I : GammaInterval blank adjacent (blank_terminates adjacent) (adjacentGamma 0),
      CompanionSlotPredicate _ _ _ _ adjacentCompanionX I → ¬ CompanionSlotPredicate _ _ _ _ adjacentCompanionY I :=
  adjacent_identical_support_disjoint_slots

end TurmiteLean.Phase3.GammaReturnFactorisationExamples
