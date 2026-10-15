import TurmiteLean.Phase3.GammaReturnOrbits
import TurmiteLean.Phase3.GammaReturnFactorisationExamples

namespace TurmiteLean.Phase3.GammaReturnOrbitExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing GeometricExamples SwitchExamples
open LocalIncidenceExamples InteractionBlocksExamples GammaStarExamples GammaPhysicalExamples
open GammaReturnExamples GammaReturnFactorisationExamples

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (γ : MarkedOldOrbit T F h) (star : Star T F h γ)

theorem native_control_power (n : Nat) (I : GammaInterval T F h γ) :
    gammaReturnPower T F h γ star n I = controlPower (gammaReturnPermutation T F h γ star).toFun n I := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (gammaReturnPermutation T F h γ star).toFun ih

theorem native_control_iff (I J : GammaInterval T F h γ) :
    GammaReturnOrbit T F h γ star I J ↔ ControlOrbit (gammaReturnPermutation T F h γ star).toFun I J := by
  unfold GammaReturnOrbit ControlOrbit
  simp only [native_control_power]

noncomputable def nativeControlBijection :
    Bijection (GammaReturnOrbitClass T F h γ star) (Quotient (controlSetoid (gammaReturnPermutation T F h γ star).toFun)) where
  toFun := Quotient.lift (Quotient.mk _) (fun I J he => Quotient.sound ((native_control_iff T F h γ star I J).mp he))
  invFun := Quotient.lift (Quotient.mk _) (fun I J he => Quotient.sound ((native_control_iff T F h γ star I J).mpr he))
  left_inv O := by induction O using Quotient.inductionOn with | h I => rfl
  right_inv O := by induction O using Quotient.inductionOn with | h I => rfl

theorem count_from_control {n : Nat}
    (count : HasCardinality (Quotient (controlSetoid (gammaReturnPermutation T F h γ star).toFun)) n) :
    HasCardinality (GammaReturnOrbitClass T F h γ star) n := by
  obtain ⟨e⟩ := count
  exact ⟨(nativeControlBijection T F h γ star).trans e⟩

theorem blank_gamma_unique (I : GammaInterval blank single (blank_terminates single) (singleBlankGamma 0)) : I = blankGammaInterval := by
  obtain ⟨i,he⟩ := single_interval_cover blank (blank_terminates single) I.val
  have owns := (single_blank_owners i).mp ((congrArg (ownerOld _ _ _) he.symm).trans I.property)
  have hi : i = 0 := (by decide : ∀ i : Fin 2, singleGammaFlag i = true → i = 0) i owns
  exact Subtype.ext (he.trans (congrArg (singleInterval blank (blank_terminates single)) hi))

theorem blank_native_count : HasCardinality
    (GammaReturnOrbitClass blank single (blank_terminates single) (singleBlankGamma 0) (single_blank_star 0)) 1 := by
  apply count_from_control
  apply control_one_count _ blankGammaInterval
  intro I J
  exact ⟨0,0,(blank_gamma_unique I).trans (blank_gamma_unique J).symm⟩

theorem shared_physical_fixed (I : GammaInterval sharedOld single shared_terminates singleSharedGamma) :
    (gammaReturnPermutation _ _ _ _ single_shared_star).toFun I = I := by
  obtain ⟨i,he⟩ := single_interval_cover sharedOld shared_terminates I.val
  have equal : I = singleSharedInterval i := Subtype.ext he
  rw [equal]
  exact (shared_return_one_step i).1

theorem shared_native_count : HasCardinality
    (GammaReturnOrbitClass sharedOld single shared_terminates singleSharedGamma single_shared_star) 2 := by
  apply count_from_control
  refine ⟨Examples.quotientClassification _ (fun I => singleSharedLabel I.val) singleSharedInterval ?_ single_shared_label_at⟩
  intro I J
  change ControlOrbit (gammaReturnPermutation _ _ _ _ single_shared_star).toFun I J ↔ _
  rw [control_fixed _ shared_physical_fixed]
  constructor
  · exact congrArg (fun L : GammaInterval sharedOld single shared_terminates singleSharedGamma => singleSharedLabel L.val)
  · intro he
    obtain ⟨i,hi⟩ := single_interval_cover sharedOld shared_terminates I.val
    obtain ⟨j,hj⟩ := single_interval_cover sharedOld shared_terminates J.val
    rw [hi,hj,single_shared_label_at,single_shared_label_at] at he
    exact Subtype.ext (hi.trans ((congrArg (singleInterval sharedOld shared_terminates) he).trans hj.symm))

theorem adjacent_gamma_cover (I : GammaInterval blank adjacent (blank_terminates adjacent) (adjacentGamma 0)) :
    ∃ i, ∃ hi : adjacentGammaFlag i = true, adjacentGammaInterval i hi = I := by
  obtain ⟨i,he⟩ := adj_interval_cover I.val
  have hi := (adjacent_owners i).mp ((congrArg (ownerOld _ _ _) he.symm).trans I.property)
  exact ⟨i,hi,Subtype.ext he.symm⟩

theorem adjacent_native_count : HasCardinality
    (GammaReturnOrbitClass blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacent_star_positive) 1 := by
  apply count_from_control
  apply control_one_count _ (adjacentGammaInterval 0 rfl)
  intro I J
  obtain ⟨i,hi,rfl⟩ := adjacent_gamma_cover I
  obtain ⟨j,hj,rfl⟩ := adjacent_gamma_cover J
  have reach : ∀ i j : Fin 4, adjacentGammaFlag i = true → adjacentGammaFlag j = true → i = j ∨ piNone i = j := by decide
  rcases reach i j hi hj with he | he
  · exact ⟨0,0,Subtype.ext (congrArg adjInterval he)⟩
  · exact ⟨1,0,Subtype.ext ((adjacent_return_table i hi).trans (congrArg adjInterval he))⟩

/-- The count is transferred through the proved native/physical equivalence,
    using the accepted physical C1 certificate rather than an assumed classifier. -/
theorem c1_native_count : HasCardinality (GammaReturnOrbitClass c1Old c1F c1_terminates c1Gamma c1_star) 2 := by
  obtain ⟨e⟩ := c1_one_component_two_final_curves.2.2
  exact ⟨(gammaReturnAffectedBijection _ _ _ _ c1_star).trans e⟩

theorem triple_native_count : HasCardinality (GammaReturnOrbitClass tripleOld tripleF triple_terminates tripleGamma triple_star) 3 :=
  count_from_control _ _ _ _ triple_star triple_correct_control_count

theorem two_piece_native_count : HasCardinality
    (GammaReturnOrbitClass twoPieceOld tripleF two_piece_terminates twoPieceGamma two_piece_star) 1 :=
  count_from_control _ _ _ _ two_piece_star two_piece_correct_and_wrong_counts.1

/-- Depends on the newly derived physical final table through R2 and the
    actual four-cycle Γ table; no expected full final table is postulated. -/
theorem two_piece_full_final_count : HasCardinality
    (CurrentIntervalOrbitClass twoPieceOld tripleF two_piece_terminates (tripleF.switchConfiguration twoPieceOld)) 1 := by
  obtain ⟨e⟩ := two_piece_native_count
  exact ⟨(gammaReturnOrbitBijection _ _ _ _ two_piece_star).symm.trans e⟩

theorem two_piece_actual_curve_count : HasCardinality (tripleF.AffectedComponents (tripleF.switchConfiguration twoPieceOld)) 1 := by
  obtain ⟨e⟩ := two_piece_native_count
  exact ⟨(gammaReturnAffectedBijection _ _ _ _ two_piece_star).symm.trans e⟩

theorem c1_compressed_to_piece_not_injective :
    ∃ O P : GammaReturnOrbitClass c1Old c1F c1_terminates c1Gamma c1_star,
      O ≠ P ∧ gammaReturnToPieceComponent _ _ _ _ c1_star O = gammaReturnToPieceComponent _ _ _ _ c1_star P := by
  obtain ⟨O,P,ne,he⟩ := c1_final_to_piece_not_injective
  let e := gammaReturnOrbitBijection c1Old c1F c1_terminates c1Gamma c1_star
  refine ⟨e.invFun O,e.invFun P,?_,?_⟩
  · intro equal
    exact ne ((e.right_inv O).symm.trans ((congrArg e.toFun equal).trans (e.right_inv P)))
  · rw [gamma_return_piece_commutes,gamma_return_piece_commutes,e.right_inv,e.right_inv]
    exact he

theorem c1_two_compressed_orbits_one_component :
    HasCardinality (GammaReturnOrbitClass c1Old c1F c1_terminates c1Gamma c1_star) 2 ∧
      HasCardinality (PieceComponent c1Old c1F c1_terminates c1Gamma) 1 := ⟨c1_native_count,c1_one_piece_component⟩

/-- Reconfirm positive permutation time for an actual empty extracted interval. -/
theorem adjacent_empty_interval_retained :
    FirstReturn blank adjacent (adjEntry 3).val adjacentEast 0 ∧
      gammaReturnTime blank adjacent (blank_terminates adjacent) (adjacentGamma 0) (adjacentGammaInterval 3 rfl) = 2 :=
  ⟨GammaSlotExamples.adjacent_empty_slot.2,adjacent_return_times 3 rfl⟩

end TurmiteLean.Phase3.GammaReturnOrbitExamples
