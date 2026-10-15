import TurmiteLean.Phase3.GammaReturnSupport
import TurmiteLean.Phase3.GammaReturnOrbitExamples

namespace TurmiteLean.Phase3.GammaReturnSupportExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing BoundingBox GeometricExamples SwitchExamples
open LocalIncidenceExamples InteractionBlocksExamples GammaStarExamples GammaPhysicalExamples
open GammaReturnExamples GammaReturnOrbitExamples

theorem blank_departures :
    returnLabels blank single (blank_terminates single) (singleBlankGamma 0) blankGammaInterval =
      [singleInterval blank (blank_terminates single) 0,singleInterval blank (blank_terminates single) 1] ∧
    (gammaReturnPermutation _ _ _ _ (single_blank_star 0)).toFun blankGammaInterval = blankGammaInterval := by
  refine ⟨?_,blank_return_two_steps.1⟩
  rw [return_labels_two _ _ _ _ _ blank_return_two_steps.2]
  exact congrArg (fun J => [singleInterval blank (blank_terminates single) 0,J]) (singleton_blank_after 0)

theorem shared_departures (i : Fin 2) : returnLabels sharedOld single shared_terminates singleSharedGamma (singleSharedInterval i) =
    [(singleSharedInterval i).val] := return_labels_one _ _ _ _ _ (shared_return_one_step i).2

theorem adjacent_departures (i : Fin 4) (hi : adjacentGammaFlag i = true) :
    returnLabels blank adjacent (blank_terminates adjacent) (adjacentGamma 0) (adjacentGammaInterval i hi) =
      [adjInterval i,adjInterval (piXY i)] := by
  rw [return_labels_two _ _ _ _ _ (adjacent_return_times i hi)]
  exact congrArg (fun J => [adjInterval i,J]) (adjacent_both_table i)

theorem c1_departures (i : Fin 4) (hi : c1GammaFlag i = true) :
    returnLabels c1Old c1F c1_terminates c1Gamma (c1GammaInterval i hi) = [c1Interval i,c1Interval (c1FinalNext i)] := by
  rw [return_labels_two _ _ _ _ _ (c1_return_times i hi)]
  exact congrArg (fun J => [c1Interval i,J]) (c1_full_successor i)

theorem triple_departures (i : Fin 6) (hi : tripleGammaFlag i = true) :
    returnLabels tripleOld tripleF triple_terminates tripleGamma (tripleGammaInterval i hi) =
      [tripleInterval tripleOld triple_terminates i,tripleInterval tripleOld triple_terminates (tripleFinalNext i)] := by
  rw [return_labels_two _ _ _ _ _ (triple_return_times i hi)]
  exact congrArg (fun J => [tripleInterval tripleOld triple_terminates i,J]) (triple_final_successor i)

theorem two_piece_departures (i : Fin 6) (hi : twoPieceGammaFlag i = true) :
    returnLabels twoPieceOld tripleF two_piece_terminates twoPieceGamma (twoPieceInterval i hi) =
      if i = 0 ∨ i = 1 then [tripleInterval twoPieceOld two_piece_terminates i]
      else [tripleInterval twoPieceOld two_piece_terminates i,tripleInterval twoPieceOld two_piece_terminates (twoPieceFinalNext i)] := by
  classical
  by_cases one : i = 0 ∨ i = 1
  · rw [if_pos one]
    exact return_labels_one _ _ _ _ _ (by rw [two_piece_return_times,if_pos one])
  · rw [if_neg one,return_labels_two _ _ _ _ _ (by rw [two_piece_return_times,if_neg one])]
    exact congrArg (fun J => [tripleInterval twoPieceOld two_piece_terminates i,J]) (two_piece_full_final_table i)

theorem adjacent_empty_still_contributes :
    (∀ c, ¬ IntervalSupport blank adjacent (blank_terminates adjacent) (adjInterval 3) c) ∧
      ReturnExchangedSupport blank adjacent (blank_terminates adjacent) (adjacentGamma 0) (adjacentGammaInterval 3 rfl) (1,0) := by
  refine ⟨?_,return_step_end_support _ _ _ _ _⟩
  intro c
  exact interval_empty_support _ _ _ adjacent_empty_D.1 rfl c

theorem blank_north_missing_negative : ¬ IntervalSupport blank single (blank_terminates single)
    (singleInterval blank (blank_terminates single) 0) (-1,0) := by
  change ¬ SegmentGeometry.Support blank single (geometricSegment blank single (origin .north)) (-1,0)
  rw [SegmentGeometry.support_trace blank single (single_blank_return .north)]
  rintro ⟨j,hj,he⟩
  have none : ∀ j : Fin 3, (trajectory blank (single.global (origin .north)) j.val).cell ≠ (-1,0) := by decide
  exact none ⟨j,hj⟩ he

theorem blank_south_has_negative : IntervalSupport blank single (blank_terminates single)
    (singleInterval blank (blank_terminates single) 1) (-1,0) := by
  change SegmentGeometry.Support blank single (geometricSegment blank single (origin .south)) (-1,0)
  exact (SegmentGeometry.support_trace blank single (single_blank_return .south) (-1,0)).mpr ⟨2,by decide,by decide⟩

theorem gamma_only_raw_insufficient :
    GammaReturnSupport blank single (blank_terminates single) (singleBlankGamma 0) (single_blank_star 0)
      (gammaReturnClass _ _ _ _ _ blankGammaInterval) (-1,0) ∧
    ¬ ∃ I : GammaInterval blank single (blank_terminates single) (singleBlankGamma 0), IntervalSupport blank single (blank_terminates single) I.val (-1,0) := by
  constructor
  · refine ⟨blankGammaInterval,rfl,(return_step_support_labels _ _ _ _ _ _).mpr ?_⟩
    rw [blank_departures.1]
    exact ⟨singleInterval blank (blank_terminates single) 1,by simp,Or.inl blank_south_has_negative⟩
  · rintro ⟨I,hi⟩
    rw [blank_gamma_unique I] at hi
    exact blank_north_missing_negative hi

theorem shared_distinct_arcs_same_coordinate :
    returnStepArc sharedOld single shared_terminates singleSharedGamma (singleSharedInterval 0) ⟨0,by rw [(shared_return_one_step 0).2]; decide⟩ ≠
      returnStepArc sharedOld single shared_terminates singleSharedGamma (singleSharedInterval 1) ⟨0,by rw [(shared_return_one_step 1).2]; decide⟩ ∧
    returnStepSite sharedOld single shared_terminates singleSharedGamma (singleSharedInterval 0) ⟨0,by rw [(shared_return_one_step 0).2]; decide⟩ =
      returnStepSite sharedOld single shared_terminates singleSharedGamma (singleSharedInterval 1) ⟨0,by rw [(shared_return_one_step 1).2]; decide⟩ := by
  constructor
  · intro he
    have pairs := (Configuration.arc_eq_iff _ _ _).mp he
    have impossible : ¬ ((single.global (singleEntry 0).val = single.global (singleEntry 1).val) ∨
      (single.switchConfiguration sharedOld).internal (single.global (singleEntry 0).val) = single.global (singleEntry 1).val) := by decide
    exact impossible pairs
  · rfl

theorem c1_separate_support_classes :
    ∃ O P : GammaReturnOrbitClass c1Old c1F c1_terminates c1Gamma c1_star,
      O ≠ P ∧ gammaReturnToPieceComponent _ _ _ _ c1_star O = gammaReturnToPieceComponent _ _ _ _ c1_star P ∧
      ∀ c, GammaReturnSupport _ _ _ _ c1_star O c ↔
        (c1F.switchConfiguration c1Old).CurveSupport ((gammaReturnAffectedBijection _ _ _ _ c1_star).toFun O).val c := by
  obtain ⟨O,P,ne,he⟩ := c1_compressed_to_piece_not_injective
  exact ⟨O,P,ne,he,gamma_return_support_reconstruction _ _ _ _ _ O⟩

end TurmiteLean.Phase3.GammaReturnSupportExamples
