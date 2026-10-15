import TurmiteLean.Phase3.CompanionIncidence

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (γ : MarkedOldOrbit T F h)

theorem final_non_gamma_neighbours (star : Star T F h γ) (J : Interval T F h)
    (nonGamma : ownerOld T F h J ≠ γ) :
    ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) J) = γ ∧
      ownerOld T F h (currentPredecessor T F h (F.switchConfiguration T) J) = γ := by
  have flanks := star_non_gamma_flanks T F h γ star J nonGamma
  have predecessor : currentPredecessor T F h (F.switchConfiguration T) J = leftOldFlank T F h J := by
    have he := congrArg (currentPredecessor T F h (F.switchConfiguration T)) (final_flanking_predecessor T F h J)
    rw [current_left_inv] at he
    exact he.symm
  rw [final_flanking_successor,predecessor]
  exact ⟨flanks.2,flanks.1⟩

theorem final_no_consecutive_non_gamma (star : Star T F h γ) (J : Interval T F h)
    (nonGamma : ownerOld T F h J ≠ γ) :
    ¬ ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) J) ≠ γ :=
  fun bad => bad (final_non_gamma_neighbours T F h γ star J nonGamma).1

/-- Numerical tests require no STAR; membership of the selected return does. -/
noncomputable def gammaReturnTime (I : GammaInterval T F h γ) : Nat := by
  classical
  exact if ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) I.val) = γ then 1 else 2

noncomputable def gammaReturnBackwardTime (I : GammaInterval T F h γ) : Nat := by
  classical
  exact if ownerOld T F h (currentPredecessor T F h (F.switchConfiguration T) I.val) = γ then 1 else 2

theorem gamma_return_time_bounds (I : GammaInterval T F h γ) : 1 ≤ gammaReturnTime T F h γ I ∧ gammaReturnTime T F h γ I ≤ 2 := by
  classical
  unfold gammaReturnTime
  split <;> decide

theorem gamma_return_backward_time_bounds (I : GammaInterval T F h γ) :
    1 ≤ gammaReturnBackwardTime T F h γ I ∧ gammaReturnBackwardTime T F h γ I ≤ 2 := by
  classical
  unfold gammaReturnBackwardTime
  split <;> decide

variable (star : Star T F h γ)

/-- Direct physical first positive forward return; no slot or piece data occurs. -/
noncomputable def gammaReturnForward (I : GammaInterval T F h γ) : GammaInterval T F h γ := by
  classical
  exact if hit : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) I.val) = γ
    then ⟨currentSuccessor T F h (F.switchConfiguration T) I.val,hit⟩
    else ⟨currentSuccessor T F h (F.switchConfiguration T) (currentSuccessor T F h (F.switchConfiguration T) I.val),
      (final_non_gamma_neighbours T F h γ star _ hit).1⟩

/-- Independently tested physical backward return. -/
noncomputable def gammaReturnBackward (I : GammaInterval T F h γ) : GammaInterval T F h γ := by
  classical
  exact if hit : ownerOld T F h (currentPredecessor T F h (F.switchConfiguration T) I.val) = γ
    then ⟨currentPredecessor T F h (F.switchConfiguration T) I.val,hit⟩
    else ⟨currentPredecessor T F h (F.switchConfiguration T) (currentPredecessor T F h (F.switchConfiguration T) I.val),
      (final_non_gamma_neighbours T F h γ star _ hit).2⟩

theorem gamma_return_forward_one (I : GammaInterval T F h γ)
    (hit : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) I.val) = γ) :
    gammaReturnForward T F h γ star I = ⟨currentSuccessor T F h (F.switchConfiguration T) I.val,hit⟩ := by
  classical
  simp only [gammaReturnForward,hit,↓reduceDIte]

theorem gamma_return_forward_two (I : GammaInterval T F h γ)
    (miss : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) I.val) ≠ γ) :
    (gammaReturnForward T F h γ star I).val = currentSuccessor T F h (F.switchConfiguration T)
      (currentSuccessor T F h (F.switchConfiguration T) I.val) := by
  classical
  simp only [gammaReturnForward,miss,↓reduceDIte]

theorem gamma_return_backward_one (I : GammaInterval T F h γ)
    (hit : ownerOld T F h (currentPredecessor T F h (F.switchConfiguration T) I.val) = γ) :
    gammaReturnBackward T F h γ star I = ⟨currentPredecessor T F h (F.switchConfiguration T) I.val,hit⟩ := by
  classical
  simp only [gammaReturnBackward,hit,↓reduceDIte]

theorem gamma_return_backward_two (I : GammaInterval T F h γ)
    (miss : ownerOld T F h (currentPredecessor T F h (F.switchConfiguration T) I.val) ≠ γ) :
    (gammaReturnBackward T F h γ star I).val = currentPredecessor T F h (F.switchConfiguration T)
      (currentPredecessor T F h (F.switchConfiguration T) I.val) := by
  classical
  simp only [gammaReturnBackward,miss,↓reduceDIte]

theorem gamma_return_left_inv (I : GammaInterval T F h γ) :
    gammaReturnBackward T F h γ star (gammaReturnForward T F h γ star I) = I := by
  classical
  apply Subtype.ext
  let J := gammaReturnForward T F h γ star I
  by_cases hit : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) I.val) = γ
  · have value : J.val = currentSuccessor T F h (F.switchConfiguration T) I.val :=
      congrArg Subtype.val (gamma_return_forward_one T F h γ star I hit)
    have back : ownerOld T F h (currentPredecessor T F h (F.switchConfiguration T) J.val) = γ := by
      rw [value,current_left_inv]
      exact I.property
    exact (congrArg Subtype.val (gamma_return_backward_one T F h γ star J back)).trans
      ((congrArg (currentPredecessor T F h (F.switchConfiguration T)) value).trans
        (current_left_inv T F h (F.switchConfiguration T) I.val))
  · have value : J.val = currentSuccessor T F h (F.switchConfiguration T) (currentSuccessor T F h (F.switchConfiguration T) I.val) :=
      gamma_return_forward_two T F h γ star I hit
    have back : ownerOld T F h (currentPredecessor T F h (F.switchConfiguration T) J.val) ≠ γ := by
      rw [value,current_left_inv]
      exact hit
    calc
      (gammaReturnBackward T F h γ star J).val = currentPredecessor T F h (F.switchConfiguration T)
          (currentPredecessor T F h (F.switchConfiguration T) J.val) := gamma_return_backward_two T F h γ star J back
      _ = currentPredecessor T F h (F.switchConfiguration T) (currentPredecessor T F h (F.switchConfiguration T)
          (currentSuccessor T F h (F.switchConfiguration T) (currentSuccessor T F h (F.switchConfiguration T) I.val))) :=
        congrArg (fun L => currentPredecessor T F h (F.switchConfiguration T) (currentPredecessor T F h (F.switchConfiguration T) L)) value
      _ = I.val := by rw [current_left_inv,current_left_inv]

theorem gamma_return_right_inv (I : GammaInterval T F h γ) :
    gammaReturnForward T F h γ star (gammaReturnBackward T F h γ star I) = I := by
  classical
  apply Subtype.ext
  let J := gammaReturnBackward T F h γ star I
  by_cases hit : ownerOld T F h (currentPredecessor T F h (F.switchConfiguration T) I.val) = γ
  · have value : J.val = currentPredecessor T F h (F.switchConfiguration T) I.val :=
      congrArg Subtype.val (gamma_return_backward_one T F h γ star I hit)
    have forward : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) J.val) = γ := by
      rw [value,current_right_inv]
      exact I.property
    exact (congrArg Subtype.val (gamma_return_forward_one T F h γ star J forward)).trans
      ((congrArg (currentSuccessor T F h (F.switchConfiguration T)) value).trans
        (current_right_inv T F h (F.switchConfiguration T) I.val))
  · have value : J.val = currentPredecessor T F h (F.switchConfiguration T) (currentPredecessor T F h (F.switchConfiguration T) I.val) :=
      gamma_return_backward_two T F h γ star I hit
    have forward : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) J.val) ≠ γ := by
      rw [value,current_right_inv]
      exact hit
    calc
      (gammaReturnForward T F h γ star J).val = currentSuccessor T F h (F.switchConfiguration T)
          (currentSuccessor T F h (F.switchConfiguration T) J.val) := gamma_return_forward_two T F h γ star J forward
      _ = currentSuccessor T F h (F.switchConfiguration T) (currentSuccessor T F h (F.switchConfiguration T)
          (currentPredecessor T F h (F.switchConfiguration T) (currentPredecessor T F h (F.switchConfiguration T) I.val))) :=
        congrArg (fun L => currentSuccessor T F h (F.switchConfiguration T) (currentSuccessor T F h (F.switchConfiguration T) L)) value
      _ = I.val := by rw [current_right_inv,current_right_inv]

noncomputable def gammaReturnPermutation : Bijection (GammaInterval T F h γ) (GammaInterval T F h γ) where
  toFun := gammaReturnForward T F h γ star
  invFun := gammaReturnBackward T F h γ star
  left_inv := gamma_return_left_inv T F h γ star
  right_inv := gamma_return_right_inv T F h γ star

theorem gamma_return_forward_value (I : GammaInterval T F h γ) :
    ((gammaReturnPermutation T F h γ star).toFun I).val =
      currentIntervalPower T F h (F.switchConfiguration T) (gammaReturnTime T F h γ I) I.val := by
  classical
  by_cases hit : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) I.val) = γ
  · simp only [gammaReturnTime,hit,ite_true]
    exact congrArg Subtype.val (gamma_return_forward_one T F h γ star I hit)
  · simp only [gammaReturnTime,hit,ite_false]
    exact gamma_return_forward_two T F h γ star I hit

noncomputable def gammaFinalBackwardPower : Nat → Interval T F h → Interval T F h
  | 0,J => J
  | n+1,J => currentPredecessor T F h (F.switchConfiguration T) (gammaFinalBackwardPower n J)

theorem gamma_return_backward_value (I : GammaInterval T F h γ) :
    ((gammaReturnPermutation T F h γ star).invFun I).val =
      gammaFinalBackwardPower T F h (gammaReturnBackwardTime T F h γ I) I.val := by
  classical
  by_cases hit : ownerOld T F h (currentPredecessor T F h (F.switchConfiguration T) I.val) = γ
  · simp only [gammaReturnBackwardTime,hit,ite_true]
    exact congrArg Subtype.val (gamma_return_backward_one T F h γ star I hit)
  · simp only [gammaReturnBackwardTime,hit,ite_false]
    exact gamma_return_backward_two T F h γ star I hit

theorem gamma_return_first_positive (star : Star T F h γ) (I : GammaInterval T F h γ) :
    ownerOld T F h (currentIntervalPower T F h (F.switchConfiguration T) (gammaReturnTime T F h γ I) I.val) = γ ∧
      ∀ k, 0 < k → k < gammaReturnTime T F h γ I → ownerOld T F h (currentIntervalPower T F h (F.switchConfiguration T) k I.val) ≠ γ := by
  classical
  refine ⟨?_,?_⟩
  · rw [← gamma_return_forward_value T F h γ star I]
    exact ((gammaReturnPermutation T F h γ star).toFun I).property
  · intro k positive small
    by_cases hit : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) I.val) = γ
    · simp only [gammaReturnTime,hit,ite_true] at small
      omega
    · simp only [gammaReturnTime,hit,ite_false] at small
      have hk : k = 1 := by omega
      subst k
      exact hit

theorem gamma_return_backward_first_positive (star : Star T F h γ) (I : GammaInterval T F h γ) :
    ownerOld T F h (gammaFinalBackwardPower T F h (gammaReturnBackwardTime T F h γ I) I.val) = γ ∧
      ∀ k, 0 < k → k < gammaReturnBackwardTime T F h γ I → ownerOld T F h (gammaFinalBackwardPower T F h k I.val) ≠ γ := by
  classical
  refine ⟨?_,?_⟩
  · rw [← gamma_return_backward_value T F h γ star I]
    exact ((gammaReturnPermutation T F h γ star).invFun I).property
  · intro k positive small
    by_cases hit : ownerOld T F h (currentPredecessor T F h (F.switchConfiguration T) I.val) = γ
    · simp only [gammaReturnBackwardTime,hit,ite_true] at small
      omega
    · simp only [gammaReturnBackwardTime,hit,ite_false] at small
      have hk : k = 1 := by omega
      subst k
      exact hit

theorem gamma_return_from_one_step (I J : GammaInterval T F h γ)
    (route : currentSuccessor T F h (F.switchConfiguration T) I.val = J.val) :
    (gammaReturnPermutation T F h γ star).toFun I = J := by
  have hit := (congrArg (ownerOld T F h) route).trans J.property
  exact (gamma_return_forward_one T F h γ star I hit).trans (Subtype.ext route)

theorem gamma_return_from_two_steps (I J : GammaInterval T F h γ)
    (miss : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) I.val) ≠ γ)
    (route : currentSuccessor T F h (F.switchConfiguration T) (currentSuccessor T F h (F.switchConfiguration T) I.val) = J.val) :
    (gammaReturnPermutation T F h γ star).toFun I = J :=
  Subtype.ext ((gamma_return_forward_two T F h γ star I miss).trans route)

theorem final_orbit_meets_gamma (star : Star T F h γ) (O : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) :
    ∃ I : GammaInterval T F h γ, currentIntervalOrbitClass T F h (F.switchConfiguration T) I.val = O := by
  classical
  induction O using Quotient.inductionOn with
  | h J =>
    by_cases hit : ownerOld T F h J = γ
    · exact ⟨⟨J,hit⟩,rfl⟩
    · exact ⟨⟨currentSuccessor T F h (F.switchConfiguration T) J,(final_non_gamma_neighbours T F h γ star J hit).1⟩,
        (currentIntervalOrbitClass_eq_iff T F h (F.switchConfiguration T) _ _).mpr ⟨0,1,rfl⟩⟩

end TurmiteLean.Phase3
