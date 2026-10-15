import TurmiteLean.Phase3.GammaReturn
import TurmiteLean.Phase3.GammaPhysicalExamples

namespace TurmiteLean.Phase3.GammaReturnExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing GeometricExamples SwitchExamples
open LocalIncidenceExamples InteractionBlocksExamples GammaStarExamples GammaPhysicalExamples

def returnIndex {n : Nat} (next : Fin n → Fin n) (owned : Fin n → Bool) (i : Fin n) : Fin n :=
  if owned (next i) then next i else next (next i)

/-- Physical-table helper: every ownership and successor premise is discharged below. -/
theorem return_from_finite_table (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (γ : MarkedOldOrbit T F h) (star : Star T F h γ) {n : Nat}
    (point : Fin n → Interval T F h) (owned : Fin n → Bool)
    (owners : ∀ i, ownerOld T F h (point i) = γ ↔ owned i = true)
    (next : Fin n → Fin n)
    (table : ∀ i, currentSuccessor T F h (F.switchConfiguration T) (point i) = point (next i))
    (i : Fin n) (hi : owned i = true) :
    ((gammaReturnPermutation T F h γ star).toFun ⟨point i,(owners i).mpr hi⟩).val = point (returnIndex next owned i) := by
  classical
  by_cases hit : owned (next i) = true
  · have owns : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) (point i)) = γ :=
      (congrArg (ownerOld T F h) (table i)).trans ((owners (next i)).mpr hit)
    have indexEq : returnIndex next owned i = next i := by simp only [returnIndex,hit,ite_true]
    exact (congrArg Subtype.val (gamma_return_forward_one T F h γ star ⟨point i,(owners i).mpr hi⟩ owns)).trans
      ((table i).trans (congrArg point indexEq).symm)
  · have miss : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) (point i)) ≠ γ := by
      rw [table]
      exact fun he => hit ((owners (next i)).mp he)
    have indexEq : returnIndex next owned i = next (next i) := by simp [returnIndex,hit]
    exact (gamma_return_forward_two T F h γ star ⟨point i,(owners i).mpr hi⟩ miss).trans
      (((congrArg (currentSuccessor T F h (F.switchConfiguration T)) (table i)).trans (table (next i))).trans
        (congrArg point indexEq).symm)

theorem time_from_finite_table (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (γ : MarkedOldOrbit T F h) {n : Nat}
    (point : Fin n → Interval T F h) (owned : Fin n → Bool)
    (owners : ∀ i, ownerOld T F h (point i) = γ ↔ owned i = true)
    (next : Fin n → Fin n)
    (table : ∀ i, currentSuccessor T F h (F.switchConfiguration T) (point i) = point (next i))
    (i : Fin n) (hi : owned i = true) :
    gammaReturnTime T F h γ ⟨point i,(owners i).mpr hi⟩ = if owned (next i) then 1 else 2 := by
  classical
  unfold gammaReturnTime
  simp only [table,owners]

theorem inverse_from_forward_table (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (γ : MarkedOldOrbit T F h) (star : Star T F h γ) (I J : GammaInterval T F h γ)
    (route : (gammaReturnPermutation T F h γ star).toFun I = J) :
    (gammaReturnPermutation T F h γ star).invFun J = I :=
  (congrArg (gammaReturnPermutation T F h γ star).invFun route).symm.trans
    ((gammaReturnPermutation T F h γ star).left_inv I)

def singleGammaFlag (i : Fin 2) : Bool := i = 0

theorem single_blank_owners (i : Fin 2) :
    ownerOld blank single (blank_terminates single) (singleInterval blank (blank_terminates single) i) = singleBlankGamma 0 ↔ singleGammaFlag i = true := by
  have hn : ownerOld blank single (blank_terminates single) (singleInterval blank (blank_terminates single) 1) ≠ singleBlankGamma 0 := by
    rcases single_blank_single 0 with hf | hz
    · exact hf.2
    · exact False.elim (hz.2 rfl)
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun he => False.elim (hn he),fun he => False.elim ((by decide : singleGammaFlag 1 ≠ true) he)⟩

noncomputable def blankGammaInterval : GammaInterval blank single (blank_terminates single) (singleBlankGamma 0) :=
  ⟨singleInterval blank (blank_terminates single) 0,rfl⟩

theorem blank_return_two_steps :
    (gammaReturnPermutation _ _ _ _ (single_blank_star 0)).toFun blankGammaInterval = blankGammaInterval ∧
      gammaReturnTime blank single (blank_terminates single) (singleBlankGamma 0) blankGammaInterval = 2 := by
  constructor
  · apply Subtype.ext
    exact return_from_finite_table _ _ _ _ (single_blank_star 0) _ singleGammaFlag single_blank_owners singleSwap singleton_blank_after 0 rfl
  · exact time_from_finite_table _ _ _ _ _ singleGammaFlag single_blank_owners singleSwap singleton_blank_after 0 rfl

theorem blank_backward_two_steps :
    (gammaReturnPermutation _ _ _ _ (single_blank_star 0)).invFun blankGammaInterval = blankGammaInterval :=
  inverse_from_forward_table _ _ _ _ (single_blank_star 0) _ _ blank_return_two_steps.1

theorem shared_return_one_step (i : Fin 2) :
    (gammaReturnPermutation sharedOld single shared_terminates singleSharedGamma single_shared_star).toFun (singleSharedInterval i) = singleSharedInterval i ∧
      gammaReturnTime sharedOld single shared_terminates singleSharedGamma (singleSharedInterval i) = 1 := by
  refine ⟨gamma_return_from_one_step _ _ _ _ single_shared_star _ _ (singleton_shared_after i),?_⟩
  have owns : ownerOld sharedOld single shared_terminates
      (currentSuccessor sharedOld single shared_terminates (single.switchConfiguration sharedOld) (singleSharedInterval i).val) = singleSharedGamma := by
    change ownerOld sharedOld single shared_terminates
      (currentSuccessor sharedOld single shared_terminates (single.switchConfiguration sharedOld) (singleInterval sharedOld shared_terminates i)) = _
    rw [singleton_shared_after]
    exact single_shared_gamma_all _
  simp only [gammaReturnTime,owns,ite_true]

def adjacentGammaFlag (i : Fin 4) : Bool := decide (adjOldLabel i = 0)

theorem adjacent_owners (i : Fin 4) :
    ownerOld blank adjacent (blank_terminates adjacent) (adjInterval i) = adjacentGamma 0 ↔ adjacentGammaFlag i = true := by
  constructor
  · intro he
    exact decide_eq_true (adj_owner_colour i 0 he)
  · intro he
    have colour : adjOldLabel i = 0 := of_decide_eq_true he
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim ((by decide : adjOldLabel 1 ≠ 0) colour)
    · exact False.elim ((by decide : adjOldLabel 2 ≠ 0) colour)
    · exact adjacent_zero_owner_three

noncomputable def adjacentGammaInterval (i : Fin 4) (hi : adjacentGammaFlag i = true) :
    GammaInterval blank adjacent (blank_terminates adjacent) (adjacentGamma 0) := ⟨adjInterval i,(adjacent_owners i).mpr hi⟩

theorem adjacent_return_table (i : Fin 4) (hi : adjacentGammaFlag i = true) :
    ((gammaReturnPermutation _ _ _ _ adjacent_star_positive).toFun (adjacentGammaInterval i hi)).val = adjInterval (piNone i) := by
  have table : ∀ i : Fin 4, adjacentGammaFlag i = true → returnIndex piXY adjacentGammaFlag i = piNone i := by decide
  exact (return_from_finite_table _ _ _ _ adjacent_star_positive adjInterval adjacentGammaFlag adjacent_owners piXY adjacent_both_table i hi).trans
    (congrArg adjInterval (table i hi))

theorem adjacent_return_times (i : Fin 4) (hi : adjacentGammaFlag i = true) :
    gammaReturnTime _ _ _ _ (adjacentGammaInterval i hi) = 2 := by
  have table : ∀ i : Fin 4, adjacentGammaFlag i = true → (if adjacentGammaFlag (piXY i) then 1 else 2) = 2 := by decide
  exact (time_from_finite_table _ _ _ _ adjInterval adjacentGammaFlag adjacent_owners piXY adjacent_both_table i hi).trans (table i hi)

def c1GammaFlag (i : Fin 4) : Bool := decide (c1Parity i = 0)
theorem c1_owners (i : Fin 4) : ownerOld c1Old c1F c1_terminates (c1Interval i) = c1Gamma ↔ c1GammaFlag i = true := by
  simpa only [c1GammaFlag,decide_eq_true_eq] using c1_owner_iff i
noncomputable def c1GammaInterval (i : Fin 4) (hi : c1GammaFlag i = true) : GammaInterval c1Old c1F c1_terminates c1Gamma :=
  ⟨c1Interval i,(c1_owners i).mpr hi⟩
theorem c1_full_successor (i : Fin 4) : currentSuccessor c1Old c1F c1_terminates (c1F.switchConfiguration c1Old) (c1Interval i) = c1Interval (c1FinalNext i) := by
  rw [← c1_all_selection_configuration]
  exact c1_final_successor i

theorem c1_return_fixed (i : Fin 4) (hi : c1GammaFlag i = true) :
    (gammaReturnPermutation _ _ _ _ c1_star).toFun (c1GammaInterval i hi) = c1GammaInterval i hi := by
  apply Subtype.ext
  have table : ∀ i : Fin 4, c1GammaFlag i = true → returnIndex c1FinalNext c1GammaFlag i = i := by decide
  exact (return_from_finite_table _ _ _ _ c1_star c1Interval c1GammaFlag c1_owners c1FinalNext c1_full_successor i hi).trans
    (congrArg c1Interval (table i hi))

theorem c1_return_times (i : Fin 4) (hi : c1GammaFlag i = true) : gammaReturnTime _ _ _ _ (c1GammaInterval i hi) = 2 := by
  have table : ∀ i : Fin 4, c1GammaFlag i = true → (if c1GammaFlag (c1FinalNext i) then 1 else 2) = 2 := by decide
  exact (time_from_finite_table _ _ _ _ c1Interval c1GammaFlag c1_owners c1FinalNext c1_full_successor i hi).trans (table i hi)

def tripleGammaFlag (i : Fin 6) : Bool := decide (tripleParity i = 0)
theorem triple_owners (i : Fin 6) : ownerOld tripleOld tripleF triple_terminates (tripleInterval tripleOld triple_terminates i) = tripleGamma ↔ tripleGammaFlag i = true := by
  simpa only [tripleGammaFlag,decide_eq_true_eq] using triple_owner_iff i
noncomputable def tripleGammaInterval (i : Fin 6) (hi : tripleGammaFlag i = true) : GammaInterval tripleOld tripleF triple_terminates tripleGamma :=
  ⟨tripleInterval tripleOld triple_terminates i,(triple_owners i).mpr hi⟩

theorem triple_return_fixed (i : Fin 6) (hi : tripleGammaFlag i = true) :
    (gammaReturnPermutation _ _ _ _ triple_star).toFun (tripleGammaInterval i hi) = tripleGammaInterval i hi := by
  apply Subtype.ext
  have table : ∀ i : Fin 6, tripleGammaFlag i = true → returnIndex tripleFinalNext tripleGammaFlag i = i := by decide
  exact (return_from_finite_table _ _ _ _ triple_star _ tripleGammaFlag triple_owners tripleFinalNext triple_final_successor i hi).trans
    (congrArg (tripleInterval tripleOld triple_terminates) (table i hi))

theorem triple_return_times (i : Fin 6) (hi : tripleGammaFlag i = true) : gammaReturnTime _ _ _ _ (tripleGammaInterval i hi) = 2 := by
  have table : ∀ i : Fin 6, tripleGammaFlag i = true → (if tripleGammaFlag (tripleFinalNext i) then 1 else 2) = 2 := by decide
  exact (time_from_finite_table _ _ _ _ _ tripleGammaFlag triple_owners tripleFinalNext triple_final_successor i hi).trans (table i hi)

def twoPieceFinalNext (i : Fin 6) : Fin 6 := if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 0 else if i = 3 then 5 else if i = 4 then 2 else 1

/-- New full final table, derived from the certified geometric matching and actual tile pairings. -/
theorem two_piece_full_final_table (i : Fin 6) : currentSuccessor twoPieceOld tripleF two_piece_terminates (tripleF.switchConfiguration twoPieceOld)
    (tripleInterval twoPieceOld two_piece_terminates i) = tripleInterval twoPieceOld two_piece_terminates (twoPieceFinalNext i) :=
  triple_successor_from_physical_pairing twoPieceOld two_piece_terminates two_piece_extracted_matching _ twoPieceFinalNext (by decide) i

def twoPieceGammaFlag (i : Fin 6) : Bool := decide (twoPieceOldColour i = 0)
theorem two_piece_owners (i : Fin 6) : ownerOld twoPieceOld tripleF two_piece_terminates (tripleInterval twoPieceOld two_piece_terminates i) = twoPieceGamma ↔ twoPieceGammaFlag i = true := by
  simpa only [twoPieceGammaFlag,decide_eq_true_eq] using two_piece_owner_iff i
noncomputable def twoPieceInterval (i : Fin 6) (hi : twoPieceGammaFlag i = true) : GammaInterval twoPieceOld tripleF two_piece_terminates twoPieceGamma :=
  ⟨tripleInterval twoPieceOld two_piece_terminates i,(two_piece_owners i).mpr hi⟩
def twoPieceReturnNext (i : Fin 6) : Fin 6 := if i = 0 then 3 else if i = 1 then 4 else if i = 3 then 1 else 0

theorem two_piece_return_table (i : Fin 6) (hi : twoPieceGammaFlag i = true) :
    ((gammaReturnPermutation _ _ _ _ two_piece_star).toFun (twoPieceInterval i hi)).val = tripleInterval twoPieceOld two_piece_terminates (twoPieceReturnNext i) := by
  have table : ∀ i : Fin 6, twoPieceGammaFlag i = true → returnIndex twoPieceFinalNext twoPieceGammaFlag i = twoPieceReturnNext i := by decide
  exact (return_from_finite_table _ _ _ _ two_piece_star _ twoPieceGammaFlag two_piece_owners twoPieceFinalNext two_piece_full_final_table i hi).trans
    (congrArg (tripleInterval twoPieceOld two_piece_terminates) (table i hi))

theorem two_piece_return_times (i : Fin 6) (hi : twoPieceGammaFlag i = true) :
    gammaReturnTime _ _ _ _ (twoPieceInterval i hi) = if i = 0 ∨ i = 1 then 1 else 2 := by
  have table : ∀ i : Fin 6, twoPieceGammaFlag i = true →
      (if twoPieceGammaFlag (twoPieceFinalNext i) then 1 else 2) = if i = 0 ∨ i = 1 then 1 else 2 := by decide
  exact (time_from_finite_table _ _ _ _ _ twoPieceGammaFlag two_piece_owners twoPieceFinalNext two_piece_full_final_table i hi).trans (table i hi)

theorem shared_backward_table (i : Fin 2) :
    (gammaReturnPermutation _ _ _ _ single_shared_star).invFun (singleSharedInterval i) = singleSharedInterval i :=
  inverse_from_forward_table _ _ _ _ single_shared_star _ _ (shared_return_one_step i).1

theorem c1_backward_table (i : Fin 4) (hi : c1GammaFlag i = true) :
    (gammaReturnPermutation _ _ _ _ c1_star).invFun (c1GammaInterval i hi) = c1GammaInterval i hi :=
  inverse_from_forward_table _ _ _ _ c1_star _ _ (c1_return_fixed i hi)

theorem triple_backward_table (i : Fin 6) (hi : tripleGammaFlag i = true) :
    (gammaReturnPermutation _ _ _ _ triple_star).invFun (tripleGammaInterval i hi) = tripleGammaInterval i hi :=
  inverse_from_forward_table _ _ _ _ triple_star _ _ (triple_return_fixed i hi)

theorem adjacent_backward_table (i : Fin 4) (hi : adjacentGammaFlag i = true) :
    ((gammaReturnPermutation _ _ _ _ adjacent_star_positive).invFun (adjacentGammaInterval i hi)).val = adjInterval (piNone i) := by
  have owned : ∀ i : Fin 4, adjacentGammaFlag i = true → adjacentGammaFlag (piNone i) = true := by decide
  have cancel : ∀ i : Fin 4, piNone (piNone i) = i := by decide
  have route : (gammaReturnPermutation _ _ _ _ adjacent_star_positive).toFun (adjacentGammaInterval (piNone i) (owned i hi)) = adjacentGammaInterval i hi :=
    Subtype.ext ((adjacent_return_table (piNone i) (owned i hi)).trans (congrArg adjInterval (cancel i)))
  exact congrArg Subtype.val (inverse_from_forward_table _ _ _ _ adjacent_star_positive _ _ route)

def twoPieceReturnPrev (i : Fin 6) : Fin 6 := if i = 0 then 4 else if i = 1 then 3 else if i = 3 then 0 else 1

theorem two_piece_backward_table (i : Fin 6) (hi : twoPieceGammaFlag i = true) :
    ((gammaReturnPermutation _ _ _ _ two_piece_star).invFun (twoPieceInterval i hi)).val = tripleInterval twoPieceOld two_piece_terminates (twoPieceReturnPrev i) := by
  have owned : ∀ i : Fin 6, twoPieceGammaFlag i = true → twoPieceGammaFlag (twoPieceReturnPrev i) = true := by decide
  have cancel : ∀ i : Fin 6, twoPieceGammaFlag i = true → twoPieceReturnNext (twoPieceReturnPrev i) = i := by decide
  have route : (gammaReturnPermutation _ _ _ _ two_piece_star).toFun (twoPieceInterval (twoPieceReturnPrev i) (owned i hi)) = twoPieceInterval i hi :=
    Subtype.ext ((two_piece_return_table (twoPieceReturnPrev i) (owned i hi)).trans
      (congrArg (tripleInterval twoPieceOld two_piece_terminates) (cancel i hi)))
  exact congrArg Subtype.val (inverse_from_forward_table _ _ _ _ two_piece_star _ _ route)

end TurmiteLean.Phase3.GammaReturnExamples
