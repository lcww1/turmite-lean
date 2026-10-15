import TurmiteLean.Phase3.GammaReturn
import TurmiteLean.Phase3.CompanionHypergraph

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing
open Classical

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (γ : MarkedOldOrbit T F h)
variable (star : Star T F h γ)

/-- Native powers precede any bridge to full native or physical classes. -/
noncomputable def gammaReturnPower : Nat → GammaInterval T F h γ → GammaInterval T F h γ
  | 0,I => I
  | n+1,I => (gammaReturnPermutation T F h γ star).toFun (gammaReturnPower n I)

theorem gamma_return_power_zero (I : GammaInterval T F h γ) : gammaReturnPower T F h γ star 0 I = I := rfl

theorem gamma_return_power_succ (n : Nat) (I : GammaInterval T F h γ) :
    gammaReturnPower T F h γ star (n+1) I = (gammaReturnPermutation T F h γ star).toFun (gammaReturnPower T F h γ star n I) := rfl

theorem gamma_return_power_add (m n : Nat) (I : GammaInterval T F h γ) :
    gammaReturnPower T F h γ star (m+n) I = gammaReturnPower T F h γ star m (gammaReturnPower T F h γ star n I) := by
  induction m with
  | zero => simp only [Nat.zero_add,gammaReturnPower]
  | succ m ih => simpa only [Nat.succ_add,gammaReturnPower] using congrArg (gammaReturnPermutation T F h γ star).toFun ih

def GammaReturnOrbit (I J : GammaInterval T F h γ) : Prop :=
  ∃ m n, gammaReturnPower T F h γ star m I = gammaReturnPower T F h γ star n J

theorem gamma_return_orbit_refl (I : GammaInterval T F h γ) : GammaReturnOrbit T F h γ star I I := ⟨0,0,rfl⟩

theorem gamma_return_orbit_symm {I J : GammaInterval T F h γ} :
    GammaReturnOrbit T F h γ star I J → GammaReturnOrbit T F h γ star J I := by
  rintro ⟨m,n,he⟩
  exact ⟨n,m,he.symm⟩

theorem gamma_return_orbit_trans {I J K : GammaInterval T F h γ}
    (first : GammaReturnOrbit T F h γ star I J) (second : GammaReturnOrbit T F h γ star J K) :
    GammaReturnOrbit T F h γ star I K := by
  obtain ⟨m,n,hm⟩ := first
  obtain ⟨k,l,hk⟩ := second
  refine ⟨k+m,n+l,?_⟩
  rw [gamma_return_power_add,gamma_return_power_add,← hk,hm,
    ← gamma_return_power_add,← gamma_return_power_add,Nat.add_comm k n]

def gammaReturnSetoid : Setoid (GammaInterval T F h γ) where
  r := GammaReturnOrbit T F h γ star
  iseqv := ⟨gamma_return_orbit_refl T F h γ star,gamma_return_orbit_symm T F h γ star,
    gamma_return_orbit_trans T F h γ star⟩

def GammaReturnOrbitClass := Quotient (gammaReturnSetoid T F h γ star)
def gammaReturnClass (I : GammaInterval T F h γ) : GammaReturnOrbitClass T F h γ star := Quotient.mk _ I

theorem gamma_return_class_eq_iff (I J : GammaInterval T F h γ) :
    gammaReturnClass T F h γ star I = gammaReturnClass T F h γ star J ↔ GammaReturnOrbit T F h γ star I J :=
  ⟨Quotient.exact,fun he => Quotient.sound (s := gammaReturnSetoid T F h γ star) he⟩

/-- Physical time counts actual steps, irrespective of geometric interval length. -/
noncomputable def gammaReturnElapsed : Nat → GammaInterval T F h γ → Nat
  | 0,_ => 0
  | n+1,I => gammaReturnElapsed n I + gammaReturnTime T F h γ (gammaReturnPower T F h γ star n I)

theorem gamma_return_elapsed_bounds (n : Nat) (I : GammaInterval T F h γ) :
    n ≤ gammaReturnElapsed T F h γ star n I ∧ gammaReturnElapsed T F h γ star n I ≤ 2*n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    have bounds := gamma_return_time_bounds T F h γ (gammaReturnPower T F h γ star n I)
    change n+1 ≤ gammaReturnElapsed T F h γ star n I + _ ∧ _ + _ ≤ 2*(n+1)
    omega

theorem gamma_return_power_expansion (n : Nat) (I : GammaInterval T F h γ) :
    (gammaReturnPower T F h γ star n I).val =
      currentIntervalPower T F h (F.switchConfiguration T) (gammaReturnElapsed T F h γ star n I) I.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gamma_return_power_succ,gamma_return_forward_value]
    change currentIntervalPower T F h (F.switchConfiguration T) _ _ =
      currentIntervalPower T F h (F.switchConfiguration T)
        (gammaReturnElapsed T F h γ star n I + gammaReturnTime T F h γ (gammaReturnPower T F h γ star n I)) I.val
    rw [Nat.add_comm (gammaReturnElapsed T F h γ star n I),current_interval_power_add,ih]

/-- Immediate forward normalisation, never an orbit representative choice. -/
noncomputable def gammaNormalize (J : Interval T F h) : GammaInterval T F h γ := by
  classical
  exact if hit : ownerOld T F h J = γ then ⟨J,hit⟩
    else ⟨currentSuccessor T F h (F.switchConfiguration T) J,(final_non_gamma_neighbours T F h γ star J hit).1⟩

theorem gamma_normalize_gamma (J : Interval T F h) (hit : ownerOld T F h J = γ) :
    gammaNormalize T F h γ star J = ⟨J,hit⟩ := by
  classical
  simp only [gammaNormalize,hit,↓reduceDIte]

theorem gamma_normalize_non_gamma (J : Interval T F h) (miss : ownerOld T F h J ≠ γ) :
    (gammaNormalize T F h γ star J).val = currentSuccessor T F h (F.switchConfiguration T) J := by
  classical
  simp only [gammaNormalize,miss,↓reduceDIte]

theorem gamma_normalize_entry (I : GammaInterval T F h γ) : gammaNormalize T F h γ star I.val = I :=
  gamma_normalize_gamma T F h γ star I.val I.property

theorem gamma_normalize_step (J : Interval T F h) :
    gammaNormalize T F h γ star (currentSuccessor T F h (F.switchConfiguration T) J) =
      if ownerOld T F h J = γ then (gammaReturnPermutation T F h γ star).toFun (gammaNormalize T F h γ star J)
      else gammaNormalize T F h γ star J := by
  classical
  by_cases hit : ownerOld T F h J = γ
  · rw [if_pos hit,gamma_normalize_gamma T F h γ star J hit]
    by_cases next : ownerOld T F h (currentSuccessor T F h (F.switchConfiguration T) J) = γ
    · exact (gamma_normalize_gamma T F h γ star _ next).trans
        (gamma_return_forward_one T F h γ star ⟨J,hit⟩ next).symm
    · exact Subtype.ext ((gamma_normalize_non_gamma T F h γ star _ next).trans
        (gamma_return_forward_two T F h γ star ⟨J,hit⟩ next).symm)
  · rw [if_neg hit]
    have next := (final_non_gamma_neighbours T F h γ star J hit).1
    exact (gamma_normalize_gamma T F h γ star _ next).trans
      (Subtype.ext (gamma_normalize_non_gamma T F h γ star J hit).symm)

theorem gamma_full_power_contraction (n : Nat) (J : Interval T F h) :
    ∃ m, m ≤ n ∧ gammaReturnPower T F h γ star m (gammaNormalize T F h γ star J) =
      gammaNormalize T F h γ star (currentIntervalPower T F h (F.switchConfiguration T) n J) := by
  classical
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    obtain ⟨m,hm,he⟩ := ih
    by_cases hit : ownerOld T F h (currentIntervalPower T F h (F.switchConfiguration T) n J) = γ
    · refine ⟨m+1,by omega,?_⟩
      rw [gamma_return_power_succ,he,current_interval_power_succ,gamma_normalize_step,if_pos hit]
    · refine ⟨m,by omega,?_⟩
      rw [he,current_interval_power_succ,gamma_normalize_step,if_neg hit]

theorem gamma_normalize_respects_final {J K : Interval T F h}
    (native : CurrentIntervalOrbit T F h (F.switchConfiguration T) J K) :
    GammaReturnOrbit T F h γ star (gammaNormalize T F h γ star J) (gammaNormalize T F h γ star K) := by
  obtain ⟨m,n,he⟩ := native
  obtain ⟨a,_,ha⟩ := gamma_full_power_contraction T F h γ star m J
  obtain ⟨b,_,hb⟩ := gamma_full_power_contraction T F h γ star n K
  exact ⟨a,b,ha.trans ((congrArg (gammaNormalize T F h γ star) he).trans hb.symm)⟩

theorem gamma_return_native_iff_final (I J : GammaInterval T F h γ) :
    GammaReturnOrbit T F h γ star I J ↔ CurrentIntervalOrbit T F h (F.switchConfiguration T) I.val J.val := by
  constructor
  · rintro ⟨m,n,he⟩
    exact ⟨gammaReturnElapsed T F h γ star m I,gammaReturnElapsed T F h γ star n J,
      (gamma_return_power_expansion T F h γ star m I).symm.trans
        ((congrArg Subtype.val he).trans (gamma_return_power_expansion T F h γ star n J))⟩
  · intro native
    have he := gamma_normalize_respects_final T F h γ star native
    rw [gamma_normalize_entry,gamma_normalize_entry] at he
    exact he

noncomputable def gammaReturnToFinal : GammaReturnOrbitClass T F h γ star → CurrentIntervalOrbitClass T F h (F.switchConfiguration T) :=
  Quotient.lift (fun I => currentIntervalOrbitClass T F h (F.switchConfiguration T) I.val)
    (fun I J he => Quotient.sound (s := currentIntervalOrbitSetoid T F h (F.switchConfiguration T))
      ((gamma_return_native_iff_final T F h γ star I J).mp he))

noncomputable def finalToGammaReturn : CurrentIntervalOrbitClass T F h (F.switchConfiguration T) → GammaReturnOrbitClass T F h γ star :=
  Quotient.lift (fun J => gammaReturnClass T F h γ star (gammaNormalize T F h γ star J))
    (fun _ _ he => Quotient.sound (s := gammaReturnSetoid T F h γ star) (gamma_normalize_respects_final T F h γ star he))

theorem gamma_return_to_final_class (I : GammaInterval T F h γ) :
    gammaReturnToFinal T F h γ star (gammaReturnClass T F h γ star I) =
      currentIntervalOrbitClass T F h (F.switchConfiguration T) I.val := rfl

theorem final_to_gamma_return_class (J : Interval T F h) :
    finalToGammaReturn T F h γ star (currentIntervalOrbitClass T F h (F.switchConfiguration T) J) =
      gammaReturnClass T F h γ star (gammaNormalize T F h γ star J) := rfl

theorem gamma_return_quotient_left_inv (O : GammaReturnOrbitClass T F h γ star) :
    finalToGammaReturn T F h γ star (gammaReturnToFinal T F h γ star O) = O := by
  induction O using Quotient.inductionOn with
  | h I => change gammaReturnClass T F h γ star (gammaNormalize T F h γ star I.val) = _; rw [gamma_normalize_entry]; rfl

theorem gamma_return_quotient_right_inv (O : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) :
    gammaReturnToFinal T F h γ star (finalToGammaReturn T F h γ star O) = O := by
  classical
  induction O using Quotient.inductionOn with
  | h J =>
    change currentIntervalOrbitClass T F h (F.switchConfiguration T) (gammaNormalize T F h γ star J).val = _
    by_cases hit : ownerOld T F h J = γ
    · rw [gamma_normalize_gamma T F h γ star J hit]; rfl
    · rw [gamma_normalize_non_gamma T F h γ star J hit]
      exact Quotient.sound (s := currentIntervalOrbitSetoid T F h (F.switchConfiguration T)) ⟨0,1,rfl⟩

noncomputable def gammaReturnOrbitBijection :
    Bijection (GammaReturnOrbitClass T F h γ star) (CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) where
  toFun := gammaReturnToFinal T F h γ star
  invFun := finalToGammaReturn T F h γ star
  left_inv := gamma_return_quotient_left_inv T F h γ star
  right_inv := gamma_return_quotient_right_inv T F h γ star

noncomputable def gammaReturnAffectedBijection :
    Bijection (GammaReturnOrbitClass T F h γ star) (F.AffectedComponents (F.switchConfiguration T)) :=
  (gammaReturnOrbitBijection T F h γ star).trans
    (currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) (F.unchanged_off_set T))

theorem gamma_return_affected_representative (I : GammaInterval T F h γ) :
    ((gammaReturnAffectedBijection T F h γ star).toFun (gammaReturnClass T F h γ star I)).val =
      (F.switchConfiguration T).curveComponent (F.global (intervalEnd T F h I.val).val) :=
  current_reconstruction_class T F h _ (F.unchanged_off_set T) I.val

noncomputable def gammaReturnBlock (I : GammaInterval T F h γ) : PieceComponent T F h γ := pieceBlock T F h γ star I.val

theorem gamma_return_block_forward (I : GammaInterval T F h γ) :
    gammaReturnBlock T F h γ star ((gammaReturnPermutation T F h γ star).toFun I) = gammaReturnBlock T F h γ star I := by
  change pieceBlock T F h γ star ((gammaReturnPermutation T F h γ star).toFun I).val = _
  rw [gamma_return_forward_value]
  exact piece_block_power T F h γ star _ I.val

theorem gamma_return_block_backward (I : GammaInterval T F h γ) :
    gammaReturnBlock T F h γ star ((gammaReturnPermutation T F h γ star).invFun I) = gammaReturnBlock T F h γ star I := by
  have he := gamma_return_block_forward T F h γ star ((gammaReturnPermutation T F h γ star).invFun I)
  rw [(gammaReturnPermutation T F h γ star).right_inv] at he
  exact he.symm

theorem gamma_return_block_native {I J : GammaInterval T F h γ} (native : GammaReturnOrbit T F h γ star I J) :
    gammaReturnBlock T F h γ star I = gammaReturnBlock T F h γ star J :=
  piece_block_native T F h γ star ((gamma_return_native_iff_final T F h γ star I J).mp native)

noncomputable def gammaReturnToPieceComponent : GammaReturnOrbitClass T F h γ star → PieceComponent T F h γ :=
  Quotient.lift (gammaReturnBlock T F h γ star) (fun _ _ he => gamma_return_block_native T F h γ star he)

theorem gamma_return_piece_class (I : GammaInterval T F h γ) :
    gammaReturnToPieceComponent T F h γ star (gammaReturnClass T F h γ star I) = gammaReturnBlock T F h γ star I := rfl

theorem gamma_return_piece_commutes (O : GammaReturnOrbitClass T F h γ star) :
    gammaReturnToPieceComponent T F h γ star O = finalToPieceComponent T F h γ star ((gammaReturnOrbitBijection T F h γ star).toFun O) := by
  induction O using Quotient.inductionOn with | h I => rfl

theorem gamma_return_piece_surjective (C : PieceComponent T F h γ) :
    ∃ O : GammaReturnOrbitClass T F h γ star, gammaReturnToPieceComponent T F h γ star O = C := by
  obtain ⟨O,he⟩ := final_to_piece_surjective T F h γ star C
  refine ⟨(gammaReturnOrbitBijection T F h γ star).invFun O,?_⟩
  rw [gamma_return_piece_commutes,(gammaReturnOrbitBijection T F h γ star).right_inv]
  exact he

end TurmiteLean.Phase3
