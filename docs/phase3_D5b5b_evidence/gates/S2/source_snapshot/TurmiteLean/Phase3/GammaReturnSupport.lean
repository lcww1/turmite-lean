import TurmiteLean.Phase3.GammaReturnOrbits
import TurmiteLean.Phase2.IntervalBoundingBox

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing BoundingBox Classical

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)

/-- The local contribution belongs to the incoming label's actual entry end. -/
noncomputable def intervalEndCell (J : Interval T F h) : Cell := (intervalEnd T F h J).val.cell.val

noncomputable def intervalStartCell (J : Interval T F h) : Cell := (intervalStart T F h J).val.cell.val

def IntervalCellContribution (J : Interval T F h) (c : Cell) : Prop :=
  IntervalSupport T F h J c ∨ intervalEndCell T F h J = c

variable (γ : MarkedOldOrbit T F h)

abbrev GammaReturnStepIndex (I : GammaInterval T F h γ) := Fin (gammaReturnTime T F h γ I)

noncomputable def returnStepInterval (I : GammaInterval T F h γ) (k : GammaReturnStepIndex T F h γ I) : Interval T F h :=
  currentIntervalPower T F h (F.switchConfiguration T) k.val I.val

noncomputable def returnLabels (I : GammaInterval T F h γ) : List (Interval T F h) :=
  (List.range (gammaReturnTime T F h γ I)).map (fun k => currentIntervalPower T F h (F.switchConfiguration T) k I.val)

noncomputable def returnStepSite (I : GammaInterval T F h γ) (k : GammaReturnStepIndex T F h γ I) : Cell :=
  intervalEndCell T F h (returnStepInterval T F h γ I k)

noncomputable def returnStepArc (I : GammaInterval T F h γ) (k : GammaReturnStepIndex T F h γ I) : (F.switchConfiguration T).Arc :=
  (F.switchConfiguration T).arc (F.global (intervalEnd T F h (returnStepInterval T F h γ I k)).val)

/-- Arc identities are retained before the coordinate projection. -/
def RawReturnArc (J : Interval T F h) (a : (F.switchConfiguration T).Arc) : Prop :=
  ∃ q : LatticeHalfEdge, ¬ F.Contains q.cell ∧
    survivingComponent T F q = (intervalGeometricSegment T F h J).val ∧ (F.switchConfiguration T).arc q = a

def ReturnArcSupport (I : GammaInterval T F h γ) (a : (F.switchConfiguration T).Arc) : Prop :=
  ∃ k : GammaReturnStepIndex T F h γ I, RawReturnArc T F h (returnStepInterval T F h γ I k) a ∨ returnStepArc T F h γ I k = a

def ReturnSegmentSupport (I : GammaInterval T F h γ) (c : Cell) : Prop :=
  ∃ k : GammaReturnStepIndex T F h γ I, IntervalSupport T F h (returnStepInterval T F h γ I k) c

def ReturnExchangedSupport (I : GammaInterval T F h γ) (c : Cell) : Prop :=
  ∃ k : GammaReturnStepIndex T F h γ I, returnStepSite T F h γ I k = c

def ReturnStepSupport (I : GammaInterval T F h γ) (c : Cell) : Prop :=
  ReturnSegmentSupport T F h γ I c ∨ ReturnExchangedSupport T F h γ I c

theorem return_labels_mem (I : GammaInterval T F h γ) (J : Interval T F h) :
    J ∈ returnLabels T F h γ I ↔ ∃ k : GammaReturnStepIndex T F h γ I, returnStepInterval T F h γ I k = J := by
  simp only [returnLabels,List.mem_map,List.mem_range]
  exact ⟨fun ⟨n,hn,he⟩ => ⟨⟨n,hn⟩,he⟩,fun ⟨k,he⟩ => ⟨k.val,k.isLt,he⟩⟩

theorem return_labels_one (I : GammaInterval T F h γ) (time : gammaReturnTime T F h γ I = 1) :
    returnLabels T F h γ I = [I.val] := by rw [returnLabels,time]; rfl

theorem return_labels_two (I : GammaInterval T F h γ) (time : gammaReturnTime T F h γ I = 2) :
    returnLabels T F h γ I = [I.val,currentSuccessor T F h (F.switchConfiguration T) I.val] := by
  rw [returnLabels,time]; rfl

theorem gamma_return_step_cases (I : GammaInterval T F h γ) :
    (gammaReturnTime T F h γ I = 1 ∧ returnLabels T F h γ I = [I.val]) ∨
    (gammaReturnTime T F h γ I = 2 ∧ returnLabels T F h γ I = [I.val,currentSuccessor T F h (F.switchConfiguration T) I.val]) := by
  have bounds := gamma_return_time_bounds T F h γ I
  have times : gammaReturnTime T F h γ I = 1 ∨ gammaReturnTime T F h γ I = 2 := by omega
  exact times.elim (fun ht => Or.inl ⟨ht,return_labels_one T F h γ I ht⟩)
    (fun ht => Or.inr ⟨ht,return_labels_two T F h γ I ht⟩)

theorem return_step_support_labels (I : GammaInterval T F h γ) (c : Cell) :
    ReturnStepSupport T F h γ I c ↔ ∃ J, J ∈ returnLabels T F h γ I ∧ IntervalCellContribution T F h J c := by
  constructor
  · rintro (⟨k,hk⟩ | ⟨k,hk⟩)
    · exact ⟨_,(return_labels_mem T F h γ I _).mpr ⟨k,rfl⟩,Or.inl hk⟩
    · exact ⟨_,(return_labels_mem T F h γ I _).mpr ⟨k,rfl⟩,Or.inr hk⟩
  · rintro ⟨J,hm,hc⟩
    obtain ⟨k,rfl⟩ := (return_labels_mem T F h γ I J).mp hm
    exact hc.elim (fun hs => Or.inl ⟨k,hs⟩) (fun hx => Or.inr ⟨k,hx⟩)

theorem gamma_return_step_arc_cells (I : GammaInterval T F h γ) (c : Cell) :
    (∃ a : (F.switchConfiguration T).Arc, ReturnArcSupport T F h γ I a ∧ (F.switchConfiguration T).arcCell a = c) ↔
      ReturnStepSupport T F h γ I c := by
  constructor
  · rintro ⟨a,⟨k,raw | paired⟩,cell⟩
    · obtain ⟨q,hout,hseg,rfl⟩ := raw
      exact Or.inl ⟨k,q,cell,hout,hseg⟩
    · subst a
      exact Or.inr ⟨k,cell⟩
  · rintro (⟨k,q,hcell,hout,hseg⟩ | ⟨k,hcell⟩)
    · exact ⟨(F.switchConfiguration T).arc q,⟨k,Or.inl ⟨q,hout,hseg,rfl⟩⟩,hcell⟩
    · exact ⟨returnStepArc T F h γ I k,⟨k,Or.inr rfl⟩,hcell⟩

theorem return_step_end_support (I : GammaInterval T F h γ) :
    ReturnExchangedSupport T F h γ I (intervalEndCell T F h I.val) :=
  ⟨⟨0,by have := (gamma_return_time_bounds T F h γ I).1; omega⟩,rfl⟩

theorem return_step_local_inside (I : GammaInterval T F h γ) (c : Cell) (hc : ReturnExchangedSupport T F h γ I c) : F.Contains c := by
  obtain ⟨k,rfl⟩ := hc
  exact (intervalEnd T F h (returnStepInterval T F h γ I k)).val.cell.property

theorem return_step_raw_outside (I : GammaInterval T F h γ) (c : Cell) (hc : ReturnSegmentSupport T F h γ I c) : ¬ F.Contains c := by
  obtain ⟨k,hk⟩ := hc
  exact interval_support_outside T F h _ c hk

/-- Native Γ membership, not a full-orbit or physical support definition. -/
def GammaReturnSupport (star : Star T F h γ) (O : GammaReturnOrbitClass T F h γ star) (c : Cell) : Prop :=
  ∃ I : GammaInterval T F h γ, gammaReturnClass T F h γ star I = O ∧ ReturnStepSupport T F h γ I c

def GammaReturnSegmentSupport (star : Star T F h γ) (O : GammaReturnOrbitClass T F h γ star) (c : Cell) : Prop :=
  ∃ I : GammaInterval T F h γ, gammaReturnClass T F h γ star I = O ∧ ReturnSegmentSupport T F h γ I c

def GammaReturnExchangedSupport (star : Star T F h γ) (O : GammaReturnOrbitClass T F h γ star) (c : Cell) : Prop :=
  ∃ I : GammaInterval T F h γ, gammaReturnClass T F h γ star I = O ∧ ReturnExchangedSupport T F h γ I c

/-- A canonical finite list of Γ labels, independent of all geometric orbits. -/
noncomputable def gammaGeometryLabels : List (GammaInterval T F h γ) :=
  (intervalLabels T F h).filterMap (fun J => if hg : ownerOld T F h J = γ then some ⟨J,hg⟩ else none)

theorem gamma_geometry_labels_cover (I : GammaInterval T F h γ) : I ∈ gammaGeometryLabels T F h γ := by
  apply List.mem_filterMap.mpr
  exact ⟨I.val,interval_labels_cover T F h I.val,by simp only [I.property,↓reduceDIte]⟩

/-- Independent finite raw-cell envelope; no physical-curve geometry is used. -/
noncomputable def intervalGeometryCells (J : Interval T F h) : List Cell :=
  (Classical.choose (interval_support_finite T F h J)) ++ [intervalEndCell T F h J]

theorem interval_geometry_cells_exact (J : Interval T F h) (c : Cell) :
    IntervalCellContribution T F h J c ↔ c ∈ intervalGeometryCells T F h J := by
  simp only [intervalGeometryCells,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  exact or_congr (Classical.choose_spec (interval_support_finite T F h J) c) eq_comm

noncomputable def geometryCellEnvelope : List Cell := (intervalLabels T F h).flatMap (intervalGeometryCells T F h)

variable (star : Star T F h γ)

theorem gamma_return_support_finite (O : GammaReturnOrbitClass T F h γ star) : FiniteSupport (GammaReturnSupport T F h γ star O) := by
  let envelope := geometryCellEnvelope T F h
  have bounded (c : Cell) (hc : GammaReturnSupport T F h γ star O c) : c ∈ envelope := by
    obtain ⟨I,_,hi⟩ := hc
    obtain ⟨J,_,hj⟩ := (return_step_support_labels T F h γ I c).mp hi
    exact List.mem_flatMap.mpr ⟨J,interval_labels_cover T F h J,(interval_geometry_cells_exact T F h J c).mp hj⟩
  exact ⟨envelope.filter (fun c => decide (GammaReturnSupport T F h γ star O c)),fun c => by
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hc => ⟨bounded c hc,hc⟩,And.right⟩⟩

theorem gamma_return_support_union (O : GammaReturnOrbitClass T F h γ star) (c : Cell) :
    GammaReturnSupport T F h γ star O c ↔ GammaReturnSegmentSupport T F h γ star O c ∨ GammaReturnExchangedSupport T F h γ star O c := by
  exact ⟨fun ⟨I,hi,hc⟩ => hc.elim (fun hs => Or.inl ⟨I,hi,hs⟩) (fun hx => Or.inr ⟨I,hi,hx⟩),
    fun hc => hc.elim (fun ⟨I,hi,hs⟩ => ⟨I,hi,Or.inl hs⟩) (fun ⟨I,hi,hx⟩ => ⟨I,hi,Or.inr hx⟩)⟩

theorem gamma_return_support_representative (I J : GammaInterval T F h γ) (same : GammaReturnOrbit T F h γ star I J) (c : Cell) :
    GammaReturnSupport T F h γ star (gammaReturnClass T F h γ star I) c ↔ GammaReturnSupport T F h γ star (gammaReturnClass T F h γ star J) c := by
  rw [(gamma_return_class_eq_iff T F h γ star I J).mpr same]

theorem gamma_return_exchanged_support_nonempty (O : GammaReturnOrbitClass T F h γ star) : ∃ c, GammaReturnExchangedSupport T F h γ star O c := by
  induction O using Quotient.inductionOn with
  | h I => exact ⟨intervalEndCell T F h I.val,I,rfl,return_step_end_support T F h γ I⟩

theorem gamma_return_terminal (I : GammaInterval T F h γ) :
    currentIntervalPower T F h (F.switchConfiguration T) (gammaReturnTime T F h γ I) I.val =
      ((gammaReturnPermutation T F h γ star).toFun I).val :=
  (gamma_return_forward_value T F h γ star I).symm

/-- Full native support is also specified from fixed interval contributions. -/
def FullNativeSupport (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (H : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) (c : Cell) : Prop :=
  ∃ J : Interval T F h, currentIntervalOrbitClass T F h (F.switchConfiguration T) J = H ∧ IntervalCellContribution T F h J c

theorem final_native_power_class (J : Interval T F h) (n : Nat) :
    currentIntervalOrbitClass T F h (F.switchConfiguration T) (currentIntervalPower T F h (F.switchConfiguration T) n J) =
      currentIntervalOrbitClass T F h (F.switchConfiguration T) J :=
  (currentIntervalOrbitClass_eq_iff T F h _ _ _).mpr ⟨0,n,rfl⟩

theorem gamma_return_step_label_class (I : GammaInterval T F h γ) (k : GammaReturnStepIndex T F h γ I) :
    currentIntervalOrbitClass T F h (F.switchConfiguration T) (returnStepInterval T F h γ I k) =
      currentIntervalOrbitClass T F h (F.switchConfiguration T) I.val := final_native_power_class T F h I.val k.val

theorem gamma_return_departures_cover (O : GammaReturnOrbitClass T F h γ star) (J : Interval T F h)
    (member : currentIntervalOrbitClass T F h (F.switchConfiguration T) J = gammaReturnToFinal T F h γ star O) :
    ∃ I : GammaInterval T F h γ, gammaReturnClass T F h γ star I = O ∧
      ∃ k : GammaReturnStepIndex T F h γ I, returnStepInterval T F h γ I k = J := by
  by_cases owned : ownerOld T F h J = γ
  · let I : GammaInterval T F h γ := ⟨J,owned⟩
    have cl : gammaReturnClass T F h γ star I = O := bijection_injective (gammaReturnOrbitBijection T F h γ star) member
    exact ⟨I,cl,⟨0,by have := (gamma_return_time_bounds T F h γ I).1; omega⟩,rfl⟩
  · let P := currentPredecessor T F h (F.switchConfiguration T) J
    let I : GammaInterval T F h γ := ⟨P,(final_non_gamma_neighbours T F h γ star J owned).2⟩
    have route : currentSuccessor T F h (F.switchConfiguration T) I.val = J := current_right_inv T F h _ J
    have time : gammaReturnTime T F h γ I = 2 := by
      unfold gammaReturnTime
      rw [route,if_neg owned]
    have same : currentIntervalOrbitClass T F h (F.switchConfiguration T) I.val = currentIntervalOrbitClass T F h (F.switchConfiguration T) J :=
      (currentIntervalOrbitClass_eq_iff T F h _ _ _).mpr ⟨1,0,route⟩
    have cl : gammaReturnClass T F h γ star I = O := bijection_injective (gammaReturnOrbitBijection T F h γ star) (same.trans member)
    exact ⟨I,cl,⟨1,by rw [time]; decide⟩,route⟩

theorem gamma_return_support_iff_full (O : GammaReturnOrbitClass T F h γ star) (c : Cell) :
    GammaReturnSupport T F h γ star O c ↔ FullNativeSupport T F h (gammaReturnToFinal T F h γ star O) c := by
  constructor
  · rintro ⟨I,hi,hc⟩
    obtain ⟨J,hj,contribution⟩ := (return_step_support_labels T F h γ I c).mp hc
    obtain ⟨k,rfl⟩ := (return_labels_mem T F h γ I J).mp hj
    exact ⟨_,(gamma_return_step_label_class T F h γ I k).trans (congrArg (gammaReturnToFinal T F h γ star) hi),contribution⟩
  · rintro ⟨J,hj,hc⟩
    obtain ⟨I,hi,k,hk⟩ := gamma_return_departures_cover T F h γ star O J hj
    exact ⟨I,hi,(return_step_support_labels T F h γ I c).mpr ⟨J,(return_labels_mem T F h γ I J).mpr ⟨k,hk⟩,hc⟩⟩

theorem final_native_power_eq_interval (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (n : Nat) (J : Interval T F h) :
    currentIntervalPower T F h (F.switchConfiguration T) n J = intervalPower T F h n J := by
  induction n with
  | zero => rfl
  | succ n ih => rw [current_interval_power_succ,current_successor_final,ih]; rfl

theorem final_native_relation_iff_interval (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (J K : Interval T F h) :
    CurrentIntervalOrbit T F h (F.switchConfiguration T) J K ↔ IntervalOrbit T F h J K := by
  unfold CurrentIntervalOrbit IntervalOrbit
  simp only [final_native_power_eq_interval]

noncomputable def finalNativeToInterval (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :
    CurrentIntervalOrbitClass T F h (F.switchConfiguration T) → IntervalOrbitClass T F h :=
  Quotient.lift (intervalOrbitClass T F h) (fun J K he => Quotient.sound ((final_native_relation_iff_interval T F h J K).mp he))

noncomputable def intervalToFinalNative (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :
    IntervalOrbitClass T F h → CurrentIntervalOrbitClass T F h (F.switchConfiguration T) :=
  Quotient.lift (currentIntervalOrbitClass T F h (F.switchConfiguration T))
    (fun J K he => Quotient.sound ((final_native_relation_iff_interval T F h J K).mpr he))

theorem final_native_interval_left_inv (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (H : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) : intervalToFinalNative T F h (finalNativeToInterval T F h H) = H := by
  induction H using Quotient.inductionOn with | h J => rfl

theorem final_native_interval_right_inv (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (O : IntervalOrbitClass T F h) : finalNativeToInterval T F h (intervalToFinalNative T F h O) = O := by
  induction O using Quotient.inductionOn with | h J => rfl

noncomputable def finalNativeIntervalBijection (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :
    Bijection (CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) (IntervalOrbitClass T F h) where
  toFun := finalNativeToInterval T F h
  invFun := intervalToFinalNative T F h
  left_inv := final_native_interval_left_inv T F h
  right_inv := final_native_interval_right_inv T F h

theorem final_native_interval_class (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (J : Interval T F h) :
    (finalNativeIntervalBijection T F h).toFun (currentIntervalOrbitClass T F h (F.switchConfiguration T) J) = intervalOrbitClass T F h J := rfl

theorem final_native_support_iff_D3 (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (H : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) (c : Cell) :
    FullNativeSupport T F h H c ↔ OrbitSupport T F h ((finalNativeIntervalBijection T F h).toFun H) c := by
  rw [orbit_support_intervals]
  constructor
  · rintro ⟨J,hj,hc⟩
    exact ⟨J,congrArg (finalNativeIntervalBijection T F h).toFun hj,hc⟩
  · rintro ⟨J,hj,hc⟩
    exact ⟨J,bijection_injective (finalNativeIntervalBijection T F h) hj,hc⟩

theorem final_native_reconstruction_coherent (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (H : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) :
    (intervalOrbitReconstructionBijection T F h).toFun ((finalNativeIntervalBijection T F h).toFun H) =
      (currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) (F.unchanged_off_set T)).toFun H := by
  induction H using Quotient.inductionOn with
  | h J =>
    apply Subtype.ext
    exact (current_reconstruction_class T F h _ (F.unchanged_off_set T) J).symm

theorem gamma_return_support_reconstruction (O : GammaReturnOrbitClass T F h γ star) (c : Cell) :
    GammaReturnSupport T F h γ star O c ↔
      (F.switchConfiguration T).CurveSupport ((gammaReturnAffectedBijection T F h γ star).toFun O).val c := by
  rw [gamma_return_support_iff_full,final_native_support_iff_D3,orbit_support_reconstruction,final_native_reconstruction_coherent]
  rfl

end TurmiteLean.Phase3
