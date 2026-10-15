import TurmiteLean.Phase3.GammaReturnSupport

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing BoundingBox Classical

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)

noncomputable def intervalContributionBox (J : Interval T F h) : OptionalBox :=
  hull (intervalBox T F h J) (point (intervalEndCell T F h J))

theorem interval_contribution_box_exact (J : Interval T F h) :
    Exact (IntervalCellContribution T F h J) (intervalContributionBox T F h J) :=
  exact_hull (interval_box_exact T F h J) (BoundingBoxReconstruction.exact_point _)

noncomputable def fullFinalBox (H : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) : OptionalBox :=
  orbitBox T F h ((finalNativeIntervalBijection T F h).toFun H)

theorem full_final_box_exact (H : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) :
    Exact (FullNativeSupport T F h H) (fullFinalBox T F h H) := by
  have he : FullNativeSupport T F h H = OrbitSupport T F h ((finalNativeIntervalBijection T F h).toFun H) :=
    funext (fun c => propext (final_native_support_iff_D3 T F h H c))
  rw [he]
  exact orbit_box_exact T F h _

variable (γ : MarkedOldOrbit T F h)

noncomputable def returnStepBox (I : GammaInterval T F h γ) : OptionalBox :=
  unionList ((returnLabels T F h γ I).map (intervalContributionBox T F h))

theorem gamma_return_step_box_exact (I : GammaInterval T F h γ) :
    Exact (ReturnStepSupport T F h γ I) (returnStepBox T F h γ I) := by
  have he : ReturnStepSupport T F h γ I =
      (fun c => ∃ J, J ∈ returnLabels T F h γ I ∧ IntervalCellContribution T F h J c) :=
    funext (fun c => propext (return_step_support_labels T F h γ I c))
  rw [he]
  exact exact_family _ _ _ (fun J _ => interval_contribution_box_exact T F h J)

variable (star : Star T F h γ)

/-- Public box: support and its independent finite proof precede all geometry bridges. -/
noncomputable def gammaReturnBox (O : GammaReturnOrbitClass T F h γ star) : OptionalBox :=
  supportBox (GammaReturnSupport T F h γ star O) (gamma_return_support_finite T F h γ star O)

theorem gamma_return_box_exact (O : GammaReturnOrbitClass T F h γ star) :
    Exact (GammaReturnSupport T F h γ star O) (gammaReturnBox T F h γ star O) := supportBox_exact _ _

noncomputable def gammaReturnBoxOn (O : GammaReturnOrbitClass T F h γ star) (xs : List (GammaInterval T F h γ)) : OptionalBox :=
  unionList (xs.map (fun I => if gammaReturnClass T F h γ star I = O then returnStepBox T F h γ I else empty))

theorem gamma_return_box_on_exact (O : GammaReturnOrbitClass T F h γ star)
    (xs : List (GammaInterval T F h γ)) (cover : ∀ I, I ∈ xs) :
    Exact (GammaReturnSupport T F h γ star O) (gammaReturnBoxOn T F h γ star O xs) := by
  have he : GammaReturnSupport T F h γ star O =
      (fun c => ∃ I, I ∈ xs ∧ gammaReturnClass T F h γ star I = O ∧ ReturnStepSupport T F h γ I c) := by
    funext c; apply propext
    exact ⟨fun ⟨I,hi,hc⟩ => ⟨I,cover I,hi,hc⟩,fun ⟨I,_,hi,hc⟩ => ⟨I,hi,hc⟩⟩
  rw [he]
  exact exact_family xs _ _ (fun I _ => BoundingBoxReconstruction.exact_restrict (gamma_return_step_box_exact T F h γ I) _)

theorem gamma_return_box_on (O : GammaReturnOrbitClass T F h γ star) (xs : List (GammaInterval T F h γ)) (cover : ∀ I, I ∈ xs) :
    gammaReturnBox T F h γ star O = gammaReturnBoxOn T F h γ star O xs :=
  exact_unique (gamma_return_box_exact T F h γ star O) (gamma_return_box_on_exact T F h γ star O xs cover)

theorem gamma_return_box_enumeration (O : GammaReturnOrbitClass T F h γ star)
    (xs ys : List (GammaInterval T F h γ)) (hx : ∀ I, I ∈ xs) (hy : ∀ I, I ∈ ys) :
    gammaReturnBoxOn T F h γ star O xs = gammaReturnBoxOn T F h γ star O ys :=
  exact_unique (gamma_return_box_on_exact T F h γ star O xs hx) (gamma_return_box_on_exact T F h γ star O ys hy)

theorem gamma_return_box_on_membership (O : GammaReturnOrbitClass T F h γ star)
    (xs ys : List (GammaInterval T F h γ)) (same : ∀ I, I ∈ xs ↔ I ∈ ys) :
    gammaReturnBoxOn T F h γ star O xs = gammaReturnBoxOn T F h γ star O ys := by
  apply unionList_enumeration
  intro b
  simp only [List.mem_map]
  exact ⟨fun ⟨I,hi,he⟩ => ⟨I,(same I).mp hi,he⟩,fun ⟨I,hi,he⟩ => ⟨I,(same I).mpr hi,he⟩⟩

theorem gamma_return_box_on_repeat (O : GammaReturnOrbitClass T F h γ star) (I : GammaInterval T F h γ) (xs : List (GammaInterval T F h γ)) :
    gammaReturnBoxOn T F h γ star O (I::I::xs) = gammaReturnBoxOn T F h γ star O (I::xs) := by
  apply gamma_return_box_on_membership
  intro J
  simp only [List.mem_cons]
  exact ⟨fun h => h.elim Or.inl id,fun h => Or.inr h⟩

theorem gamma_return_box_representative (I J : GammaInterval T F h γ) (same : GammaReturnOrbit T F h γ star I J) :
    gammaReturnBox T F h γ star (gammaReturnClass T F h γ star I) = gammaReturnBox T F h γ star (gammaReturnClass T F h γ star J) :=
  congrArg (gammaReturnBox T F h γ star) ((gamma_return_class_eq_iff T F h γ star I J).mpr same)

theorem gamma_return_box_nonempty (O : GammaReturnOrbitClass T F h γ star) : gammaReturnBox T F h γ star O ≠ empty := by
  obtain ⟨c,I,hi,hc⟩ := gamma_return_exchanged_support_nonempty T F h γ star O
  have bound := (gamma_return_box_exact T F h γ star O).1 c ⟨I,hi,Or.inr hc⟩
  intro he
  rw [he] at bound
  exact bound

theorem gamma_return_box_full (O : GammaReturnOrbitClass T F h γ star) :
    gammaReturnBox T F h γ star O = fullFinalBox T F h (gammaReturnToFinal T F h γ star O) := by
  have he : GammaReturnSupport T F h γ star O = FullNativeSupport T F h (gammaReturnToFinal T F h γ star O) :=
    funext (fun c => propext (gamma_return_support_iff_full T F h γ star O c))
  apply exact_unique (gamma_return_box_exact T F h γ star O)
  rw [he]
  exact full_final_box_exact T F h _

theorem gamma_return_box_physical (O : GammaReturnOrbitClass T F h γ star) :
    gammaReturnBox T F h γ star O = BoundingBoxReconstruction.curveBox T F h ((gammaReturnAffectedBijection T F h γ star).toFun O) := by
  have he : GammaReturnSupport T F h γ star O =
      (F.switchConfiguration T).CurveSupport ((gammaReturnAffectedBijection T F h γ star).toFun O).val :=
    funext (fun c => propext (gamma_return_support_reconstruction T F h γ star O c))
  apply exact_unique (gamma_return_box_exact T F h γ star O)
  rw [he]
  exact BoundingBoxReconstruction.curveBox_exact T F h _

theorem gamma_return_box_at_entry (I : GammaInterval T F h γ) :
    gammaReturnBox T F h γ star (gammaReturnClass T F h γ star I) =
      BoundingBoxReconstruction.curveBox T F h (Reconstruction.newComponent T F (intervalEnd T F h I.val).val) := by
  rw [gamma_return_box_physical]
  have he : (gammaReturnAffectedBijection T F h γ star).toFun (gammaReturnClass T F h γ star I) =
      Reconstruction.newComponent T F (intervalEnd T F h I.val).val := Subtype.ext (gamma_return_affected_representative T F h γ star I)
  rw [he]

theorem final_successor_start_cell (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (J : Interval T F h) :
    intervalStartCell T F h (currentSuccessor T F h (F.switchConfiguration T) J) = intervalEndCell T F h J := by
  unfold intervalStartCell intervalEndCell
  rw [current_successor_start_port]
  rfl

theorem final_predecessor_end_cell (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (J : Interval T F h) :
    intervalEndCell T F h (currentPredecessor T F h (F.switchConfiguration T) J) = intervalStartCell T F h J := by
  have he := final_successor_start_cell T F h (currentPredecessor T F h (F.switchConfiguration T) J)
  rw [current_right_inv] at he
  exact he.symm

theorem final_predecessor_native_class (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (J : Interval T F h) :
    currentIntervalOrbitClass T F h (F.switchConfiguration T) (currentPredecessor T F h (F.switchConfiguration T) J) =
      currentIntervalOrbitClass T F h (F.switchConfiguration T) J :=
  (currentIntervalOrbitClass_eq_iff T F h _ _ _).mpr ⟨1,0,current_right_inv T F h _ J⟩

noncomputable def fullTwoEndpointBoxOn (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (H : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) (xs : List (Interval T F h)) : OptionalBox :=
  unionList (xs.map (fun J => if currentIntervalOrbitClass T F h (F.switchConfiguration T) J = H
    then hull (intervalContributionBox T F h J) (point (intervalStartCell T F h J)) else empty))

theorem full_two_endpoint_box_exact (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (H : CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) (xs : List (Interval T F h)) (cover : ∀ J, J ∈ xs) :
    Exact (FullNativeSupport T F h H) (fullTwoEndpointBoxOn T F h H xs) := by
  have he : FullNativeSupport T F h H = (fun c => ∃ J, J ∈ xs ∧
      currentIntervalOrbitClass T F h (F.switchConfiguration T) J = H ∧
        (IntervalCellContribution T F h J c ∨ intervalStartCell T F h J = c)) := by
    funext c; apply propext
    constructor
    · rintro ⟨J,hj,hc⟩; exact ⟨J,cover J,hj,Or.inl hc⟩
    · rintro ⟨J,_,hj,hc | hc⟩
      · exact ⟨J,hj,hc⟩
      · exact ⟨currentPredecessor T F h (F.switchConfiguration T) J,
          (final_predecessor_native_class T F h J).trans hj,Or.inr ((final_predecessor_end_cell T F h J).trans hc)⟩
  rw [he]
  exact exact_family xs _ _ (fun J _ => BoundingBoxReconstruction.exact_restrict
    (exact_hull (interval_contribution_box_exact T F h J) (BoundingBoxReconstruction.exact_point _)) _)

theorem gamma_return_box_two_endpoints (O : GammaReturnOrbitClass T F h γ star) :
    gammaReturnBox T F h γ star O =
      fullTwoEndpointBoxOn T F h (gammaReturnToFinal T F h γ star O) (intervalLabels T F h) := by
  rw [gamma_return_box_full]
  exact exact_unique (full_final_box_exact T F h _) (full_two_endpoint_box_exact T F h _ _ (interval_labels_cover T F h))

end TurmiteLean.Phase3
