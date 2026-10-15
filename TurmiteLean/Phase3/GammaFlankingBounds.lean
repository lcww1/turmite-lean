import TurmiteLean.Phase3.GammaReturnBoundingBox
import TurmiteLean.Phase3.LocalIncidence

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing BoundingBox

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)

/-- Raw material of the three actual consecutive labels and J's two attachment cells. -/
def FlankingSupport (J : Interval T F h) (c : Cell) : Prop :=
  IntervalSupport T F h (leftOldFlank T F h J) c ∨
  IntervalSupport T F h J c ∨ IntervalSupport T F h (rightOldFlank T F h J) c ∨
  intervalStartCell T F h J = c ∨ intervalEndCell T F h J = c

noncomputable def flankingBox (J : Interval T F h) : OptionalBox :=
  hull (intervalBox T F h (leftOldFlank T F h J))
    (hull (intervalBox T F h J) (hull (intervalBox T F h (rightOldFlank T F h J))
      (hull (point (intervalStartCell T F h J)) (point (intervalEndCell T F h J)))))

theorem flanking_box_exact (J : Interval T F h) : Exact (FlankingSupport T F h J) (flankingBox T F h J) :=
  exact_hull (interval_box_exact T F h _) (exact_hull (interval_box_exact T F h _)
    (exact_hull (interval_box_exact T F h _) (exact_hull
      (BoundingBoxReconstruction.exact_point _) (BoundingBoxReconstruction.exact_point _))))

theorem left_flank_end_cell (J : Interval T F h) :
    intervalEndCell T F h (leftOldFlank T F h J) = intervalStartCell T F h J := by
  have he := final_successor_start_cell T F h (leftOldFlank T F h J)
  rw [final_flanking_predecessor] at he
  exact he.symm

theorem left_flank_native_class (J : Interval T F h) :
    currentIntervalOrbitClass T F h (F.switchConfiguration T) (leftOldFlank T F h J) =
      currentIntervalOrbitClass T F h (F.switchConfiguration T) J :=
  (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mpr ⟨1,0,final_flanking_predecessor T F h J⟩

theorem right_flank_native_class (J : Interval T F h) :
    currentIntervalOrbitClass T F h (F.switchConfiguration T) (rightOldFlank T F h J) =
      currentIntervalOrbitClass T F h (F.switchConfiguration T) J :=
  (currentIntervalOrbitClass_eq_iff _ _ _ _ _ _).mpr ⟨0,1,(final_flanking_successor T F h J).symm⟩

theorem full_final_flanking_support (H : CurrentIntervalOrbitClass T F h (F.switchConfiguration T))
    (J : Interval T F h) (member : currentIntervalOrbitClass T F h (F.switchConfiguration T) J = H)
    (c : Cell) (hc : FlankingSupport T F h J c) : FullNativeSupport T F h H c := by
  rcases hc with hl | hj | hr | hs | he
  · exact ⟨_,(left_flank_native_class T F h J).trans member,Or.inl hl⟩
  · exact ⟨J,member,Or.inl hj⟩
  · exact ⟨_,(right_flank_native_class T F h J).trans member,Or.inl hr⟩
  · exact ⟨_,(left_flank_native_class T F h J).trans member,Or.inr ((left_flank_end_cell T F h J).trans hs)⟩
  · exact ⟨J,member,Or.inr he⟩

theorem full_final_flanking_box (H : CurrentIntervalOrbitClass T F h (F.switchConfiguration T))
    (J : Interval T F h) (member : currentIntervalOrbitClass T F h (F.switchConfiguration T) J = H) :
    Below (flankingBox T F h J) (fullFinalBox T F h H) :=
  (flanking_box_exact T F h J).2 _ (fun c hc => (full_final_box_exact T F h H).1 c
    (full_final_flanking_support T F h H J member c hc))

theorem flanking_box_nonempty (J : Interval T F h) : flankingBox T F h J ≠ empty := by
  intro he
  have bound := (flanking_box_exact T F h J).1 (intervalEndCell T F h J)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rw [he] at bound
  exact bound

variable (γ : MarkedOldOrbit T F h) (star : Star T F h γ)

theorem gamma_return_flanking_support (O : GammaReturnOrbitClass T F h γ star) (J : Interval T F h)
    (member : currentIntervalOrbitClass T F h (F.switchConfiguration T) J = gammaReturnToFinal T F h γ star O)
    (c : Cell) (hc : FlankingSupport T F h J c) : GammaReturnSupport T F h γ star O c :=
  (gamma_return_support_iff_full T F h γ star O c).mpr (full_final_flanking_support T F h _ J member c hc)

theorem gamma_return_flanking_box (O : GammaReturnOrbitClass T F h γ star) (J : Interval T F h)
    (member : currentIntervalOrbitClass T F h (F.switchConfiguration T) J = gammaReturnToFinal T F h γ star O) :
    Below (flankingBox T F h J) (gammaReturnBox T F h γ star O) := by
  rw [gamma_return_box_full]
  exact full_final_flanking_box T F h _ J member

end TurmiteLean.Phase3
