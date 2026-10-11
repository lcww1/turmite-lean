import TurmiteLean.LocalSurgery

namespace TurmiteLean.AffectedPartition
open SequentialRepairing ComponentCardinality Reconstruction TruchetOrientation

def Remaining (U : Configuration) (F : ExchangedCells) (x : Cell) :=
  {c : (singleton x).UnaffectedComponents U // F.Affected U c.val}

theorem singleton_affected_mono (U : Configuration) (F : ExchangedCells) (x : Cell) (hit : F.Contains x)
    (c : U.CurveComponent) (h : (singleton x).Affected U c) : F.Affected U c := by
  obtain ⟨p,hp⟩ := h
  refine ⟨⟨⟨x,hit⟩,p.side⟩,?_⟩
  have he : F.global ⟨⟨x,hit⟩,p.side⟩ = (singleton x).global p := by
    have hx := singleton_cell x p
    change (⟨x,p.side⟩ : LatticeHalfEdge) = ⟨p.cell.val,p.side⟩
    rw [hx]
  exact (congrArg U.curveComponent he).trans hp

noncomputable def partition (U : Configuration) (F : ExchangedCells) (x : Cell) (hit : F.Contains x) :
    Bijection (F.AffectedComponents U) ((singleton x).AffectedComponents U ⊕ Remaining U F x) := by
  classical
  exact {
    toFun := fun c => if h : (singleton x).Affected U c.val then .inl ⟨c.val,h⟩ else .inr ⟨⟨c.val,h⟩,c.property⟩
    invFun := fun a => match a with
      | .inl c => ⟨c.val,singleton_affected_mono U F x hit c.val c.property⟩
      | .inr c => ⟨c.val.val,c.property⟩
    left_inv := by
      intro c
      by_cases hc : (singleton x).Affected U c.val
      · simp only [dite_eq_left hc]; rfl
      · simp only [dite_eq_right hc]; rfl
    right_inv := by
      intro c
      cases c with
      | inl c => simp only [dite_eq_left c.property]; rfl
      | inr c =>
        have hn : ¬ (singleton x).Affected U c.val.val := c.val.property
        simp only [dite_eq_right hn]; rfl }

theorem remaining_finite (U : Configuration) (F : ExchangedCells) (x : Cell) : FinitePorts (Remaining U F x) :=
  finite_injection (affected_finite U F) (fun c => (⟨c.val.val,c.property⟩ : F.AffectedComponents U))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun c : F.AffectedComponents U => c.val) h)))

theorem remaining_preserved (U : Configuration) (F : ExchangedCells) (x : Cell)
    (c : (singleton x).UnaffectedComponents U) :
    F.Affected U c.val ↔ F.Affected (toggle U x) ((unaffectedBijection U (singleton x)).toFun c).val := by
  let r := curveRepresentative U c.val
  have hr : U.curveComponent r = c.val := curveRepresentative_spec U c.val
  have un : (singleton x).Unaffected U (U.curveComponent r) := hr ▸ c.property
  change F.Affected U c.val ↔ F.Affected (toggle U x) ((toggle U x).curveComponent r)
  constructor
  · rintro ⟨p,hp⟩
    have conn : U.CurveConnected r (F.global p) := Quotient.exact (hr.trans hp.symm)
    exact ⟨p,(Quotient.sound (s := (toggle U x).curveGraph.componentSetoid)
      (unaffected_old_path_new U (singleton x) r un conn)).symm⟩
  · rintro ⟨p,hp⟩
    have conn : (toggle U x).CurveConnected r (F.global p) := Quotient.exact hp.symm
    exact ⟨p,(Quotient.sound (s := U.curveGraph.componentSetoid)
      (unaffected_new_path_old U (singleton x) r un conn)).symm.trans hr⟩

noncomputable def remainingBijection (U : Configuration) (F : ExchangedCells) (x : Cell) :
    Bijection (Remaining U F x) (Remaining (toggle U x) F x) :=
  restrict (unaffectedBijection U (singleton x)) _ _ (remaining_preserved U F x)

noncomputable def remainingCount (U : Configuration) (F : ExchangedCells) (x : Cell) :=
  count (Remaining U F x) (remaining_finite U F x)

theorem count_partition (U : Configuration) (F : ExchangedCells) (x : Cell) (hit : F.Contains x) :
    affectedCount U F = affectedCount U (singleton x) + remainingCount U F x := by
  obtain ⟨e⟩ := sum_cardinality (affectedCount_spec U (singleton x)) (count_spec _ (remaining_finite U F x))
  exact affectedCount_eq U F ⟨(partition U F x hit).trans e⟩

theorem remaining_count_preserved (U : Configuration) (F : ExchangedCells) (x : Cell) :
    remainingCount U F x = remainingCount (toggle U x) F x :=
  count_bijection _ _ (remainingBijection U F x)

/-- Full-F count change, classified by actual opposite-side curve connectivity. -/
theorem local_surgery (T U : Configuration) (F : ExchangedCells) (h : SegmentExtraction.Terminates T F)
    (agree : AgreeOutside T U F) (x : Cell) (hit : F.Contains x) :
    (LocalSurgery.Split U x ∧ affectedCount (toggle U x) F = affectedCount U F + 1) ∨
    (LocalSurgery.Join U x ∧ affectedCount (toggle U x) F + 1 = affectedCount U F) := by
  have old := count_partition U F x hit
  have new := count_partition (toggle U x) F x hit
  have same := remaining_count_preserved U F x
  rcases LocalSurgery.singleton_surgery U x (singleton_termination T U F h agree x hit) with
    ⟨split,one,two⟩ | ⟨join,two,one⟩
  · exact Or.inl ⟨split,by omega⟩
  · exact Or.inr ⟨join,by omega⟩

theorem split_iff_count_increases (T U : Configuration) (F : ExchangedCells) (h : SegmentExtraction.Terminates T F)
    (agree : AgreeOutside T U F) (x : Cell) (hit : F.Contains x) :
    LocalSurgery.Split U x ↔ affectedCount (toggle U x) F = affectedCount U F + 1 := by
  rcases local_surgery T U F h agree x hit with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨fun _ => b,fun _ => a⟩
  · exact ⟨fun ha => False.elim (a ha),fun hb => False.elim (by omega)⟩
theorem join_iff_count_decreases (T U : Configuration) (F : ExchangedCells) (h : SegmentExtraction.Terminates T F)
    (agree : AgreeOutside T U F) (x : Cell) (hit : F.Contains x) :
    LocalSurgery.Join U x ↔ affectedCount (toggle U x) F + 1 = affectedCount U F := by
  rcases local_surgery T U F h agree x hit with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨fun ha => False.elim (ha a),fun hb => False.elim (by omega)⟩
  · exact ⟨fun _ => b,fun _ => a⟩
theorem no_neutral (T U : Configuration) (F : ExchangedCells) (h : SegmentExtraction.Terminates T F)
    (agree : AgreeOutside T U F) (x : Cell) (hit : F.Contains x) :
    affectedCount (toggle U x) F ≠ affectedCount U F := by
  rcases local_surgery T U F h agree x hit with ⟨_,b⟩ | ⟨_,b⟩ <;> omega
end TurmiteLean.AffectedPartition
