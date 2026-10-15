import TurmiteLean.Phase2.SwitchCompatibility
import TurmiteLean.ExchangedArcGeometry

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing

/-- A physical old visit uses the fixed geometric entry flag. -/
abbrev OldVisit (F : ExchangedCells) := EntryPort F

/-- Actual old internal arcs, with membership determined by their own cell. -/
abbrev OldArcInF (T : Configuration) (F : ExchangedCells) :=
  {a : T.Arc // F.Contains (T.arcCell a)}

/-- Internal-arc normalization: use the unique entry, without choosing an arc representative. -/
def normalizeOld (T : Configuration) (r : LatticeHalfEdge) : LatticeHalfEdge :=
  if TruchetOrientation.isEntry r = true then r else T.internal r

theorem normalize_old_entry (T : Configuration) (r : LatticeHalfEdge) :
    TruchetOrientation.isEntry (normalizeOld T r) = true := by
  cases he : TruchetOrientation.isEntry r <;>
    simp [normalizeOld, he, TruchetOrientation.internal_entry]

theorem normalize_old_internal (T : Configuration) (r : LatticeHalfEdge) :
    normalizeOld T (T.internal r) = normalizeOld T r := by
  cases he : TruchetOrientation.isEntry r <;>
    simp [normalizeOld, he, TruchetOrientation.internal_entry, Configuration.internal_involutive]

theorem normalize_old_cell (T : Configuration) (r : LatticeHalfEdge) :
    (normalizeOld T r).cell = r.cell := by
  unfold normalizeOld
  split <;> rfl

/-- Quotient lift is invariant under the old internal matching, not the segment matching. -/
def oldArcEntry (T : Configuration) : T.Arc → LatticeHalfEdge :=
  Quotient.lift (normalizeOld T) (by
    intro p q hpq
    rcases hpq with he | he
    · exact congrArg (normalizeOld T) he
    · subst q
      exact (normalize_old_internal T p).symm)

theorem old_arc_entry_flag (T : Configuration) (a : T.Arc) :
    TruchetOrientation.isEntry (oldArcEntry T a) = true := by
  induction a using Quotient.inductionOn with
  | h r => exact normalize_old_entry T r

theorem old_arc_entry_cell (T : Configuration) (a : T.Arc) :
    (oldArcEntry T a).cell = T.arcCell a := by
  induction a using Quotient.inductionOn with
  | h r => exact normalize_old_cell T r

theorem old_arc_entry_at_entry (T : Configuration) (r : LatticeHalfEdge)
    (entry : TruchetOrientation.isEntry r = true) : oldArcEntry T (T.arc r) = r := by
  change normalizeOld T r = r
  simp [normalizeOld, entry]

theorem old_arc_entry_realizes (T : Configuration) (a : T.Arc) :
    T.arc (oldArcEntry T a) = a := by
  induction a using Quotient.inductionOn with
  | h r =>
    change T.arc (normalizeOld T r) = T.arc r
    unfold normalizeOld
    split
    · rfl
    · exact T.internalMatching.edge_mate r

def oldVisitArc (T : Configuration) (F : ExchangedCells) (v : OldVisit F) : OldArcInF T F :=
  ⟨T.arc (F.global v.val), v.val.cell.property⟩

theorem old_visit_arc_cell (T : Configuration) (F : ExchangedCells) (v : OldVisit F) :
    T.arcCell (oldVisitArc T F v).val = v.val.cell.val := rfl

/-- Canonical inverse takes the unique geometric entry of the actual arc. -/
def oldArcVisit (T : Configuration) (F : ExchangedCells) (a : OldArcInF T F) : OldVisit F :=
  ⟨⟨⟨(oldArcEntry T a.val).cell, by rw [old_arc_entry_cell]; exact a.property⟩,
    (oldArcEntry T a.val).side⟩, by
    change TruchetOrientation.isEntry (oldArcEntry T a.val) = true
    exact old_arc_entry_flag T a.val⟩

theorem old_arc_visit_global (T : Configuration) (F : ExchangedCells) (a : OldArcInF T F) :
    F.global (oldArcVisit T F a).val = oldArcEntry T a.val := rfl

theorem old_arc_visit_cell (T : Configuration) (F : ExchangedCells) (a : OldArcInF T F) :
    (oldArcVisit T F a).val.cell.val = T.arcCell a.val := old_arc_entry_cell T a.val

/-- Injectivity uses actual arc equality and the physical entry/exit flip. -/
theorem old_visit_arc_injective (T : Configuration) (F : ExchangedCells)
    {v w : OldVisit F} (equal : oldVisitArc T F v = oldVisitArc T F w) : v = w := by
  have he : T.arc (F.global v.val) = T.arc (F.global w.val) := congrArg Subtype.val equal
  rcases (T.arc_eq_iff _ _).mp he with he | he
  · exact Subtype.ext (F.global_injective he)
  · have flip := TruchetOrientation.internal_entry T (F.global v.val)
    have hv : TruchetOrientation.isEntry (F.global v.val) = true := v.property
    have hw : TruchetOrientation.isEntry (F.global w.val) = true := w.property
    rw [he, hv, hw] at flip
    cases flip

theorem old_visit_arc_left_inv (T : Configuration) (F : ExchangedCells) (v : OldVisit F) :
    oldArcVisit T F (oldVisitArc T F v) = v := by
  apply Subtype.ext
  apply F.global_injective
  rw [old_arc_visit_global]
  exact old_arc_entry_at_entry T (F.global v.val) v.property

theorem old_visit_arc_right_inv (T : Configuration) (F : ExchangedCells) (a : OldArcInF T F) :
    oldVisitArc T F (oldArcVisit T F a) = a := by
  apply Subtype.ext
  change T.arc (F.global (oldArcVisit T F a).val) = a.val
  rw [old_arc_visit_global]
  exact old_arc_entry_realizes T a.val

def oldVisitArcBijection (T : Configuration) (F : ExchangedCells) :
    Bijection (OldVisit F) (OldArcInF T F) where
  toFun := oldVisitArc T F
  invFun := oldArcVisit T F
  left_inv := old_visit_arc_left_inv T F
  right_inv := old_visit_arc_right_inv T F

theorem opposite_old_visit_involutive (F : ExchangedCells) (v : OldVisit F) :
    oppositeEntry F (oppositeEntry F v) = v := by
  apply Subtype.ext
  exact congrArg (fun s => (⟨v.val.cell, s⟩ : F.Port)) (Side.opposite_involutive v.val.side)

/-- Transport the other entry at this cell to the actual other local arc. -/
def otherOldArc (T : Configuration) (F : ExchangedCells) (a : OldArcInF T F) : OldArcInF T F :=
  (oldVisitArcBijection T F).toFun
    (oppositeEntry F ((oldVisitArcBijection T F).invFun a))

theorem other_old_arc_at_visit (T : Configuration) (F : ExchangedCells) (v : OldVisit F) :
    otherOldArc T F (oldVisitArc T F v) = oldVisitArc T F (oppositeEntry F v) := by
  unfold otherOldArc
  change oldVisitArc T F (oppositeEntry F (oldArcVisit T F (oldVisitArc T F v))) = _
  rw [old_visit_arc_left_inv]

theorem other_old_arc_involutive (T : Configuration) (F : ExchangedCells) (a : OldArcInF T F) :
    otherOldArc T F (otherOldArc T F a) = a := by
  rw [← old_visit_arc_right_inv T F a, other_old_arc_at_visit,
    other_old_arc_at_visit, opposite_old_visit_involutive, old_visit_arc_right_inv]

theorem other_old_arc_distinct (T : Configuration) (F : ExchangedCells) (a : OldArcInF T F) :
    otherOldArc T F a ≠ a := by
  intro he
  have hv := congrArg (oldArcVisit T F) he
  change oldArcVisit T F (oldVisitArc T F (oppositeEntry F (oldArcVisit T F a))) = _ at hv
  rw [old_visit_arc_left_inv] at hv
  exact oppositeEntry_distinct F (oldArcVisit T F a) hv

theorem other_old_arc_same_cell (T : Configuration) (F : ExchangedCells) (a : OldArcInF T F) :
    T.arcCell (otherOldArc T F a).val = T.arcCell a.val := by
  change T.arcCell (oldVisitArc T F (oppositeEntry F (oldArcVisit T F a))).val = _
  rw [old_visit_arc_cell]
  exact old_arc_visit_cell T F a

/-- The physical two arcs of a cell exhaust its old F-arcs, without a finiteness assumption on T. -/
theorem old_arcs_at_visit (T : Configuration) (F : ExchangedCells) (v : OldVisit F)
    (a : OldArcInF T F) :
    T.arcCell a.val = v.val.cell.val ↔
      a = oldVisitArc T F v ∨ a = oldVisitArc T F (oppositeEntry F v) := by
  constructor
  · intro hc
    let w := oldArcVisit T F a
    have same : w.val.cell = v.val.cell := Subtype.ext ((old_arc_visit_cell T F a).trans hc)
    by_cases he : w = v
    · exact Or.inl ((old_visit_arc_right_inv T F a).symm.trans (congrArg (oldVisitArc T F) he))
    · have hop : w = oppositeEntry F v :=
        Subtype.ext (entry_other_opposite F v w same.symm (Ne.symm he))
      exact Or.inr ((old_visit_arc_right_inv T F a).symm.trans (congrArg (oldVisitArc T F) hop))
  · rintro (rfl | rfl) <;> rfl

theorem exactly_two_old_arcs (T : Configuration) (F : ExchangedCells) (x : F.CellIn) :
    ∃ a b : OldArcInF T F, a ≠ b ∧ T.arcCell a.val = x.val ∧
      T.arcCell b.val = x.val ∧
      ∀ c : OldArcInF T F, T.arcCell c.val = x.val ↔ c = a ∨ c = b := by
  let v := cellFirstEntry F x
  refine ⟨oldVisitArc T F v, otherOldArc T F (oldVisitArc T F v),
    Ne.symm (other_old_arc_distinct T F _), rfl, ?_, ?_⟩
  · exact other_old_arc_same_cell T F _
  · intro c
    rw [other_old_arc_at_visit]
    exact old_arcs_at_visit T F v c

theorem no_old_visit_of_empty (F : ExchangedCells) (empty : F.cells = []) (v : OldVisit F) : False := by
  have hit := v.val.cell.property
  simp [ExchangedCells.Contains, empty] at hit

theorem no_old_arc_of_empty (T : Configuration) (F : ExchangedCells)
    (empty : F.cells = []) (a : OldArcInF T F) : False := by
  have hit := a.property
  simp [ExchangedCells.Contains, empty] at hit

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)

noncomputable def incomingOld (v : OldVisit F) : Interval T F h := intervalOfEntry T F h v

/-- Defined by the old physical exit and the independent exit-start bijection. -/
noncomputable def outgoingOld (v : OldVisit F) : Interval T F h :=
  (intervalStartBijection T F h).invFun ((currentPairingBijection T F).toFun v)

noncomputable def oldStartVisit (J : Interval T F h) : OldVisit F :=
  (currentPairingBijection T F).invFun (intervalStart T F h J)

noncomputable def oldEndVisit (J : Interval T F h) : OldVisit F := intervalEnd T F h J

noncomputable def leftOldFlank (J : Interval T F h) : Interval T F h :=
  incomingOld T F h (oppositeEntry F (oldStartVisit T F h J))

noncomputable def rightOldFlank (J : Interval T F h) : Interval T F h :=
  outgoingOld T F h (oppositeEntry F (oldEndVisit T F h J))

theorem incoming_old_end (v : OldVisit F) : intervalEnd T F h (incomingOld T F h v) = v :=
  intervalEntry_of_entry T F h v

theorem outgoing_old_start (v : OldVisit F) :
    intervalStart T F h (outgoingOld T F h v) = (currentPairingBijection T F).toFun v :=
  (intervalStartBijection T F h).right_inv _

theorem outgoing_old_edge (v : OldVisit F) :
    (matching T F h).edge ((localMatching T F).mate v.val) = outgoingOld T F h v := by
  have he := interval_start_edge T F h (outgoingOld T F h v)
  rw [outgoing_old_start] at he
  exact he

theorem outgoing_old_start_visit (v : OldVisit F) :
    oldStartVisit T F h (outgoingOld T F h v) = v := by
  unfold oldStartVisit
  rw [outgoing_old_start]
  exact (currentPairingBijection T F).left_inv v

theorem outgoing_old_of_start (J : Interval T F h) :
    outgoingOld T F h (oldStartVisit T F h J) = J := by
  unfold outgoingOld oldStartVisit
  rw [(currentPairingBijection T F).right_inv]
  exact (intervalStartBijection T F h).left_inv J

theorem incoming_old_of_end (J : Interval T F h) : incomingOld T F h (oldEndVisit T F h J) = J :=
  intervalOfEntry_entry T F h J

theorem old_visit_flanks (v : OldVisit F) :
    currentSuccessor T F h T (incomingOld T F h v) = outgoingOld T F h v := by
  rw [current_successor_formula, incoming_old_end]
  exact outgoing_old_edge T F h v

theorem old_incoming_outgoing_orbit (v : OldVisit F) :
    CurrentIntervalOrbit T F h T (incomingOld T F h v) (outgoingOld T F h v) := by
  refine ⟨1, 0, ?_⟩
  exact old_visit_flanks T F h v

theorem old_incoming_outgoing_owner (v : OldVisit F) :
    currentIntervalOrbitClass T F h T (incomingOld T F h v) =
      currentIntervalOrbitClass T F h T (outgoingOld T F h v) :=
  (currentIntervalOrbitClass_eq_iff T F h T _ _).mpr (old_incoming_outgoing_orbit T F h v)

/-- Physical complementary tile pairing feeds the other old arc's independently defined exit. -/
theorem final_visit_routing (v : OldVisit F) :
    currentSuccessor T F h (F.switchConfiguration T) (incomingOld T F h v) =
      outgoingOld T F h (oppositeEntry F v) := by
  rw [current_successor_formula, final_local_matching, incoming_old_end, repairing_other_old_exit]
  exact outgoing_old_edge T F h (oppositeEntry F v)

theorem final_flanking_predecessor (J : Interval T F h) :
    currentSuccessor T F h (F.switchConfiguration T) (leftOldFlank T F h J) = J := by
  unfold leftOldFlank
  rw [final_visit_routing, opposite_old_visit_involutive, outgoing_old_of_start]

theorem final_flanking_successor (J : Interval T F h) :
    currentSuccessor T F h (F.switchConfiguration T) J = rightOldFlank T F h J := by
  calc
    currentSuccessor T F h (F.switchConfiguration T) J =
        currentSuccessor T F h (F.switchConfiguration T) (incomingOld T F h (oldEndVisit T F h J)) :=
      congrArg (currentSuccessor T F h (F.switchConfiguration T)) (incoming_old_of_end T F h J).symm
    _ = rightOldFlank T F h J := final_visit_routing T F h (oldEndVisit T F h J)

theorem final_flanking (J : Interval T F h) :
    currentSuccessor T F h (F.switchConfiguration T) (leftOldFlank T F h J) = J ∧
      currentSuccessor T F h (F.switchConfiguration T) J = rightOldFlank T F h J :=
  ⟨final_flanking_predecessor T F h J, final_flanking_successor T F h J⟩

end TurmiteLean.Phase3
