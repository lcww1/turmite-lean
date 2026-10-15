import TurmiteLean.Phase3.InteractionBlocks

namespace TurmiteLean.Phase3
open Phase2 SegmentExtraction SequentialRepairing

/-- The marking is an actual old native orbit, with no origin or dynamical selector. -/
abbrev MarkedOldOrbit (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :=
  CurrentIntervalOrbitClass T F h T

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)

def ownerOld (J : Interval T F h) : MarkedOldOrbit T F h := currentIntervalOrbitClass T F h T J

noncomputable def ownerOldVisit (v : OldVisit F) : MarkedOldOrbit T F h :=
  ownerOld T F h (incomingOld T F h v)

noncomputable def ownerOldArc (a : OldArcInF T F) : MarkedOldOrbit T F h :=
  ownerOldVisit T F h ((oldVisitArcBijection T F).invFun a)

theorem owner_old_arc_at_visit (v : OldVisit F) :
    ownerOldArc T F h (oldVisitArc T F v) = ownerOldVisit T F h v := by
  change ownerOldVisit T F h (oldArcVisit T F (oldVisitArc T F v)) = _
  rw [old_visit_arc_left_inv]

/-- The quotient owner identifies the actual old physical curve of this arc. -/
theorem old_arc_owner_physical (a : OldArcInF T F) :
    ((currentIntervalOrbitReconstructionBijection T F h T (fun _ _ => rfl)).toFun
      (ownerOldArc T F h a)).val = T.arcCurve a.val := by
  change ((currentIntervalOrbitReconstructionBijection T F h T (fun _ _ => rfl)).toFun
    (currentIntervalOrbitClass T F h T (incomingOld T F h (oldArcVisit T F a)))).val = _
  rw [current_reconstruction_class T F h T (fun _ _ => rfl) (incomingOld T F h (oldArcVisit T F a)),
    incoming_old_end, old_arc_visit_global]
  exact congrArg (T.arcCurve) (old_arc_entry_realizes T a.val)

theorem owner_old_successor (J : Interval T F h) :
    ownerOld T F h (currentSuccessor T F h T J) = ownerOld T F h J :=
  (currentIntervalOrbitClass_eq_iff T F h T _ _).mpr ⟨0,1,rfl⟩

theorem owner_old_predecessor (J : Interval T F h) :
    ownerOld T F h (currentPredecessor T F h T J) = ownerOld T F h J := by
  have he := owner_old_successor T F h (currentPredecessor T F h T J)
  rw [current_right_inv] at he
  exact he.symm

theorem owner_old_power (n : Nat) (J : Interval T F h) :
    ownerOld T F h (currentIntervalPower T F h T n J) = ownerOld T F h J := by
  induction n with
  | zero => rfl
  | succ n ih => rw [current_interval_power_succ, owner_old_successor, ih]

theorem owner_old_outgoing (v : OldVisit F) :
    ownerOld T F h (outgoingOld T F h v) = ownerOldVisit T F h v :=
  (old_incoming_outgoing_owner T F h v).symm

theorem owner_old_end_visit (J : Interval T F h) :
    ownerOldVisit T F h (oldEndVisit T F h J) = ownerOld T F h J := by
  change ownerOld T F h (incomingOld T F h (oldEndVisit T F h J)) = _
  rw [incoming_old_of_end]

theorem owner_old_start_visit (J : Interval T F h) :
    ownerOldVisit T F h (oldStartVisit T F h J) = ownerOld T F h J := by
  rw [← owner_old_outgoing, outgoing_old_of_start]

variable (γ : MarkedOldOrbit T F h)

/-- Coverage concerns the two old entry arcs at each physical F-cell. -/
def Star : Prop := ∀ x : F.CellIn,
  ownerOld T F h (siteInterval T F h x false) = γ ∨
  ownerOld T F h (siteInterval T F h x true) = γ

def SelfPredicate (x : F.CellIn) : Prop :=
  ownerOld T F h (siteInterval T F h x false) = γ ∧
  ownerOld T F h (siteInterval T F h x true) = γ

def SinglePredicate (x : F.CellIn) : Prop :=
  (ownerOld T F h (siteInterval T F h x false) = γ ∧
    ownerOld T F h (siteInterval T F h x true) ≠ γ) ∨
  (ownerOld T F h (siteInterval T F h x true) = γ ∧
    ownerOld T F h (siteInterval T F h x false) ≠ γ)

abbrev SelfSite := {x : F.CellIn // SelfPredicate T F h γ x}
abbrev SingleSite := {x : F.CellIn // SinglePredicate T F h γ x}

theorem owner_old_site_first (x : F.CellIn) :
    ownerOld T F h (siteInterval T F h x false) = ownerOldVisit T F h (cellFirstEntry F x) := rfl

theorem owner_old_site_second (x : F.CellIn) :
    ownerOld T F h (siteInterval T F h x true) = ownerOldVisit T F h (cellSecondEntry F x) := rfl

theorem star_iff_arc_coverage : Star T F h γ ↔
    ∀ x : F.CellIn, ∃ a : OldArcInF T F, T.arcCell a.val = x.val ∧ ownerOldArc T F h a = γ := by
  constructor
  · intro hs x
    rcases hs x with hf | hz
    · exact ⟨oldVisitArc T F (cellFirstEntry F x), rfl,
        (owner_old_arc_at_visit T F h _).trans hf⟩
    · exact ⟨oldVisitArc T F (cellSecondEntry F x), rfl,
        (owner_old_arc_at_visit T F h _).trans hz⟩
  · intro hs x
    obtain ⟨a,hc,ha⟩ := hs x
    rcases (old_arcs_at_visit T F (cellFirstEntry F x) a).mp hc with he | he
    · subst a
      exact Or.inl ((owner_old_arc_at_visit T F h _).symm.trans ha)
    · subst a
      exact Or.inr ((owner_old_arc_at_visit T F h _).symm.trans ha)

theorem self_not_single (x : F.CellIn) :
    SelfPredicate T F h γ x → ¬ SinglePredicate T F h γ x := by
  rintro ⟨hf,hz⟩ (⟨_,hn⟩ | ⟨_,hn⟩)
  · exact hn hz
  · exact hn hf

theorem star_site_classification (star : Star T F h γ) (x : F.CellIn) :
    (SelfPredicate T F h γ x ∨ SinglePredicate T F h γ x) ∧
      ¬ (SelfPredicate T F h γ x ∧ SinglePredicate T F h γ x) := by
  classical
  refine ⟨?_, fun hs => self_not_single T F h γ x hs.1 hs.2⟩
  rcases star x with hf | hz
  · by_cases he : ownerOld T F h (siteInterval T F h x true) = γ
    · exact Or.inl ⟨hf,he⟩
    · exact Or.inr (Or.inl ⟨hf,he⟩)
  · by_cases he : ownerOld T F h (siteInterval T F h x false) = γ
    · exact Or.inl ⟨he,hz⟩
    · exact Or.inr (Or.inr ⟨hz,he⟩)

theorem single_iff_not_self (star : Star T F h γ) (x : F.CellIn) :
    SinglePredicate T F h γ x ↔ ¬ SelfPredicate T F h γ x := by
  constructor
  · exact fun hs hd => self_not_single T F h γ x hd hs
  · intro hn
    exact ((star_site_classification T F h γ star x).1).resolve_left hn

theorem no_marked_old_orbit_of_empty (γ : MarkedOldOrbit T F h) (empty : F.cells = []) : False :=
  no_current_native_orbit_of_empty T F h T empty γ

/-- The unique γ entry of a Single site; quotient equality is decided classically. -/
noncomputable def gammaVisit (x : SingleSite T F h γ) : OldVisit F := by
  classical
  exact if ownerOld T F h (siteInterval T F h x.val false) = γ
    then cellFirstEntry F x.val else cellSecondEntry F x.val

noncomputable def companionVisit (x : SingleSite T F h γ) : OldVisit F :=
  oppositeEntry F (gammaVisit T F h γ x)

theorem gamma_visit_cell (x : SingleSite T F h γ) :
    (gammaVisit T F h γ x).val.cell.val = x.val.val := by
  classical
  unfold gammaVisit
  split <;> rfl

theorem companion_visit_cell (x : SingleSite T F h γ) :
    (companionVisit T F h γ x).val.cell.val = x.val.val := gamma_visit_cell T F h γ x

theorem gamma_visit_owner (x : SingleSite T F h γ) :
    ownerOldVisit T F h (gammaVisit T F h γ x) = γ := by
  classical
  rcases x.property with hx | hx
  · simp only [gammaVisit, hx.1, ite_true]
    exact hx.1
  · simp only [gammaVisit, hx.2, ite_false]
    exact hx.1

theorem companion_visit_owner_ne (x : SingleSite T F h γ) :
    ownerOldVisit T F h (companionVisit T F h γ x) ≠ γ := by
  classical
  rcases x.property with hx | hx
  · simp only [companionVisit, gammaVisit, hx.1, ite_true]
    exact hx.2
  · simp only [companionVisit, gammaVisit, hx.2, ite_false]
    change ownerOldVisit T F h (oppositeEntry F (oppositeEntry F (cellFirstEntry F x.val))) ≠ γ
    rw [opposite_old_visit_involutive]
    exact hx.2

theorem single_visits_distinct (x : SingleSite T F h γ) :
    gammaVisit T F h γ x ≠ companionVisit T F h γ x :=
  Ne.symm (oppositeEntry_distinct F _)

theorem single_arcs_distinct (x : SingleSite T F h γ) :
    oldVisitArc T F (gammaVisit T F h γ x) ≠ oldVisitArc T F (companionVisit T F h γ x) :=
  fun he => single_visits_distinct T F h γ x (old_visit_arc_injective T F he)

theorem companion_visit_opposite (x : SingleSite T F h γ) :
    oppositeEntry F (companionVisit T F h γ x) = gammaVisit T F h γ x :=
  opposite_old_visit_involutive F _

theorem single_visits_exhaust (x : SingleSite T F h γ) (v : OldVisit F)
    (cell : v.val.cell.val = x.val.val) :
    v = gammaVisit T F h γ x ∨ v = companionVisit T F h γ x := by
  classical
  by_cases he : v = gammaVisit T F h γ x
  · exact Or.inl he
  · exact Or.inr (Subtype.ext (entry_other_opposite F _ v
      (Subtype.ext ((gamma_visit_cell T F h γ x).trans cell.symm)) (Ne.symm he)))

theorem gamma_visit_unique (x : SingleSite T F h γ) (v : OldVisit F)
    (cell : v.val.cell.val = x.val.val) (owner : ownerOldVisit T F h v = γ) :
    v = gammaVisit T F h γ x := by
  rcases single_visits_exhaust T F h γ x v cell with he | he
  · exact he
  · exact False.elim (companion_visit_owner_ne T F h γ x (he ▸ owner))

theorem non_gamma_visit_unique (x : SingleSite T F h γ) (v : OldVisit F)
    (cell : v.val.cell.val = x.val.val) (owner : ownerOldVisit T F h v ≠ γ) :
    v = companionVisit T F h γ x := by
  rcases single_visits_exhaust T F h γ x v cell with he | he
  · rw [he] at owner
    exact False.elim (owner (gamma_visit_owner T F h γ x))
  · exact he

end TurmiteLean.Phase3
