import TurmiteLean.AffectedPartition

namespace TurmiteLean.JoinSplitIdentity
open SequentialRepairing ComponentCardinality LocalSurgery AffectedPartition SegmentExtraction

/-- The event is defined by actual curve connectivity, before counting changes. -/
def splitAt (T : Configuration) {F : ExchangedCells} (order : Order F) (k : Nat) : Prop :=
  ∃ hk : k < order.cells.length, Split (stage T order k) order.cells[k]
def joinAt (T : Configuration) {F : ExchangedCells} (order : Order F) (k : Nat) : Prop :=
  ∃ hk : k < order.cells.length, Join (stage T order k) order.cells[k]

noncomputable def splitCountAt (T : Configuration) {F : ExchangedCells} (order : Order F) : Nat → Nat
  | 0 => 0
  | k+1 => splitCountAt T order k + @ite Nat (splitAt T order k) (Classical.propDecidable _) 1 0
noncomputable def joinCountAt (T : Configuration) {F : ExchangedCells} (order : Order F) : Nat → Nat
  | 0 => 0
  | k+1 => joinCountAt T order k + @ite Nat (joinAt T order k) (Classical.propDecidable _) 1 0
noncomputable def joinCount (T : Configuration) {F : ExchangedCells} (order : Order F) := joinCountAt T order order.cells.length
noncomputable def splitCount (T : Configuration) {F : ExchangedCells} (order : Order F) := splitCountAt T order order.cells.length
noncomputable def stageCount (T : Configuration) {F : ExchangedCells} (order : Order F) (k : Nat) := affectedCount (stage T order k) F
noncomputable def initialCount (T : Configuration) (F : ExchangedCells) := affectedCount T F
noncomputable def finalCount (T : Configuration) (F : ExchangedCells) := affectedCount (F.switchConfiguration T) F

theorem event_cases (T : Configuration) {F : ExchangedCells} (order : Order F) (k : Nat) (hk : k < order.cells.length) :
    (splitAt T order k ∧ ¬ joinAt T order k) ∨ (joinAt T order k ∧ ¬ splitAt T order k) := by
  classical
  by_cases hs : Split (stage T order k) order.cells[k]
  · exact Or.inl ⟨⟨hk,hs⟩,fun ⟨_,hj⟩ => hj hs⟩
  · exact Or.inr ⟨⟨hk,hs⟩,fun ⟨_,hs'⟩ => hs hs'⟩

theorem stage_local_surgery (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (order : Order F) (i : Fin order.cells.length) :
    (splitAt T order i.val ∧ stageCount T order (i.val+1) = stageCount T order i.val + 1) ∨
    (joinAt T order i.val ∧ stageCount T order (i.val+1) + 1 = stageCount T order i.val) := by
  have surgery := local_surgery T (stage T order i.val) F h (stage_agrees T order i.val)
    order.cells[i.val] (stage_next_in_F order i)
  unfold stageCount; rw [stage_step]
  rcases surgery with ⟨hs,hc⟩ | ⟨hj,hc⟩
  · exact Or.inl ⟨⟨i.isLt,hs⟩,hc⟩
  · exact Or.inr ⟨⟨i.isLt,hj⟩,hc⟩

theorem splitAt_iff_count_increases (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (order : Order F) (i : Fin order.cells.length) :
    splitAt T order i.val ↔ stageCount T order (i.val+1) = stageCount T order i.val + 1 := by
  have eq := split_iff_count_increases T (stage T order i.val) F h (stage_agrees T order i.val)
    order.cells[i.val] (stage_next_in_F order i)
  rw [← stage_step T order i] at eq
  exact ⟨fun ⟨_,hs⟩ => eq.mp hs,fun hc => ⟨i.isLt,eq.mpr hc⟩⟩
theorem joinAt_iff_count_decreases (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (order : Order F) (i : Fin order.cells.length) :
    joinAt T order i.val ↔ stageCount T order (i.val+1) + 1 = stageCount T order i.val := by
  have eq := join_iff_count_decreases T (stage T order i.val) F h (stage_agrees T order i.val)
    order.cells[i.val] (stage_next_in_F order i)
  rw [← stage_step T order i] at eq
  exact ⟨fun ⟨_,hj⟩ => eq.mp hj,fun hc => ⟨i.isLt,eq.mpr hc⟩⟩

/-- Natural-number ledger; no truncated subtraction appears. -/
theorem prefix_identity (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (order : Order F) (k : Nat) (hk : k ≤ order.cells.length) :
    stageCount T order k + joinCountAt T order k = initialCount T F + splitCountAt T order k := by
  classical
  induction k with
  | zero => simp [stageCount,initialCount,joinCountAt,splitCountAt]
  | succ k ih =>
    have ih := ih (by omega)
    have bound : k < order.cells.length := by omega
    have events := event_cases T order k bound
    have surgery := stage_local_surgery T F h order ⟨k,bound⟩
    change (splitAt T order k ∧ stageCount T order (k+1) = stageCount T order k + 1) ∨
      (joinAt T order k ∧ stageCount T order (k+1) + 1 = stageCount T order k) at surgery
    simp only [joinCountAt,splitCountAt]
    rcases events with ⟨split,nojoin⟩ | ⟨join,nosplit⟩
    · simp only [ite_eq_left split,ite_eq_right nojoin]
      rcases surgery with ⟨_,hc⟩ | ⟨hj,_⟩
      · omega
      · exact False.elim (nojoin hj)
    · simp only [ite_eq_left join,ite_eq_right nosplit]
      rcases surgery with ⟨hs,_⟩ | ⟨_,hc⟩
      · exact False.elim (nosplit hs)
      · omega

theorem prefix_event_total (T : Configuration) {F : ExchangedCells} (order : Order F) (k : Nat)
    (hk : k ≤ order.cells.length) : joinCountAt T order k + splitCountAt T order k = k := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih := ih (by omega)
    rcases event_cases T order k (by omega) with ⟨hs,hj⟩ | ⟨hj,hs⟩
    · simp only [joinCountAt,splitCountAt,ite_eq_left hs,ite_eq_right hj]; omega
    · simp only [joinCountAt,splitCountAt,ite_eq_left hj,ite_eq_right hs]; omega

theorem endpoint_identity_nat (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (order : Order F) :
    finalCount T F + joinCount T order = initialCount T F + splitCount T order := by
  have eq := prefix_identity T F h order order.cells.length (Nat.le_refl _)
  simpa only [stageCount,stage_final,finalCount,joinCount,splitCount] using eq

theorem endpoint_identity_int (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (order : Order F) :
    (joinCount T order : Int) - (splitCount T order : Int) = (initialCount T F : Int) - (finalCount T F : Int) := by
  have := endpoint_identity_nat T F h order
  omega

theorem stage_endpoint_ledger (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (order : Order F) :
    stageCount T order order.cells.length + joinCount T order = stageCount T order 0 + splitCount T order := by
  simpa [stageCount,joinCount,splitCount,initialCount] using prefix_identity T F h order order.cells.length (Nat.le_refl _)

theorem event_total (T : Configuration) {F : ExchangedCells} (order : Order F) :
    joinCount T order + splitCount T order = order.cells.length := prefix_event_total T order _ (Nat.le_refl _)
theorem order_length {F : ExchangedCells} (order : Order F) : order.cells.length = F.cells.length := by
  have a := order.nodup.length_le_of_subset (l₂ := F.cells) (fun c hc => (order.covers c).mp hc)
  have b := F.nodup.length_le_of_subset (l₂ := order.cells) (fun c hc => (order.covers c).mpr hc)
  omega

theorem endpoint_counts_order_independent (T : Configuration) {F : ExchangedCells} (a b : Order F) :
    stageCount T a 0 = stageCount T b 0 ∧ stageCount T a a.cells.length = stageCount T b b.cells.length := by
  simp [stageCount]
theorem difference_order_independent (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (a b : Order F) :
    (joinCount T a : Int) - (splitCount T a : Int) = (joinCount T b : Int) - (splitCount T b : Int) := by
  rw [endpoint_identity_int T F h a,endpoint_identity_int T F h b]

/-- Stronger assertion proved separately using both the ledger and J+splitCount=|F|. -/
theorem individual_counts_order_independent (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (a b : Order F) :
    joinCount T a = joinCount T b ∧ splitCount T a = splitCount T b := by
  have ha := endpoint_identity_nat T F h a; have hb := endpoint_identity_nat T F h b
  have ta := event_total T a; have tb := event_total T b
  have la := order_length a; have lb := order_length b
  omega

theorem stage_skeleton_count (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (order : Order F) (k : Nat) :
    HasCardinality (stageSkeleton T F h order k).Component (stageCount T order k) := by
  obtain ⟨e⟩ := affectedCount_spec (stage T order k) F
  exact ⟨(stageBijection T F h order k).trans e⟩

theorem empty_affected_count (U : Configuration) (F : ExchangedCells) (empty : F.cells = []) : affectedCount U F = 0 := by
  apply affectedCount_eq
  have impossible (c : F.AffectedComponents U) : False := by
    obtain ⟨p,_⟩ := c.property
    have hp := p.cell.property
    simp [ExchangedCells.Contains,empty] at hp
  exact ⟨⟨fun c => False.elim (impossible c),fun i => False.elim (by have := i.isLt; omega),
    fun c => False.elim (impossible c),fun i => False.elim (by have := i.isLt; omega)⟩⟩
theorem empty_events (T : Configuration) {F : ExchangedCells} (order : Order F) (empty : F.cells = []) :
    joinCount T order = 0 ∧ splitCount T order = 0 := by
  have len : order.cells.length = 0 := by rw [order_length,empty]; rfl
  simp [joinCount,splitCount,len,joinCountAt,splitCountAt]
end TurmiteLean.JoinSplitIdentity
