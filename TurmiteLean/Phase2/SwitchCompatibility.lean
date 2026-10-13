import TurmiteLean.Phase2.CurrentPermutation
import TurmiteLean.JoinSplitIdentity

namespace TurmiteLean.Phase2
open SegmentExtraction SequentialRepairing

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (U : Configuration)

/-- Iterates are defined from the interval successor itself, independently of curves. -/
noncomputable def currentIntervalPower : Nat → Interval T F h → Interval T F h
  | 0, I => I
  | n + 1, I => currentSuccessor T F h U (currentIntervalPower n I)

theorem current_interval_power_zero (I : Interval T F h) : currentIntervalPower T F h U 0 I = I := rfl

theorem current_interval_power_succ (n : Nat) (I : Interval T F h) :
    currentIntervalPower T F h U (n + 1) I = currentSuccessor T F h U (currentIntervalPower T F h U n I) := rfl

theorem current_interval_power_add (m n : Nat) (I : Interval T F h) :
    currentIntervalPower T F h U (m + n) I = currentIntervalPower T F h U m (currentIntervalPower T F h U n I) := by
  induction m with
  | zero => simp [currentIntervalPower]
  | succ m ih =>
    simpa [Nat.succ_add, currentIntervalPower] using congrArg (currentSuccessor T F h U) ih

theorem current_interval_power_end (n : Nat) (I : Interval T F h) :
    (intervalEnd T F h (currentIntervalPower T F h U n I)).val =
      (fixedSkeleton T F h U).power n (intervalEnd T F h I).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      (intervalEnd T F h (currentIntervalPower T F h U (n+1) I)).val =
          (fixedSkeleton T F h U).Q
            (intervalEnd T F h (currentIntervalPower T F h U n I)).val :=
        congrArg Subtype.val (current_successor_end T F h U _)
      _ = (fixedSkeleton T F h U).Q
          ((fixedSkeleton T F h U).power n (intervalEnd T F h I).val) :=
        congrArg (fixedSkeleton T F h U).Q ih
      _ = (fixedSkeleton T F h U).power (n+1) (intervalEnd T F h I).val := rfl

/-- Native common-forward-iterate relation; it does not mention connectivity. -/
def CurrentIntervalOrbit (I J : Interval T F h) : Prop :=
  ∃ m n, currentIntervalPower T F h U m I = currentIntervalPower T F h U n J

theorem current_interval_orbit_refl (I : Interval T F h) : CurrentIntervalOrbit T F h U I I := ⟨0, 0, rfl⟩

theorem current_interval_orbit_symm {I J : Interval T F h} :
    CurrentIntervalOrbit T F h U I J → CurrentIntervalOrbit T F h U J I := by
  rintro ⟨m, n, he⟩
  exact ⟨n, m, he.symm⟩

theorem current_interval_orbit_trans {I J K : Interval T F h} :
    CurrentIntervalOrbit T F h U I J → CurrentIntervalOrbit T F h U J K → CurrentIntervalOrbit T F h U I K := by
  rintro ⟨m, n, he⟩ ⟨k, l, hf⟩
  refine ⟨k+m, n+l, ?_⟩
  calc
    currentIntervalPower T F h U (k+m) I = currentIntervalPower T F h U k (currentIntervalPower T F h U m I) :=
      current_interval_power_add T F h U _ _ _
    _ = currentIntervalPower T F h U k (currentIntervalPower T F h U n J) := congrArg (currentIntervalPower T F h U k) he
    _ = currentIntervalPower T F h U n (currentIntervalPower T F h U k J) := by
      rw [← current_interval_power_add, ← current_interval_power_add, Nat.add_comm k n]
    _ = currentIntervalPower T F h U n (currentIntervalPower T F h U l K) := congrArg (currentIntervalPower T F h U n) hf
    _ = currentIntervalPower T F h U (n+l) K := (current_interval_power_add T F h U _ _ _).symm

def currentIntervalOrbitSetoid : Setoid (Interval T F h) where
  r := CurrentIntervalOrbit T F h U
  iseqv := ⟨current_interval_orbit_refl T F h U, current_interval_orbit_symm T F h U, current_interval_orbit_trans T F h U⟩

def CurrentIntervalOrbitClass := Quotient (currentIntervalOrbitSetoid T F h U)
def currentIntervalOrbitClass (I : Interval T F h) : CurrentIntervalOrbitClass T F h U := Quotient.mk _ I

theorem currentIntervalOrbitClass_eq_iff (I J : Interval T F h) :
    currentIntervalOrbitClass T F h U I = currentIntervalOrbitClass T F h U J ↔ CurrentIntervalOrbit T F h U I J :=
  ⟨Quotient.exact, fun he => Quotient.sound (s := currentIntervalOrbitSetoid T F h U) he⟩


/-- The two geometric matching flips cancel in Q = S after R. -/
theorem current_product_entryFlag (p : F.Port) :
    entryFlag F ((fixedSkeleton T F h U).Q p) = entryFlag F p := by
  change entryFlag F ((matching T F h).mate
    ((localMatching U F).mate p)) = _
  rw [segment_flip, old_pairing_flip, Bool.not_not]

theorem current_power_entryFlag (n : Nat) (p : F.Port) :
    entryFlag F ((fixedSkeleton T F h U).power n p) = entryFlag F p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [AlternatingGraph.power_succ, current_product_entryFlag, ih]

theorem current_port_orbit_preserves_entryFlag {p q : F.Port}
    (orbit : (fixedSkeleton T F h U).Orbit p q) : entryFlag F p = entryFlag F q := by
  obtain ⟨m, n, he⟩ := orbit
  exact (current_power_entryFlag T F h U m p).symm.trans
    ((congrArg (entryFlag F) he).trans (current_power_entryFlag T F h U n q))

theorem current_no_exit_entry_orbit (p q : EntryPort F) :
    ¬ (fixedSkeleton T F h U).Orbit ((matching T F h).mate p.val) q.val := by
  intro ho
  have flags := current_port_orbit_preserves_entryFlag T F h U ho
  rw [segment_flip, show entryFlag F p.val = true from p.property,
    show entryFlag F q.val = true from q.property] at flags
  cases flags

/-- Connectivity has only its entry-orbit alternative when both ports are entries. -/
theorem current_entry_orbit_iff_connected (p q : EntryPort F) :
    (fixedSkeleton T F h U).Orbit p.val q.val ↔
      (fixedSkeleton T F h U).Connected p.val q.val := by
  constructor
  · exact (fixedSkeleton T F h U).orbit_connected
  · intro hc
    rcases ((fixedSkeleton T F h U).connected_iff_two_orbits _ _).mp hc with ho | ho
    · exact ho
    · exact False.elim (current_no_exit_entry_orbit T F h U p q ho)

/-- Both relations retain their independent iterate definitions. -/
theorem current_interval_orbit_iff_port_orbit (I J : Interval T F h) :
    CurrentIntervalOrbit T F h U I J ↔
      (fixedSkeleton T F h U).Orbit
        (intervalEnd T F h I).val (intervalEnd T F h J).val := by
  constructor
  · rintro ⟨m, n, he⟩
    refine ⟨m, n, ?_⟩
    rw [← current_interval_power_end, ← current_interval_power_end]
    exact congrArg (fun K => (intervalEnd T F h K).val) he
  · intro ho
    have injectiveEnd {K L : Interval T F h}
        (he : (intervalEnd T F h K).val = (intervalEnd T F h L).val) : K = L := by
      have he' : intervalEntry T F h K = intervalEntry T F h L := Subtype.ext he
      exact (intervalOfEntry_entry T F h K).symm.trans
        ((congrArg (intervalOfEntry T F h) he').trans (intervalOfEntry_entry T F h L))
    rcases ((fixedSkeleton T F h U).orbit_iff_forward_or_backward _ _).mp ho with
      ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, 0, injectiveEnd ((current_interval_power_end T F h U n I).trans hn)⟩
    · exact ⟨0, n, injectiveEnd ((current_interval_power_end T F h U n J).trans hn).symm⟩

/-- Current native interval/connectivity theorem; neither side defines the other. -/
theorem current_interval_orbit_iff_connected (I J : Interval T F h) :
    CurrentIntervalOrbit T F h U I J ↔
      (fixedSkeleton T F h U).Connected
        (intervalEnd T F h I).val (intervalEnd T F h J).val :=
  (current_interval_orbit_iff_port_orbit T F h U I J).trans
    (current_entry_orbit_iff_connected T F h U _ _)

theorem current_normalize_component (p : F.Port) :
    (fixedSkeleton T F h U).component (normalize T F h p) =
      (fixedSkeleton T F h U).component p := by
  by_cases hp : entryFlag F p = true
  · simp [normalize, hp]
  · simp only [normalize, ite_eq_right hp]
    apply ((fixedSkeleton T F h U).component_eq_iff _ _).mpr
    exact (fixedSkeleton T F h U).connected_symm
      ((AlternatingGraph.Connected.refl p).segment)

/-- Forward quotient lift, defined by the canonical entry endpoint. -/
noncomputable def currentIntervalOrbitComponent : CurrentIntervalOrbitClass T F h U →
    (fixedSkeleton T F h U).Component :=
  Quotient.lift (fun I => (fixedSkeleton T F h U).component (intervalEnd T F h I).val)
    (fun I J ho => ((fixedSkeleton T F h U).component_eq_iff _ _).mpr
      ((current_interval_orbit_iff_connected T F h U I J).mp ho))

theorem current_intervalOrbitComponent_class (I : Interval T F h) :
    currentIntervalOrbitComponent T F h U (currentIntervalOrbitClass T F h U I) =
      (fixedSkeleton T F h U).component (intervalEnd T F h I).val := rfl

/-- Inverse lift: normalize any port of a component, without choosing its orientation. -/
noncomputable def currentComponentIntervalOrbit : (fixedSkeleton T F h U).Component →
    CurrentIntervalOrbitClass T F h U :=
  Quotient.lift (fun p => currentIntervalOrbitClass T F h U
    (intervalOfEntry T F h (normalizedEntry T F h p))) (by
      intro p q hc
      apply (currentIntervalOrbitClass_eq_iff T F h U _ _).mpr
      apply (current_interval_orbit_iff_connected T F h U _ _).mpr
      rw [show intervalEnd T F h (intervalOfEntry T F h (normalizedEntry T F h p)) =
        normalizedEntry T F h p from intervalEntry_of_entry T F h _,
        show intervalEnd T F h (intervalOfEntry T F h (normalizedEntry T F h q)) =
        normalizedEntry T F h q from intervalEntry_of_entry T F h _]
      apply ((fixedSkeleton T F h U).component_eq_iff _ _).mp
      exact (current_normalize_component T F h U p).trans
        ((((fixedSkeleton T F h U).component_eq_iff _ _).mpr hc).trans
          (current_normalize_component T F h U q).symm))

theorem current_interval_orbit_component_left_inv (O : CurrentIntervalOrbitClass T F h U) :
    currentComponentIntervalOrbit T F h U (currentIntervalOrbitComponent T F h U O) = O := by
  induction O using Quotient.inductionOn with
  | h I =>
    change currentIntervalOrbitClass T F h U
      (intervalOfEntry T F h (normalizedEntry T F h (intervalEnd T F h I).val)) =
        currentIntervalOrbitClass T F h U I
    have hn : normalizedEntry T F h (intervalEnd T F h I).val = intervalEnd T F h I := by
      apply Subtype.ext
      simp [normalizedEntry, normalize,
        show entryFlag F (intervalEnd T F h I).val = true from (intervalEnd T F h I).property]
    rw [hn]
    exact congrArg (currentIntervalOrbitClass T F h U) (intervalOfEntry_entry T F h I)

theorem current_interval_orbit_component_right_inv (C : (fixedSkeleton T F h U).Component) :
    currentIntervalOrbitComponent T F h U (currentComponentIntervalOrbit T F h U C) = C := by
  induction C using Quotient.inductionOn with
  | h p =>
    change (fixedSkeleton T F h U).component
      (intervalEnd T F h (intervalOfEntry T F h (normalizedEntry T F h p))).val = _
    rw [show intervalEnd T F h (intervalOfEntry T F h (normalizedEntry T F h p)) =
      normalizedEntry T F h p from intervalEntry_of_entry T F h _]
    exact current_normalize_component T F h U p

noncomputable def currentIntervalOrbitComponentBijection :
    Bijection (CurrentIntervalOrbitClass T F h U) (fixedSkeleton T F h U).Component where
  toFun := currentIntervalOrbitComponent T F h U
  invFun := currentComponentIntervalOrbit T F h U
  left_inv := current_interval_orbit_component_left_inv T F h U
  right_inv := current_interval_orbit_component_right_inv T F h U


/-- Only the physical interpretation needs outside-F agreement. -/
noncomputable def currentIntervalOrbitReconstructionBijection (agree : AgreeOutside T U F) :
    Bijection (CurrentIntervalOrbitClass T F h U) (F.AffectedComponents U) :=
  (currentIntervalOrbitComponentBijection T F h U).trans (intermediateBijection T U F h agree)

theorem component_transport_representative (F : ExchangedCells)
    (G H : AlternatingGraph F.Port) (V W : Configuration) (hg : G = H) (hv : V = W)
    (e : Bijection G.Component (F.AffectedComponents V))
    (spec : ∀ p, (e.toFun (G.component p)).val = V.curveComponent (F.global p)) (p : F.Port) :
    ((Eq.mp (congrArg (fun C => Bijection H.Component (F.AffectedComponents C)) hv)
      (Eq.mp (congrArg (fun K : AlternatingGraph F.Port => Bijection K.Component (F.AffectedComponents V)) hg) e)).toFun
        (H.component p)).val = W.curveComponent (F.global p) := by
  cases hg; cases hv; exact spec p

theorem current_intermediate_component_class (agree : AgreeOutside T U F) (p : F.Port) :
    ((intermediateBijection T U F h agree).toFun ((fixedSkeleton T F h U).component p)).val =
      U.curveComponent (F.global p) := by
  simp only [intermediateBijection]
  exact component_transport_representative F _ _ _ _
    (fixedSkeleton_unswitch T U F h agree).symm (F.switchConfiguration_involutive U)
    (Reconstruction.reconstructionBijection (F.switchConfiguration U) F
      (termination_transport T (F.switchConfiguration U) F (unswitch_agrees T U F agree) h))
    (fun _ => rfl) p

theorem current_reconstruction_class (agree : AgreeOutside T U F) (I : Interval T F h) :
    ((currentIntervalOrbitReconstructionBijection T F h U agree).toFun
      (currentIntervalOrbitClass T F h U I)).val = U.curveComponent (F.global (intervalEnd T F h I).val) :=
  current_intermediate_component_class T F h U agree _

theorem current_reconstruction_at (agree : AgreeOutside T U F) (I : Interval T F h) :
    (currentIntervalOrbitReconstructionBijection T F h U agree).toFun (currentIntervalOrbitClass T F h U I) =
      (⟨U.curveComponent (F.global (intervalEnd T F h I).val), (intervalEnd T F h I).val, rfl⟩ : F.AffectedComponents U) :=
  Subtype.ext (current_reconstruction_class T F h U agree I)

theorem current_interval_orbit_iff_curve (agree : AgreeOutside T U F) (I J : Interval T F h) :
    CurrentIntervalOrbit T F h U I J ↔ U.CurveConnected
      (F.global (intervalEnd T F h I).val) (F.global (intervalEnd T F h J).val) :=
  (current_interval_orbit_iff_connected T F h U I J).trans (intermediate_port_connectivity T U F h agree _ _)

/-- The singleton termination used by C2 is derived from the full-F hypothesis. -/
theorem current_split_iff_interval_orbit (agree : AgreeOutside T U F) (x : F.CellIn) :
    LocalSurgery.Split U x.val ↔ CurrentIntervalOrbit T F h U
      (intervalOfEntry T F h (cellFirstEntry F x)) (intervalOfEntry T F h (cellSecondEntry F x)) := by
  rw [current_interval_orbit_iff_curve T F h U agree]
  rw [show intervalEnd T F h (intervalOfEntry T F h (cellFirstEntry F x)) = cellFirstEntry F x
    from intervalEntry_of_entry T F h _,
    show intervalEnd T F h (intervalOfEntry T F h (cellSecondEntry F x)) = cellSecondEntry F x
    from intervalEntry_of_entry T F h _]
  have ha : F.global (cellFirstEntry F x).val = ⟨x.val,(LocalSurgery.entrySides x.val).1⟩ := by
    cases ho : oddColour x.val <;> simp [cellFirstEntry, ExchangedCells.global, LocalSurgery.entrySides, ho]
  have hb : F.global (cellSecondEntry F x).val = ⟨x.val,(LocalSurgery.entrySides x.val).2⟩ := by
    cases ho : oddColour x.val <;>
      simp [cellSecondEntry, cellFirstEntry, oppositeEntry, oppositePort, ExchangedCells.global,
        LocalSurgery.entrySides, Side.opposite, ho]
  rw [ha,hb]
  exact LocalSurgery.split_iff_entry_sides_connected U x.val
    (TruchetOrientation.singleton_termination T U F h agree x.val x.property)

theorem current_join_iff_not_interval_orbit (agree : AgreeOutside T U F) (x : F.CellIn) :
    LocalSurgery.Join U x.val ↔ ¬ CurrentIntervalOrbit T F h U
      (intervalOfEntry T F h (cellFirstEntry F x)) (intervalOfEntry T F h (cellSecondEntry F x)) :=
  not_congr (current_split_iff_interval_orbit T F h U agree x)

/-- Finiteness is derived from the interval carrier, before physical count transfer. -/
theorem current_native_orbits_finite : FinitePorts (CurrentIntervalOrbitClass T F h U) :=
  ComponentCardinality.finite_image (finite_of_cardinality (segment_edge_cardinality T F h))
    (currentIntervalOrbitClass T F h U) (by
      intro O; induction O using Quotient.inductionOn with | h I => exact ⟨I,rfl⟩)

noncomputable def currentNativeOrbitCount : Nat :=
  ComponentCardinality.count (CurrentIntervalOrbitClass T F h U) (current_native_orbits_finite T F h U)

theorem current_native_orbit_count_spec :
    HasCardinality (CurrentIntervalOrbitClass T F h U) (currentNativeOrbitCount T F h U) :=
  ComponentCardinality.count_spec _ _

theorem current_native_orbit_cardinality (agree : AgreeOutside T U F) :
    HasCardinality (CurrentIntervalOrbitClass T F h U) (ComponentCardinality.affectedCount U F) := by
  obtain ⟨e⟩ := ComponentCardinality.affectedCount_spec U F
  exact ⟨(currentIntervalOrbitReconstructionBijection T F h U agree).trans e⟩

theorem current_native_count_eq_affected (agree : AgreeOutside T U F) :
    currentNativeOrbitCount T F h U = ComponentCardinality.affectedCount U F :=
  ComponentCardinality.count_eq _ (current_native_orbit_cardinality T F h U agree)

theorem current_toggle_agrees (agree : AgreeOutside T U F) (x : F.CellIn) :
    AgreeOutside T (toggle U x.val) F := by
  intro c off
  have hn : c ≠ x.val := by intro he; subst c; exact off x.property
  exact (LocalSurgery.toggle_outside U x.val c
    (by simpa [SequentialRepairing.singleton, ExchangedCells.Contains] using hn)).trans (agree c off)

/-- C2's actual physical surgery, transferred to independently defined native counts. -/
theorem current_switch_cycle_count (agree : AgreeOutside T U F) (x : F.CellIn) :
    (CurrentIntervalOrbit T F h U (intervalOfEntry T F h (cellFirstEntry F x))
      (intervalOfEntry T F h (cellSecondEntry F x)) ∧
      currentNativeOrbitCount T F h (toggle U x.val) = currentNativeOrbitCount T F h U + 1) ∨
    (¬ CurrentIntervalOrbit T F h U (intervalOfEntry T F h (cellFirstEntry F x))
      (intervalOfEntry T F h (cellSecondEntry F x)) ∧
      currentNativeOrbitCount T F h (toggle U x.val) + 1 = currentNativeOrbitCount T F h U) := by
  rw [current_native_count_eq_affected T F h U agree,
    current_native_count_eq_affected T F h (toggle U x.val) (current_toggle_agrees T F U agree x)]
  rcases AffectedPartition.local_surgery T U F h agree x.val x.property with ⟨hs,hc⟩ | ⟨hj,hc⟩
  · exact Or.inl ⟨(current_split_iff_interval_orbit T F h U agree x).mp hs,hc⟩
  · exact Or.inr ⟨(current_join_iff_not_interval_orbit T F h U agree x).mp hj,hc⟩

theorem current_split_iff_count_increases (agree : AgreeOutside T U F) (x : F.CellIn) :
    CurrentIntervalOrbit T F h U (intervalOfEntry T F h (cellFirstEntry F x))
      (intervalOfEntry T F h (cellSecondEntry F x)) ↔
    currentNativeOrbitCount T F h (toggle U x.val) = currentNativeOrbitCount T F h U + 1 := by
  rw [← current_split_iff_interval_orbit T F h U agree x,
    current_native_count_eq_affected T F h U agree,
    current_native_count_eq_affected T F h (toggle U x.val) (current_toggle_agrees T F U agree x)]
  exact AffectedPartition.split_iff_count_increases T U F h agree x.val x.property

theorem current_join_iff_count_decreases (agree : AgreeOutside T U F) (x : F.CellIn) :
    ¬ CurrentIntervalOrbit T F h U (intervalOfEntry T F h (cellFirstEntry F x))
      (intervalOfEntry T F h (cellSecondEntry F x)) ↔
    currentNativeOrbitCount T F h (toggle U x.val) + 1 = currentNativeOrbitCount T F h U := by
  rw [← current_join_iff_not_interval_orbit T F h U agree x,
    current_native_count_eq_affected T F h U agree,
    current_native_count_eq_affected T F h (toggle U x.val) (current_toggle_agrees T F U agree x)]
  exact AffectedPartition.join_iff_count_decreases T U F h agree x.val x.property

theorem current_stage_cycle_ledger (order : Order F) (k : Nat) (hk : k ≤ order.cells.length) :
    currentNativeOrbitCount T F h (stage T order k) + JoinSplitIdentity.joinCountAt T order k =
      currentNativeOrbitCount T F h T + JoinSplitIdentity.splitCountAt T order k := by
  rw [current_native_count_eq_affected T F h (stage T order k) (stage_agrees T order k),
    current_native_count_eq_affected T F h T (fun _ _ => rfl)]
  exact JoinSplitIdentity.prefix_identity T F h order k hk

theorem current_endpoint_cycle_ledger (order : Order F) :
    currentNativeOrbitCount T F h (F.switchConfiguration T) + JoinSplitIdentity.joinCount T order =
      currentNativeOrbitCount T F h T + JoinSplitIdentity.splitCount T order := by
  have he := current_stage_cycle_ledger T F h order order.cells.length (Nat.le_refl _)
  simpa only [stage_final, JoinSplitIdentity.joinCount, JoinSplitIdentity.splitCount] using he

theorem current_stage_cycle_surgery (order : Order F) (i : Fin order.cells.length) :
    (JoinSplitIdentity.splitAt T order i.val ∧
      currentNativeOrbitCount T F h (stage T order (i.val+1)) = currentNativeOrbitCount T F h (stage T order i.val) + 1) ∨
    (JoinSplitIdentity.joinAt T order i.val ∧
      currentNativeOrbitCount T F h (stage T order (i.val+1)) + 1 = currentNativeOrbitCount T F h (stage T order i.val)) := by
  rw [current_native_count_eq_affected T F h (stage T order (i.val+1)) (stage_agrees T order _),
    current_native_count_eq_affected T F h (stage T order i.val) (stage_agrees T order _)]
  exact JoinSplitIdentity.stage_local_surgery T F h order i

theorem current_event_total (order : Order F) :
    JoinSplitIdentity.joinCount T order + JoinSplitIdentity.splitCount T order = F.size := by
  rw [JoinSplitIdentity.event_total, JoinSplitIdentity.order_length]
  rfl

theorem current_event_counts_order_independent (termination : Terminates T F) (a b : Order F) :
    JoinSplitIdentity.joinCount T a = JoinSplitIdentity.joinCount T b ∧
      JoinSplitIdentity.splitCount T a = JoinSplitIdentity.splitCount T b :=
  JoinSplitIdentity.individual_counts_order_independent T F termination a b

theorem no_current_native_orbit_of_empty (empty : F.cells = []) (O : CurrentIntervalOrbitClass T F h U) : False := by
  induction O using Quotient.inductionOn with
  | h I => exact no_interval_of_empty T F h empty I

theorem current_empty_orbit_cardinality (empty : F.cells = []) : HasCardinality (CurrentIntervalOrbitClass T F h U) 0 :=
  ⟨⟨fun O => False.elim (no_current_native_orbit_of_empty T F h U empty O), Fin.elim0,
    fun O => False.elim (no_current_native_orbit_of_empty T F h U empty O), fun i => Fin.elim0 i⟩⟩

theorem current_empty_orbit_count (empty : F.cells = []) : currentNativeOrbitCount T F h U = 0 :=
  ComponentCardinality.count_eq _ (current_empty_orbit_cardinality T F h U empty)

end TurmiteLean.Phase2
