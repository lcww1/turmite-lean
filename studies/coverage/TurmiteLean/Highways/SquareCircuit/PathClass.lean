import TurmiteLean.Highways.GrowingStrips.VisitBound

/-! Raw departure counts and finite recognition of a bounded blank-start orbit. -/
namespace TurmiteLean.Highways.SquareCircuit
open PrefixCertificate GrowingStrips

/-- Number of times the physical head has left z before time t. -/
def physicalDepartures (w : Word) (t : Nat) (z : Cell) : Nat :=
  ((List.range t).map (fun j => (orbit w j).cell)).count z

theorem physical_count {opening : Word} (bound : ∀ u, (sample opening u).peak≤opening.turns.length) (w : Word) (agree : Agrees opening w) (t : Nat) (z : Cell) :
    physicalDepartures w t z=(sample opening t).count z := by
  induction t with
  | zero => simp [physicalDepartures,sample,Model.count]
  | succ t ih =>
    simp only [physicalDepartures,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.count_append] at *
    simp [ih,sample,Model.next,Model.count,List.count_cons,(visit_bound_transfer opening w agree t (bound t) t (Nat.le_refl _)).1]

theorem model_count_le_peak (p : Word) (t : Nat) (z : Cell) :
    (sample p t).count z≤(sample p t).peak := by
  induction t with
  | zero => simp [sample,Model.count]
  | succ t ih =>
    by_cases h : (sample p t).cell=z
    · subst z
      simp only [sample,Model.next,Model.count,List.count_cons,beq_self_eq_true,ite_true]
      change _≤max _ ((sample p t).count (sample p t).cell+1)
      exact Nat.le_max_right ..
    · simp [sample,Model.next,Model.count,h] at *
      omega

private theorem direction_from_step (c : Cell) (a b : Side) (h : neighbour c a=neighbour c b) : a=b := by
  cases a <;> cases b <;> simp_all [neighbour] <;> omega

private theorem turn_from_direction (h : Side) (a b : Rotor) (eq : Parity.turn a h=Parity.turn b h) :
    a=b := by cases a <;> cases b <;> cases h <;> first | rfl | contradiction

/-- Given just a finite head path, each arrival direction and cell colour can be reconstructed. -/
private theorem recover_state {opening : Word} (w : Word) (T : Nat)
    (track : ∀ t≤T, (orbit w t).cell=(sample opening t).cell) (t : Nat) (ht : t≤T) :
    (orbit w t).heading=(sample opening t).heading ∧
    ∀ z, (orbit w t).symbols z=(sample opening t).count z % w.turns.length := by
  induction t with
  | zero => simp [orbit,blank,sample,Model.count]
  | succ t ih =>
    have small : t≤T := by omega
    obtain ⟨_,field⟩ := ih small
    have same := track t small
    have step : neighbour (orbit w t).cell (orbit w (t+1)).heading=(orbit w (t+1)).cell := rfl
    rw [same,track _ ht] at step
    refine ⟨direction_from_step _ _ _ step,?_⟩
    intro z
    by_cases atHead : z=(sample opening t).cell
    · subst z
      simp [orbit,Highways.step,sample,Model.next,Model.count,Model.read,State.read,same,field,Nat.mod_add_mod]
    · simp [orbit,Highways.step,sample,Model.next,Model.count,same,field,atHead,Ne.symm atHead]

/-- Positions through the final probe determine exactly the cyclic turn entries
used by a bounded orbit. Each probe supplies an actual earlier departure. -/
theorem agrees_iff_trace {opening literal : Word} (literal_agrees : Agrees opening literal)
    (bound : ∀ u, (sample opening u).peak≤opening.turns.length) (T : Nat)
    (probeTime : Fin opening.turns.length → Nat)
    (probes : ∀ i, probeTime i<T ∧ (sample opening (probeTime i)).read=i.val) (w : Word) :
    Agrees opening w ↔ ∀ t≤T, (orbit w t).cell=(orbit literal t).cell := by
  constructor
  · intro h t _
    exact (visit_bound_transfer opening w h t (bound t) t (Nat.le_refl _)).1.trans (visit_bound_transfer opening literal literal_agrees t (bound t) t (Nat.le_refl _)).1.symm
  · intro h j hj
    let i : Fin opening.turns.length := ⟨j,hj⟩
    let t := probeTime i
    obtain ⟨lt,read⟩ := probes i
    change (sample opening t).read=j at read
    have track (u : Nat) (hu : u≤T) : (orbit w u).cell=(sample opening u).cell :=
      (h u hu).trans (visit_bound_transfer opening literal literal_agrees u (bound u) u (Nat.le_refl _)).1
    have ht : t<T := lt
    obtain ⟨dir,field⟩ := recover_state w T track t (by omega)
    have turns := (recover_state w T track (t+1) (by omega)).1
    have symbol : (orbit w t).read=j % w.turns.length := by
      simp only [State.read,track t (Nat.le_of_lt ht),← read,Model.read]
      exact field _
    change Parity.turn (w.turns[(orbit w t).read]?.getD .left) (orbit w t).heading =
      Parity.turn (opening.turns[(sample opening t).read]?.getD .left) (sample opening t).heading at turns
    rw [symbol,read,dir] at turns
    exact turn_from_direction _ _ _ turns

end TurmiteLean.Highways.SquareCircuit
