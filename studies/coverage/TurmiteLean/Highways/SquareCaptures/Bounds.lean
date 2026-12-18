import TurmiteLean.Highways.SquareCaptures.Transfer

namespace TurmiteLean.Highways.SquareCaptures
open PrefixCertificate GrowingStrips SquareCircuit

/-- The maximum number of physical exits is attained by capture time. -/
theorem sharp_departures {b : Basin} (v : b.Valid) {d : Arrival} (ok : ready b d=true)
    {w : Word} (a : Agrees d.opening w) :
    (∀ t z, physicalDepartures w t z≤d.opening.turns.length) ∧
    ∃ z, physicalDepartures w d.start z=d.opening.turns.length := by
  have maxAt : (sample d.opening d.start).peak=d.opening.turns.length := by
    have h := ok
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (replay_sound _ _).2.2.1.symm.trans h.1.1.1.1.2
  have attains (p : Word) (t : Nat) : ∃ z, (sample p t).count z=(sample p t).peak := by
    induction t with
    | zero => exact ⟨(0,0),rfl⟩
    | succ t ih =>
      let m := sample p t
      change ∃ z, (m.next p).count z=max m.peak (m.read+1)
      by_cases h : m.peak≤m.read+1
      · exact ⟨m.cell,by rw [Nat.max_eq_right h]; simp [Model.next,Model.count,Model.read]⟩
      · obtain ⟨z,hz⟩ := ih
        change m.count z=m.peak at hz
        have ne : m.cell≠z := by
          intro eqn
          have eq' : m.read=m.peak := by change m.count m.cell=m.peak; rw [eqn]; exact hz
          omega
        exact ⟨z,by simpa [Model.next,Model.count,ne,Nat.max_eq_left (by omega : m.read+1≤m.peak)] using hz⟩
  simp only [physical_count (bounded v ok) w a]
  exact ⟨fun t z => Nat.le_trans (model_count_le_peak _ t z) (bounded v ok t),
    (attains _ d.start).imp (fun _ h => h.trans maxAt)⟩

end TurmiteLean.Highways.SquareCaptures
