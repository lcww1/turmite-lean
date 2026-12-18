import TurmiteLean.Highways.SquareCircuit.Itinerary

/-! Replay a prefix ending at any certified checkpoint, with its global peak. -/
namespace TurmiteLean.Highways.SquareCircuit
open PrefixCertificate

private theorem read_prefix {xs ys : List Event} {z : Cell}
    (h : readsAt (xs++ys) z=List.range' 0 (readsAt (xs++ys) z).length) :
    readsAt xs z=List.range' 0 (readsAt xs z).length := by
  have splitReads : readsAt (xs++ys) z=readsAt xs z++readsAt ys z := by simp [readsAt]
  rw [splitReads] at h
  obtain ⟨k,_,left,_⟩ := List.range'_eq_append_iff.mp h.symm
  have len := congrArg List.length left
  simp only [List.length_range'] at len
  simpa only [len] using left

theorem replay_checkpoint {p : Plan} {w : Word} {cap : Nat} (order : Ordered p)
    (books : ∀ z, Good (book (lanes p) (grid z)) cap) {xs ys : List Event} {n : Nat} {finish : Pose}
    (eqn : itinerary p n=xs++ys) (move : Chain w ⟨(0,0),.north⟩ xs finish) :
    (⟨(sample w xs.length).cell,(sample w xs.length).heading⟩ : Pose)=finish ∧
    (sample w xs.length).peak≤cap := by
  have r := play move 0 rfl (by
    intro z
    have h := (itinerary_reads order books n z).1
    rw [eqn] at h
    exact read_prefix h) (by
    intro e he
    apply itinerary_bound books
    rw [eqn]
    exact List.mem_append_left _ he) (Nat.zero_le _)
  simpa using r

theorem sample_peak_mono (p : Word) {s t : Nat} (h : s≤t) : (sample p s).peak≤(sample p t).peak := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => change _≤max _ _; omega

end TurmiteLean.Highways.SquareCircuit
