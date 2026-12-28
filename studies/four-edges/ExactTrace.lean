import History

namespace TurmiteLean.Highways.Islands.Edge.Direct
open StripMotion (Pose)

def Recorded (start : Nat) (v : Array Pose) :=
  ∀ j, j<v.size → v[j]? = some (head (start+j))

theorem recorded_push {s : Nat} {v : Array Pose} (h : Recorded s v) {p : Frame} {t : Nat}
    (eq : decode p=state t) (nt : s+v.size=t) :
    Recorded s (v.push (pose p)) := by
  intro j hj
  rw [Array.getElem?_push]
  rw [Array.size_push] at hj
  split
  · rename_i e
    rw [e,nt,head_ok eq]
  · exact h j (by omega)

theorem recorded_trail {p q : Frame} {s t n : Nat} {a v : Array Pose}
    (h : Recorded s a) (nt : s+a.size=t) (fit : Fits p) (eq : decode p=state t)
    (ok : trail n p a=some (q,v)) :
    decode q=state (t+n) ∧ Recorded s v ∧ s+v.size=t+n+1 := by
  induction n generalizing a p t with
  | zero =>
    simp only [trail,Option.some.injEq,Prod.mk.injEq] at ok
    rcases ok with ⟨rfl,rfl⟩
    exact ⟨eq, recorded_push h eq nt,by rw [Array.size_push];omega⟩
  | succ n ih =>
    rw [trail] at ok
    split at ok
    · rename_i valid
      obtain ⟨hp,step⟩ := next_ok fit eq valid
      rw [show t+n.succ=t+1+n by omega]
      exact ih (recorded_push h eq nt) (by rw [Array.size_push];omega) hp step ok
    · contradiction

/-- Both tapes are exact on the entire infinite grid, and every pose
in the closed interval is from the literal physical walk. -/
structure Exact (f : Lap) (v : Trace) : Prop where
  poses : ∀ i, f.start≤i → i≤f.stop → v.atTime i=head i
  initial : v.initial = tape f.start
  final : v.final = tape f.stop

theorem observed {p : Frame} {v : Trace} (h : Entry p)
    (pass : observe p=some v) : Exact proposal v := by
  simp only [observe,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at pass
  obtain ⟨⟨q,a⟩,done,b⟩ := pass
  have init : Recorded proposal.start #[] := by intro j hj;simp at hj
  have top : proposal.start≤proposal.stop := by decide
  obtain ⟨d,poses,size⟩ := recorded_trail (t:=proposal.start) init rfl h.good h.exactState done
  rw [Nat.add_sub_of_le top] at d size
  cases Option.some.inj b
  refine ⟨?_,congrArg StripMotion.State.tape h.exactState,congrArg StripMotion.State.tape d⟩
  intro i lo hi
  change a[i-proposal.start]?.getD (pose p)=_
  rw [poses _ (by omega),Nat.add_sub_of_le lo]
  rfl

theorem all_iff (test : Nat → Bool) (n : Nat) :
    Lap.every test n=true ↔ ∀ i, i<n → test i=true := by
  refine ⟨Lap.every_ok,?_⟩
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro h
    rw [Lap.every,ite_eq_left (h n (by omega))]
    exact ih fun i hi => h i (by omega)

variable {f : Lap} {v : Trace}

theorem Exact.segment (h : Exact f v) {q : StripMotion.Section} {t n : Nat}
    (lo : f.start≤t) (hi : t+n≤f.stop)
    (ok : f.scanLeg v q t n=true) : f.scanLeg (reference f) q t n=true := by
  simp only [Lap.scanLeg,Bool.and_eq_true,all_iff] at ok ⊢
  constructor
  · rw [h.poses _ lo (by omega),h.poses _ (by omega) hi] at ok
    exact ok.1
  · intro i lt
    have here := ok.2 i lt
    rw [h.poses _ (by omega) (by omega)] at here
    exact here

theorem Exact.rays (h : Exact f v) (n : Nat) (z : Cell) :
    f.rayCheck v n z=f.rayCheck (reference f) n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Lap.rayCheck,Lap.rayCheck]
    simp only [h.initial,h.final,ih]
    rfl

theorem Exact.lap (h : Exact f v) (ok : f.check v=true) : f.check (reference f)=true := by
  have order : f.start≤f.stop := by
    unfold Lap.stop Lap.t8 Lap.t7 Lap.t6 Lap.t5 Lap.half Lap.t3 Lap.t2 Lap.t1;omega
  simp only [Lap.check,Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pos,a⟩,b⟩,c⟩,d⟩,g⟩,i⟩,j⟩,k⟩,l⟩,all⟩ := ok
  rw [h.poses _ order (by omega),h.poses _ (by omega) order] at pos
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pos,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · exact h.segment (by omega) (by unfold Lap.stop Lap.t8 Lap.t7 Lap.t6 Lap.t5 Lap.half Lap.t3 Lap.t2 Lap.t1;omega) a
  · exact h.segment (by unfold Lap.t1;omega) (by unfold Lap.stop Lap.t8 Lap.t7 Lap.t6 Lap.t5 Lap.half Lap.t3 Lap.t2;omega) b
  · exact h.segment (by unfold Lap.t2 Lap.t1;omega) (by unfold Lap.stop Lap.t8 Lap.t7 Lap.t6 Lap.t5 Lap.half Lap.t3;omega) c
  · exact h.segment (by unfold Lap.t3 Lap.t2 Lap.t1;omega) (by unfold Lap.stop Lap.t8 Lap.t7 Lap.t6 Lap.t5 Lap.half;omega) d
  · exact h.segment (by unfold Lap.half Lap.t3 Lap.t2 Lap.t1;omega) (by unfold Lap.stop Lap.t8 Lap.t7 Lap.t6 Lap.t5;omega) g
  · exact h.segment (by unfold Lap.t5 Lap.half Lap.t3 Lap.t2 Lap.t1;omega) (by unfold Lap.stop Lap.t8 Lap.t7 Lap.t6;omega) i
  · exact h.segment (by unfold Lap.t6 Lap.t5 Lap.half Lap.t3 Lap.t2 Lap.t1;omega) (by unfold Lap.stop Lap.t8 Lap.t7;omega) j
  · exact h.segment (by unfold Lap.t7 Lap.t6 Lap.t5 Lap.half Lap.t3 Lap.t2 Lap.t1;omega) (by unfold Lap.stop Lap.t8;omega) k
  · exact h.segment (by unfold Lap.t8 Lap.t7 Lap.t6 Lap.t5 Lap.half Lap.t3 Lap.t2 Lap.t1;omega) (by unfold Lap.stop;omega) l
  · rw [all_iff] at all ⊢
    intro u lt
    have x := all u lt
    simp only [Lap.scanCell] at x ⊢
    rw [h.poses _ (by omega) (by omega),h.rays] at x
    exact x

end TurmiteLean.Highways.Islands.Edge.Direct
