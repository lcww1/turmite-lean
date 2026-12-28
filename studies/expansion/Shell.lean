import History

namespace StripMotion
open StripGeometry
variable {w : Word} {p : Plan} {r : Expansion.Law}
variable {f : Certificate p (raw w.cyclic)}

/-- Extra evidence for filling the interior. A site was already read,
or the transport theorem supplies a positive count by the end of the lap.
Omitted sites in the dependency mask must use the first alternative. -/
def Paid (f : Certificate p (raw w.cyclic)) (z : Cell) :=
  0 < f.entrance.tape z ∨ (f.P z ∧ 0 < f.exit.tape z)

structure Cover (f : Certificate p (raw w.cyclic)) : Prop where
  rim : ∀ z, p.Exterior 0 z → ¬ p.Exterior p.step z → Paid f z
  carry : ∀ z, p.Exterior 0 z → 0 < f.entrance.tape z →
    ∀ q, p.Expand 1 z q → Paid f q

/-- A square transition with a known entrance. No area premise. -/
structure Square (r : Expansion.Law) (f : Certificate p (raw w.cyclic)) : Prop where
  start : rawAt w r.start = f.entrance
  virgin : ∀ z, p.Exterior f.margin z → f.entrance.tape z = f.blank
  zero : f.blank = 0
  cost : ∀ n, f.duration n n = r.cost n
  north : f.corner.north = true
  origin : f.entrance.head.loc.2 = r.offset
  step : p.step = r.drift

def atLap (f : Certificate p (raw w.cyclic)) (n t : Nat) := f.Ready n n (rawAt w t)

namespace Square
variable (h : Square r f)
include h

theorem circuit : Expansion.Certificate r (fun t => (location w t).2) (atLap f) where
  entry := by unfold atLap; rw [h.start]; exact f.original h.virgin
  advance := by
    intro n t ht
    unfold atLap rawAt
    rw [run_add,← h.cost]
    exact (f.block n n _ ht).1
  observe := by
    intro n t ht
    rw [physical,ht.1.1]
    simp [Expansion.Law.point,Pose.shift,add,Corner.shift,span,signed,
      h.north,h.step,h.origin,Int.mul_comm]

theorem exclude : ¬ Highway w := by
  rintro ⟨A,P,hP,v,_,tail⟩
  exact h.circuit.exclude ⟨A,P,hP,v.2,fun t ht => congrArg Prod.snd (tail t ht)⟩

private theorem exit_count {n : Nat} {z y : Cell}
    (hz : f.P z) (hy : p.Expand n z y) :
    (rawAt w (r.time (n+1))).tape y = f.exit.tape z := by
  have a := h.circuit.stages n
  have e := (f.checked.transport f.outside a.1).1.2 z hz y hy
  unfold rawAt
  rw [r.next,run_add,← h.cost]
  exact e

/-- Maintain positivity separately from equality of the labels actually
needed to execute the circuit. -/
theorem carry (g : Cover f) (n : Nat) :
    ∀ z, p.Exterior 0 z → 0 < f.entrance.tape z →
      ∀ y, p.Expand n z y → 0 < (rawAt w (r.time n)).tape y := by
  induction n with
  | zero =>
    intro z _ hz y e
    have a : y = z := Prod.ext (axis_zero.mp e.1) (axis_zero.mp e.2)
    rw [a,r.zero,h.start]
    exact hz
  | succ n ih =>
    intro z ho hz y e
    obtain ⟨q,u,v⟩ := (p.compose ho).mp e
    rcases g.carry z ho hz q u with hq | ⟨hq,he⟩
    · have ext := (p.outward_one (m:=0) (by omega) u).mp ho
      have hp := p.pos
      have eo : p.Exterior 0 q := by unfold Plan.Exterior at *; omega
      exact grows (ih q eo hq y v) (Nat.le_of_lt (r.strict n))
    · rw [h.exit_count hq v]
      exact he

/-- At the nth checkpoint every cell swallowed so far has been read.
The entire initial hole is allowed to remain unvisited. -/
theorem filled (g : Cover f) (n : Nat) (y : Cell)
    (ext : p.Exterior 0 y) (inside : ¬ p.Exterior (span p.step n) y) :
    0 < (rawAt w (r.time n)).tape y := by
  induction n with
  | zero => exact False.elim (inside (by simpa using ext))
  | succ n ih =>
    by_cases out : p.Exterior (span p.step n) y
    · obtain ⟨z,oz,e,_⟩ := p.unique_preimage out
      have hz : ¬ p.Exterior p.step z := by
        intro bad
        apply inside
        rw [span_next,Int.add_comm]
        exact (p.outward (Int.le_of_lt p.pos) oz e).mp bad
      rcases g.rim z oz hz with a | ⟨a,b⟩
      · exact grows (h.carry g n z oz a y e) (Nat.le_of_lt (r.strict n))
      · rw [h.exit_count a e]
        exact b
    · exact grows (ih out) (Nat.le_of_lt (r.strict n))

/-- Every departure, including the initial transient, lies in the outer box. -/
theorem confined (n : Nat) {i : Nat} (hi : i < r.time (n+1)) :
    ¬ p.Exterior (f.margin + span p.step n) (location w i) := by
  by_cases early : i < r.start
  · intro bad
    have pos : 0 < (rawAt w r.start).tape (location w i) :=
      departed.mpr ⟨i,early,rfl⟩
    have nonneg := span_pos p.pos n
    have off : p.Exterior f.margin (location w i) := by
      unfold Plan.Exterior at *
      omega
    rw [h.start,h.virgin _ off,h.zero] at pos
    omega
  obtain ⟨j,a,b⟩ := r.locate (show r.start ≤ i by omega)
  have le : j ≤ n := by
    by_cases k : n+1 ≤ j
    · have := r.mono k; omega
    · omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [r.next,← h.cost] at b
  obtain ⟨z,hz,e⟩ := (f.block j j _ (h.circuit.stages j)).2 k (by omega)
  rw [physical]
  unfold rawAt
  rw [run_add]
  have good := mt (p.outward f.nonnegative (f.outside z hz) e).mpr (f.inside z hz)
  have sl := span_le p.pos le
  unfold Plan.Exterior at good ⊢
  unfold rawAt at good
  omega

end Square
end StripMotion
