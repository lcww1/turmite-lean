import Checked
namespace Fifth

def row (p : Nat) (c : Count) := atRow p (min 3 c.age) (min 2 c.hits)

def holds (c : Count) (z : Nat) : Prop :=
  z ≠ 0 ∧ val z 0 ≤ 8+c.Q ∧ val z 1 + 2*c.hits ≤ 8+c.Q ∧
  val z 2 ≤ 8+3*c.m0+4*c.m2 ∧
  val z 3 ≤ 8+2*c.m0+2*c.Q+c.q0+3*c.sides ∧
  val z 4 ≤ 8+3*c.m0+2*c.m1+2*c.m2

theorem start : holds zero (row 0 zero) := by
  unfold holds
  decide +kernel

theorem capAge (a : Nat) (s : Step) :
    min 3 (tick (min 3 a) s) = min 3 (tick a s) := by
  unfold tick
  split <;> split <;> omega

theorem edge {p i : Nat} {c : Count} (hp : p < 625)
    (hi : i ∈ entries) (nz : row p c ≠ 0) :
    validStep (group p i) = true ∧
    move (row p c) (row (group p i).p (add c (group p i))) (group p i) = true := by
  have a := List.all_eq_true.mp (checked p (Nat.zero_le _) hp)
    (min 3 c.age) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a (min 2 c.hits) (List.mem_range.mpr (by omega))
  unfold row at nz
  simp only [check, Bool.or_eq_true, beq_iff_eq, nz, false_or] at b
  have t := List.all_eq_true.mp b i hi
  simp only [checkEdge, Bool.and_eq_true, capAge] at t
  rw [show min 2 (min 2 c.hits + (group p i).hits) = min 2 (c.hits + (group p i).hits)
    by omega] at t
  exact t

theorem preserve {c : Count} {s : Step} {z v : Nat}
    (h : holds c z) (e : move z v s = true) : holds (add c s) v := by
  simp only [move, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at e
  unfold holds at h ⊢
  simp only [add]
  omega

theorem safe {p : Nat} {c : Count} (path : Path p c) :
    p < 625 ∧ holds c (row p c) := by
  induction path with
  | nil => exact ⟨by decide, start⟩
  | snoc _ hi h =>
    obtain ⟨s,v⟩ := edge h.1 hi h.2.1
    simp only [validStep, Bool.and_eq_true, decide_eq_true_eq] at s
    exact ⟨by omega, preserve h.2 v⟩

theorem terminates {p i : Nat} {c : Count} (path : Path p c) (hi : i ∈ entries) :
    (group p i).done = true ∧ (group p i).wraps ≤ 1 := by
  have t := (edge (safe path).1 hi (safe path).2.1).1
  simp only [validStep, Bool.and_eq_true, decide_eq_true_eq] at t
  exact t.1.1.1.1.1

def finalTest (a b : Nat) : Bool :=
  let z := atRow finish a b
  z == 0 || ((a < 2 || (16 ≤ val z 0 && 12 ≤ val z 1 && 31 ≤ val z 2)) &&
              (a < 3 || 34 ≤ val z 3) && (b < 2 || 34 ≤ val z 4))

theorem terminal :
    ((List.range 4).all fun a => (List.range 3).all (finalTest a)) = true := by
  decide +kernel

/-- All complete fresh clockwise square histories ending in phase one.
The age starts at one on the first internally entered multiple of five at 0.
It advances at every subsequent multiple of five there. -/
theorem fifth {c : Count} (path : Path finish c) :
    (2 ≤ c.age → 8 ≤ c.Q ∧ 2*c.hits+4 ≤ c.Q ∧ 23 ≤ 3*c.m0+4*c.m2) ∧
    (3 ≤ c.age → 26 ≤ 2*c.m0+2*c.Q+c.q0+3*c.sides) ∧
    (2 ≤ c.hits → 26 ≤ 3*c.m0+2*c.m1+2*c.m2) := by
  have h := (safe path).2
  have t := List.all_eq_true.mp (List.all_eq_true.mp terminal
    (min 3 c.age) (List.mem_range.mpr (by omega)))
    (min 2 c.hits) (List.mem_range.mpr (by omega))
  simp only [finalTest, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at t
  unfold holds row at h
  omega

#print axioms fifth
end Fifth
