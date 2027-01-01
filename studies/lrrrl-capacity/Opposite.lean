import Checked
namespace Corners

def Safe (p : Nat) (c : Count) : Prop :=
  let z := row p c.tag
  p < 625 ∧ c.tag < 16 ∧ z ≠ 0 ∧ bucket c.tag = min 2 c.h ∧
    val z 0 + 2*c.h ≤ 8+c.x+c.y ∧ val z 1 ≤ 3*c.x+4*c.y ∧ val z 2 ≤ 4*c.x+3*c.y

theorem extend {p i : Nat} {c : Count} (a : Safe p c) (b : i ∈ entries) :
    ok (run p i) = true ∧ Safe (run p i).p (add c (run p i)) := by
  simp only [Safe] at a
  have h := List.all_eq_true.mp (checked p (Nat.zero_le _) a.1) c.tag
    (List.mem_range.mpr a.2.1)
  simp only [check, Bool.or_eq_true, beq_iff_eq, a.2.2.1, false_or] at h
  have e := List.all_eq_true.mp h i b
  simp only [checkEdge, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at e
  have o := e.1.1.1.1.1.1
  refine ⟨o,?_⟩
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at o
  simp only [Safe,add]
  exact ⟨o.1.1.1.1.2,e.1.1.1.1.1.2,e.1.1.1.1.2,by omega,by omega,by omega,by omega⟩

theorem safe {p c} (h : Path p c) : Safe p c := by
  induction h with
  | nil => unfold Safe; decide +kernel
  | snoc _ b ih => exact (extend ih b).2

theorem terminates {p c i} (h : Path p c) (b : i ∈ entries) : (run p i).done = true := by
  have a := (extend (safe h) b).1
  simp only [ok, Bool.and_eq_true] at a
  exact a.1.1.1.1.1

-- Read off the final rows. Tags 4 and 8 describe one hit already superseded.
def terminal (t : Nat) : Bool :=
  let z := row finish t
  z == 0 || (recent t ≤ bucket t &&
    (bucket t == 0 || 12 ≤ val z 0) &&
    (bucket t != 2 || recent t != 0 || 14 ≤ val z 0) &&
    (bucket t != 1 || recent t != 0 ||
      ((23 ≤ val z 1 && 19 ≤ val z 2) || (19 ≤ val z 1 && 23 ≤ val z 2))))

theorem finals : (List.range 16).all terminal = true := by decide +kernel

structure Bounds (c : Count) : Prop where
  recent_le : recent c.tag ≤ c.h
  total : 0 < c.h → 2*c.h+4 ≤ c.x+c.y
  early : 2 ≤ c.early → 2*c.early+6 ≤ c.x+c.y
  exceptional : 0 < c.early → c.x+c.y = 6 →
    (c.x = 1 ∧ c.y = 5) ∨ (c.x = 5 ∧ c.y = 1)

theorem opposite {c : Count} (h : Path finish c) : Bounds c := by
  have a := safe h
  simp only [Safe] at a
  have e := List.all_eq_true.mp finals c.tag (List.mem_range.mpr a.2.1)
  simp only [terminal,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,a.2.2.1,false_or] at e
  constructor
  · omega
  · omega
  · unfold Count.early
    omega
  · unfold Count.early
    omega

def cap (early : Bool) (x y : Nat) :=
  if early then
    if x+y < 6 ∨ (x+y = 6 ∧ x ≠ 1 ∧ y ≠ 1) then 0 else max 1 ((x+y-6)/2)
  else (x+y-4)/2

def score (early : Bool) (c : Count) := if early then c.early else c.h

theorem ceiling {c : Count} (h : Path finish c) (early : Bool) :
    score early c ≤ cap early c.x c.y := by
  obtain ⟨_,a,b,d⟩ := opposite h
  have le : c.early ≤ c.h := Nat.sub_le _ _
  cases early
  · simp [score,cap]
    omega
  · simp only [score,cap,ite_true]
    split <;> omega

#print axioms terminates
#print axioms opposite
#print axioms ceiling
end Corners
