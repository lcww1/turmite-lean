import TwoWays
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
namespace TurmiteLean.Highways.West.Repair
open Memory Short Finset

/-! The clock stops just before the final pair. v y counts all earlier
visits to (-53,y) after the given profile. Every return reads one even
and one odd row. A left pair uses the row below, a right pair the one above. -/
def hits (c : Nat) (q : Rotor) : Nat → Nat
| 0 => 0
| n+1 => hits c q n + if letter LRRLL ((c+n)%5) = q then 1 else 0

def balanced (v : Int → Nat) :=
  ∀ y : Int, y%2 = 0 →
  hits (profile y) .left (v y) = hits (profile (y-1)) .left (v (y-1)) ∧
  hits (profile y) .right (v y) = hits (profile (y+1)) .right (v (y+1))

def restores (v : Int → Nat) :=
  ∀ y : Int, -22 ≤ y → y ≤ 31 → letter LRRLL ((profile y + v y)%5) = .right

noncomputable def evenReads (v : Int → Nat) := ∑ i ∈ range 30, v (2*(i:Int)-24)

theorem mono_hits {c : Nat} {q : Rotor} : Monotone (hits c q) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [hits];omega

theorem three {n : Nat} (h : letter LRRLL ((3+n)%5) = .right) : 3 ≤ n := by
  by_contra! b
  interval_cases n <;> revert h <;> decide +kernel

theorem five {n : Nat} (h : 3 ≤ hits 1 .left n) : 5 ≤ n := by
  by_contra! b
  interval_cases n <;> revert h <;> decide +kernel

theorem following {n : Nat} (h : 2 ≤ hits 1 .right n)
    (r : letter LRRLL ((1+n)%5) = .right) : 3 ≤ hits 1 .left n := by
  by_cases b : 5 ≤ n
  · exact le_trans (show 3 ≤ hits 1 .left 5 by decide +kernel) (mono_hits b)
  have e : n < 5 := by omega
  interval_cases n <;> revert r h <;> decide +kernel

def minimum (i : Nat) := if i < 26 then 3 else if i < 29 then 5 else 1

theorem floor94 {v : Int → Nat} (b : balanced v) (r : restores v) : 94 ≤ evenReads v := by
  have inside (y : Int) (l : -22 ≤ y) (u : y ≤ 27) : 3 ≤ v y := by
    have p := r y l (by omega)
    have k : profile y = 3 := by simp [profile,l,u]
    rw [k] at p
    exact three p
  have low : 3 ≤ v (-24) := by
    have p : hits 3 .left (v (-22)) = hits 1 .left (v (-23)) := by
      have a := (b (-22) (by decide)).1
      rw [show (-22:Int)-1= -23 by decide] at a
      exact a
    have h : hits 0 .right (v (-24)) = hits 1 .right (v (-23)) := by
      have a := (b (-24) (by decide)).2
      rw [show (-24:Int)+1= -23 by decide] at a
      exact a
    have a := five (n:=v (-23)) (p ▸ (le_trans (show 3 ≤ hits 3 .left 3 by decide +kernel)
      (mono_hits (inside (-22) (by decide) (by decide)))))
    have w : 2 ≤ hits 0 .right (v (-24)) := by
      rw [h]
      exact le_trans (show 2 ≤ hits 1 .right 5 by decide +kernel) (mono_hits a)
    by_contra! k
    have u := mono_hits (c:=0) (q:=.right) (show v (-24) ≤ 2 by omega)
    exact (by decide +kernel : ¬ 2 ≤ hits 0 .right 2) (w.trans u)
  have top : 5 ≤ v 28 := by
    have p : hits 1 .left (v 28) = hits 3 .left (v 27) := (b 28 rfl).1
    apply five
    rw [p]
    exact le_trans (show 3 ≤ hits 3 .left 3 by decide +kernel) (mono_hits (inside 27 (by decide) (by decide)))
  have chain (y : Int) (e : y%2=0) (l : 28 ≤ y) (u : y ≤ 30) (k : 5 ≤ v y) :
      5 ≤ v (y+2) := by
    have col (x : Int) (a : 28 ≤ x) (c : x ≤ 32) : profile x = 1 := by
      unfold profile;split_ifs <;> omega
    have a := (b y e).2
    have c := (b (y+2) (by omega)).1
    rw [show y+2-1=y+1 by omega] at c
    have rr := r (y+1) (by omega) (by omega)
    rw [col y l (by omega), col (y+1) (by omega) (by omega)] at a
    rw [col (y+2) (by omega) (by omega),col (y+1) (by omega) (by omega)] at c
    rw [col _ (by omega) (by omega)] at rr
    apply five
    rw [c]
    apply following _ rr
    rw [← a]
    exact le_trans (show 2 ≤ hits 1 .right 5 by decide +kernel) (mono_hits k)
  have t30 : 5 ≤ v 30 := chain 28 rfl (by decide) (by decide) top
  have t32 : 5 ≤ v 32 := chain 30 rfl (by decide) (by decide) t30
  have t34 : 1 ≤ v 34 := by
    have p : hits 1 .right (v 32) = hits 0 .right (v 33) := (b 32 rfl).2
    have q : hits 0 .left (v 34) = hits 0 .left (v 33) := (b 34 rfl).1
    have a : 2 ≤ hits 0 .right (v 33) := by
      rw [← p];exact le_trans (show 2 ≤ hits 1 .right 5 by decide +kernel) (mono_hits t32)
    have m : 1 ≤ v 33 := by
      by_contra! k
      rw [show v 33 = 0 by omega,hits] at a;omega
    have e : 1 ≤ hits 0 .left (v 34) := by
      rw [q];exact le_trans (show 1 ≤ hits 0 .left 1 by decide +kernel) (mono_hits m)
    by_contra! k
    rw [show v 34 = 0 by omega,hits] at e;omega
  calc
    94 = ∑ i ∈ range 30, minimum i := by decide +kernel
    _ ≤ evenReads v := by
      apply Finset.sum_le_sum
      intro i a
      have m := mem_range.mp a
      by_cases l : i=0
      · subst i;exact low
      by_cases e : i < 26
      · rw [minimum,ite_eq_left e]
        exact inside _ (by omega) (by omega)
      interval_cases i
      · exact top
      · exact t30
      · exact t32
      · exact t34

#print axioms floor94
end TurmiteLean.Highways.West.Repair
