import Witness
import Pair
namespace Fifth
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

-- Three final phases one and the predecessor of 0 at phase two.
def mixed := 281 -- 2111 in base five, least significant digit first

def anyTest (p a b : Nat) : Bool :=
  let z := atRow p a b
  z == 0 || ((a < 2 || (14 ≤ val z 0 && 11 ≤ val z 1 && 20 ≤ val z 2)) &&
              (a < 3 || 27 ≤ val z 3) && (b < 2 || 22 ≤ val z 4) &&
              (p != mixed || a < 2 || 28 ≤ val z 2))

def allEnds (p : Nat) : Bool :=
  (List.range 4).all fun a => (List.range 3).all (anyTest p a)

theorem testEnds : (List.range 625).all allEnds = true := by decide +kernel

theorem arbitrary {p : Nat} {c : Count} (path : Path p c) :
    (2 ≤ c.age → 6 ≤ c.Q ∧ 2*c.hits+3 ≤ c.Q ∧ 12 ≤ 3*c.m0+4*c.m2) ∧
    (3 ≤ c.age → 19 ≤ 2*c.m0+2*c.Q+c.q0+3*c.sides) ∧
    (2 ≤ c.hits → 14 ≤ 3*c.m0+2*c.m1+2*c.m2) ∧
    (p = mixed → 2 ≤ c.age → 20 ≤ 3*c.m0+4*c.m2) := by
  obtain ⟨hp,h⟩ := safe path
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp testEnds p
    (List.mem_range.mpr hp)) (min 3 c.age) (List.mem_range.mpr (by omega)))
    (min 2 c.hits) (List.mem_range.mpr (by omega))
  simp only [anyTest, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at t
  unfold holds row at h
  omega

theorem arbitrarySharp (i : Nat) (hi : 1 ≤ i) :
    ∃ p c, Path p c ∧ 2 ≤ c.age ∧ c.hits = i ∧ c.Q = max 6 (2*i+3) := by
  match i with
  | 0 => omega
  | 1 =>
    exact ⟨_,_,follow (w:=[0,0,0,0,3,0,0,0,0,0]) Path.nil (by decide +kernel),by decide +kernel⟩
  | n+2 =>
    have path := follow (w:=[2,0,0,3]) (pump n) (by decide +kernel)
    rw [shift _ n (by decide +kernel)] at path
    have e : play mid.1 mid.2 [2,0,0,3] = (35,⟨2,2,7,5,0,4,3,2⟩) := by decide +kernel
    rw [e] at path
    refine ⟨_,_,path,?_⟩
    simp only [more]
    omega

theorem mixedPair {k : Nat} {a b : Count} (u : Path finish a) (v : Path mixed b)
    (h : cover k a b) (hk : 2 ≤ k) :
    23 ≤ 3*a.m0+4*a.m2 ∨ 20 ≤ 3*b.m0+4*b.m2 := by
  have x := (fifth u).1
  have y := (arbitrary v).2.2.2 rfl
  unfold cover at h
  omega

#print axioms arbitrary
#print axioms arbitrarySharp
#print axioms mixedPair
end Fifth
