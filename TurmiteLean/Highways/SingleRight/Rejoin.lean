import TurmiteLean.Highways.SingleRight.SplitInputs
import TurmiteLean.Highways.SingleRight.Shared

/-! A witnessed return to local agreement after a genuine split.
Both time coordinates are in completed right turns. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Quick.Shared

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def atRight (n t : Nat) := iterate (n-2) t (start 256)

private theorem more (n i j : Nat) :
    atRight n (i+j) = iterate (n-2) j (atRight n i) :=
  chain (m := n-2) (i := i) (j := j) (a := start 256) rfl rfl

private theorem init (m : Nat) : Exact m 256 (start 256) :=
  ⟨start_valid _ _,(initial _ _).symm⟩

/-- In particular the divergence is real even though both runs later
use the same 1,896 winner decisions. -/
theorem split :
    (atRight 63 68740).h = .east ∧ (atRight 64 68740).h = .east ∧
    (atRight 63 68741).ok = true ∧ (atRight 64 68741).ok = true ∧
    (atRight 63 68741).h = .east ∧ (atRight 64 68741).h = .south := by
  rw [more 63 68740 1,more 64 68740 1]
  change (iterate 61 68740 (start 256)).h = .east ∧
    (iterate 62 68740 (start 256)).h = .east ∧
    (advance 61 (iterate 61 68740 (start 256))).ok = true ∧
    (advance 62 (iterate 62 68740 (start 256))).ok = true ∧
    (advance 61 (iterate 61 68740 (start 256))).h = .east ∧
    (advance 62 (iterate 62 68740 (start 256))).h = .south
  rw [srAt63,srAt64]
  decide +kernel

private theorem bridge {m : Nat} (hm : m+1 < 4096)
    (ok : (fast m 5191 (iterate m 68740 (start 256))).ok = true) :
    Exact m 256 (iterate m 68740 (start 256)) →
    fast m 5191 (iterate m 68740 (start 256)) = iterate m 73931 (start 256) := by
  intro e
  exact (chain (i := 68740) (j := 5191) (a := start 256) rfl (fast_eq hm e _ ok).symm).symm

def together (x y : Grid) : Prop := x.x = y.x ∧ x.y = y.y ∧ x.h = y.h

private def stop (x y : Grid) : Bool := decide (x.clock = 5051553 ∧ y.clock = 5131889)

private theorem evidence :
    (atRight 63 73931).ok = true ∧ (atRight 64 73931).ok = true ∧
    (atRight 63 73931).clock = 4918993 ∧ (atRight 64 73931).clock = 4997221 ∧
    ((atRight 63 73931).x = (atRight 64 73931).x ∧
      (atRight 63 73931).y = (atRight 64 73931).y ∧
      (atRight 63 73931).h = (atRight 64 73931).h) ∧
    check 61 62 stop 1896 (atRight 63 73931) (atRight 64 73931) = true := by
  have a : (iterate 61 68740 (start 256)).ok = true := by rw [srAt63]
  have b : (iterate 62 68740 (start 256)).ok = true := by rw [srAt64]
  have f := bridge (m := 61) (by decide) (by rw [srAt63]; decide +kernel)
    ((init _).many (by decide) _ a)
  have g := bridge (m := 62) (by decide) (by rw [srAt64]; decide +kernel)
    ((init _).many (by decide) _ b)
  unfold atRight
  simp only [show 63-2 = 61 by decide,show 64-2 = 62 by decide]
  rw [← f,← g,srAt63,srAt64]
  decide +kernel

theorem rejoined :
    (atRight 63 73931).clock = 4918993 ∧ (atRight 64 73931).clock = 4997221 ∧
    (atRight 63 75827).ok = true ∧ (atRight 64 75827).ok = true ∧
    (atRight 63 75827).clock = 5051553 ∧ (atRight 64 75827).clock = 5131889 ∧
    (∀ j, j < 1896 → Matches 61 62 (atRight 63 (73931+j)) (atRight 64 (73931+j))) ∧
    (∀ j, j ≤ 1896 → together (atRight 63 (73931+j)) (atRight 64 (73931+j))) := by
  obtain ⟨a,b,c,d,pose,good⟩ := evidence
  have l := (init 61).many (by decide) 73931 a
  have r := (init 62).many (by decide) 73931 b
  obtain ⟨ok1,ok2,post,win⟩ := sound (by decide) (by decide) l r good
  rw [more 63 73931 1896,more 64 73931 1896]
  simp only [stop,decide_eq_true_eq] at post
  refine ⟨c,d,ok1,ok2,post.1,post.2,?_,?_⟩
  · intro j hj
    rw [more 63 73931 j,more 64 73931 j]
    exact win j hj
  intro j hj
  induction j with
  | zero => exact pose
  | succ j ih =>
    obtain ⟨col,row,head⟩ := ih (by omega)
    have matchAt : Matches 61 62 (atRight 63 (73931+j)) (atRight 64 (73931+j)) := by
      rw [more 63 73931 j,more 64 73931 j]
      exact win j hj
    obtain ⟨_,i,w,v⟩ := matchAt
    rw [← Nat.add_assoc,more 63 (73931+j) 1,more 64 (73931+j) 1]
    change together (advance 61 _) (advance 62 _)
    rw [← byIndex w,← byIndex v]
    cases i <;> simp only [useIndex,together,hop,place,Interval.formula,head,col,row] <;>
      split <;> simp

end TurmiteLean.Highways.SingleRight.KernelMachine.Quick.Shared
