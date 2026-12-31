import Corner.Replay
namespace TurmiteLean.EvenDilation.Corner
open TurmiteLean.Highways
set_option maxHeartbeats 2000000


def blank0 : Cell → Nat := fun _ => 0
noncomputable def T (w : Word) := returnTime w blank0
noncomputable def field (w : Word) := board w blank0
def base (w : Word) (t : Nat) := ant w blank0 1 (by decide) t

theorem good (w : Word) : Admissible w blank0 :=
  uniform_start w 0 (by have := length_pos w; omega)

noncomputable def label (w : Word) (i : Nat) :=
  stampOf (2*w.turns.length) (field w i a) (field w i b)
    (field w (i+1) a) (field w (i+1) b)

def Sound (w : Word) (z : Tape) (t : Nat) : Prop :=
  sample z = base w t ∧
  (∃ i, T w i ≤ t ∧ t < T w (i+1) ∧ z.i = field w i a ∧ z.j = field w i b) ∧
  ∀ k, z.mask.testBit k = true → ∃ i, T w (i+1) ≤ t ∧ label w i = k

theorem initialSound (w : Word) : Sound w zero 0 := by
  refine ⟨startSample,⟨0,Nat.le_refl _,?_,rfl,rfl⟩,?_⟩
  · have := lapLength_pos (good w) 0
    simpa [T,returnTime] using this
  · simp [zero]

theorem returnStep (w : Word) {t i : Nat} (lo : T w i ≤ t) (hi : t < T w (i+1)) :
    pose (base w (t+1)) = home ↔ t+1 = T w (i+1) := by
  unfold T at lo hi ⊢
  rw [returnTime] at hi ⊢
  let q := t+1-returnTime w blank0 i
  have eq : t+1 = returnTime w blank0 i + q := by unfold q; omega
  have h := (laps (good w) i).2.2.2.1 q (by omega)
  unfold base
  rw [eq,h]; omega

theorem bookkeeping (w : Word) (z : Tape) :
    let u := advance w z
    if pose (sample u) = home then
      u.i = (sample u).symbols a ∧ u.j = (sample u).symbols b ∧
      u.mask = z.mask ||| 2^(stampOf (2*w.turns.length) z.i z.j u.i u.j)
    else u.i = z.i ∧ u.j = z.j ∧ u.mask = z.mask := by
  have len : (doubled w).turns.length = 2*w.turns.length := length_dilate w _ _
  unfold advance; dsimp only
  split <;> rename_i e <;> simp only [pose,sample,e,ite_true,ite_false]
  · exact ⟨rfl,rfl,by rw [len]⟩
  · exact ⟨trivial,trivial,trivial⟩

theorem nextSound (w : Word) (size : (doubled w).turns.length ≤ 8)
    {z : Tape} {t : Nat} (ih : Sound w z t) (h : (advance w z).ok = true) :
    Sound w (advance w z) (t+1) := by
  obtain ⟨hs,⟨i,lo,hi,ia,jb⟩,prev⟩ := ih
  have stepEq : sample (advance w z) = base w (t+1) := by
    rw [stepSample w size z (okStep w z h).2,hs]
    rfl
  refine ⟨stepEq,?_⟩
  have log := bookkeeping w z
  dsimp only at log
  rw [stepEq] at log
  have eq := returnStep w lo hi
  by_cases H : pose (base w (t+1)) = home
  · rw [ite_eq_left H] at log
    have atT := eq.mp H
    have sta : base w (t+1) = start (field w (i+1)) := by
      rw [atT]; exact base_at_return (good w) (i+1)
    rw [sta] at log
    obtain ⟨ai,bj,mask⟩ := log
    change (advance w z).i = field w (i+1) a at ai
    change (advance w z).j = field w (i+1) b at bj
    refine ⟨⟨i+1,by omega,?_,ai,bj⟩,?_⟩
    · rw [atT]; unfold T; conv => rhs; rw [returnTime]
      have := lapLength_pos (good w) (i+1); omega
    · intro k hk
      rw [mask,ai,bj,ia,jb,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
      rcases hk with old|new
      · obtain ⟨l,u,v⟩ := prev k old; exact ⟨l,by omega,v⟩
      · exact ⟨i,by omega,new⟩
  · rw [ite_eq_right H] at log
    have ne := mt eq.mpr H
    exact ⟨⟨i,by omega,by omega,log.1.trans ia,log.2.1.trans jb⟩,
      fun k hk => by
        rw [log.2.2] at hk
        obtain ⟨l,u,v⟩ := prev k hk
        exact ⟨l,by omega,v⟩⟩

theorem replaySound (w : Word) (size : (doubled w).turns.length ≤ 8) (t : Nat)
    (h : (march w zero t).ok = true) : Sound w (march w zero t) t := by
  induction t with
  | zero => exact initialSound w
  | succ t ih => exact nextSound w size (ih (okStep w _ h).1) h

theorem appendMarch (w : Word) (z : Tape) (i j : Nat) :
    march w z (i+j) = march w (march w z i) j := by
  induction j with
  | zero => rfl
  | succ _ ih => exact congrArg (advance w) ih

end TurmiteLean.EvenDilation.Corner

