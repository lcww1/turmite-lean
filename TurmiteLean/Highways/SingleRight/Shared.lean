import TurmiteLean.Highways.SingleRight.LocalTransfer
import TurmiteLean.Highways.SingleRight.QuickSound

/-!
# Sharing a comparison after two trajectories split

Check both signatures at every transition. Only the source chooses a
winner. The destination uses that index with its own values and clock.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Quick.Shared

open Interval

def pick (v : Four) : Index :=
  if v.a ≤ v.b ∧ v.a ≤ v.c ∧ v.a ≤ v.d then .a
  else if v.b ≤ v.c ∧ v.b ≤ v.d then .b
  else if v.c ≤ v.d then .c else .d

theorem picked (v : Four) : Wins v (pick v) := by
  unfold pick
  split <;> (try split) <;> (try split) <;> simp only [Wins] <;> omega

def useIndex (m : Nat) (x : Grid) (i : Index) :=
  hop (place m x (formula (m+1) x.h (view m x) i))

theorem byIndex {m : Nat} {x : Grid} {i : Index} (known : Wins (view m x) i) :
    useIndex m x i = advance m x := by
  rw [useIndex,← compute known]
  rfl

def check (m n : Nat) (done : Grid → Grid → Bool) : Nat → Grid → Grid → Bool
  | 0, x, y => x.ok && y.ok && done x y
  | t+1, x, y =>
    let v := view m x
    let w := view n y
    let i := pick v
    decide (v.d = m+1 ∧ w.d = n+1 ∧ signature m v = signature n w) &&
      check m n done t (useIndex m x i) (useIndex n y i)

def Matches (m n : Nat) (x y : Grid) :=
  signature m (view m x) = signature n (view n y) ∧
  ∃ i, Wins (view m x) i ∧ Wins (view n y) i

variable {m n o t : Nat} {x y : Grid} {done : Grid → Grid → Bool}

private theorem before (good : check m n done t x y = true) : x.ok = true ∧ y.ok = true := by
  induction t generalizing x y with
  | zero => simp only [check,Bool.and_eq_true] at good; exact good.1
  | succ t ih =>
    simp only [check,Bool.and_eq_true] at good
    obtain ⟨a,b⟩ := ih good.2
    unfold useIndex at a b
    have ha := hop_ok a
    have hb := hop_ok b
    exact ⟨ha,hb⟩

theorem sound (hm : m+1 < 4096) (hn : n+1 < 4096)
    (a : Exact m o x) (b : Exact n o y) (good : check m n done t x y = true) :
    (iterate m t x).ok = true ∧ (iterate n t y).ok = true ∧
    done (iterate m t x) (iterate n t y) = true ∧
    ∀ j, j < t → Matches m n (iterate m j x) (iterate n j y) := by
  induction t generalizing x y with
  | zero =>
    simp only [check,Bool.and_eq_true] at good
    exact ⟨good.1.1,good.1.2,good.2,fun j h => by omega⟩
  | succ t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨⟨d,e,key⟩,next⟩ := good
    have w := picked (view m x)
    have v := transfer (view_bound a.valid) (view_bound b.valid) d e key w
    rw [byIndex w,byIndex v] at next
    obtain ⟨u,r⟩ := before next
    obtain ⟨ox,oy,post,h⟩ := ih (a.advanced hm u) (b.advanced hn r) next
    refine ⟨ox,oy,post,?_⟩
    intro j lt
    cases j with
    | zero => exact ⟨key,_,w,v⟩
    | succ j => exact h j (by omega)

end TurmiteLean.Highways.SingleRight.KernelMachine.Quick.Shared
