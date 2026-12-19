import TurmiteLean.Highways.SingleRight.Tail

/-!
# A finite reduction of the blank-start classification

The computational obligations are exposed in the types. The large
executions have been checked by programs outside Lean's kernel.
No statement assigning their results is postulated here.
-/

namespace TurmiteLean.Highways.SingleRight.Compression

def exceptional (n : Nat) : Bool := n == 65 || n == 143 || n == 283

def predicted (n : Nat) := if exceptional n then 80*n-68 else 56*n-52

/-- A local entrance on the state at the end of a finite replay.
Both entry predicates have finite tests for any complete support cover. -/
def Acceptance (m : Nat) (s : State) : Prop :=
  if exceptional (m+2) then ∃ (d : Second.Split m) (F : Frame), Second.Entry d F s
  else ∃ (d : Split m) (F : Frame), d ≠ d.flip ∧ Entry d F s

def FiniteRow (m : Nat) : Prop :=
  ∃ s : Board, Reached ⟨m,0⟩ s ∧ Acceptance m (s.state m 0)

def FiniteTable : Prop := ∀ m, 5 ≤ m → m < 688 → FiniteRow m

def HasPeriod (m p : Nat) : Prop :=
  ∃ (t : Nat) (D : Cell), Highway (fun i => orbit (word m) (t+i)) p D

theorem row_sound {m : Nat} (cert : FiniteRow m) :
    HasPeriod m (predicted (m+2)) := by
  obtain ⟨s,run,h⟩ := cert
  have eq := run.sound 0
  simp only [Line.atK,Nat.mul_zero,Nat.add_zero] at eq
  unfold Acceptance at h
  rw [← eq] at h
  unfold predicted
  split at h
  · rename_i he
    obtain ⟨d,F,entry⟩ := h
    simp only [he, ↓reduceIte]
    exact ⟨_,_,Second.from_blank _ entry⟩
  · rename_i he
    obtain ⟨d,F,ne,entry⟩ := h
    simp only [he]
    exact ⟨s.clock.base,twice F.unit,by rw [orbit_tail]; exact least_period entry ne⟩

/-- The remaining inputs are 683 finite replays and one affine replay. -/
theorem classification (table : FiniteTable) (large : TailCertificate)
    (n : Nat) (hn : 7 ≤ n) :
    HasPeriod (n-2) (predicted n) := by
  by_cases small : n < 690
  · have h := row_sound (table (n-2) (by omega) (by omega))
    rwa [show n-2+2 = n by omega] at h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
    have he : exceptional (690+k) = false := by
      simp [exceptional]
      omega
    rw [show 690+k-2 = 688+k by omega]
    simp only [predicted, he, Bool.false_eq_true, ↓reduceIte]
    exact ⟨47448890655 + 68768320*k, (-2,-2), tail large k⟩

/-- Only the length-65 replay is needed to refute the universal law.
This excludes *any* later positional translation with lag 3588. -/
theorem refutation (cert : FiniteRow 63) (start : Nat) (D : Cell) :
    ¬ PathFrom (orbit (word 63)) start 3588 D := by
  have h : HasPeriod 63 5132 := row_sound cert
  obtain ⟨t,_,highway⟩ := h
  intro other
  have cmp := highway.least start 3588 D (by decide) (by
    intro i hi
    dsimp only
    rw [← Nat.add_assoc]
    exact other _ (by omega))
  contradiction

end TurmiteLean.Highways.SingleRight.Compression
