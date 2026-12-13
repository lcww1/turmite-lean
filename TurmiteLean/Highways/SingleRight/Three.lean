import TurmiteLean.Highways.SingleRight.Reduced
import TurmiteLean.Highways.SingleRight.Checked143
import TurmiteLean.Highways.SingleRight.Checked283

/-! The three exceptional orbits, and what remains to exclude any others. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open Compression

theorem three (n : Nat) (e : n = 65 ∨ n = 143 ∨ n = 283) :
    HasPeriod (n-2) (80*n-68) ∧ ¬ StandardPath n := by
  have p := exceptional_row Checked143.recorded Checked283.recorded n e
  refine ⟨p,?_⟩
  rintro ⟨_,_,q⟩
  have := bound p (by omega : 0 < 56*n-52) q
  omega

theorem known (n : Nat) (hn : 7 ≤ n)
    (h : 690 ≤ n ∨ pending n = false) : HasPeriod (n-2) (predicted n) := by
  unfold predicted
  split
  · rename_i he
    simp [exceptional] at he
    exact (three n (by omega)).1
  · rename_i he
    simp [exceptional] at he
    exact proved_ordinary n hn (by omega) h

/-- The sole remaining input concerns finite observations at the ordinary lengths. -/
theorem classification (observed : OrdinaryObservations)
    (n : Nat) (hn : 7 ≤ n) : HasPeriod (n-2) (predicted n) :=
  reduced observed Checked143.recorded Checked283.recorded n hn

theorem iff_exception (observed : OrdinaryObservations) (n : Nat) (hn : 7 ≤ n) :
    ¬ StandardPath n ↔ n = 65 ∨ n = 143 ∨ n = 283 := by
  rw [standard_iff hn (classification observed n hn)]
  omega


theorem no_first (n : Nat) (e : n = 65 ∨ n = 143 ∨ n = 283)
    (t : Nat) (d : Split (n-2)) (F : Frame) :
    ¬ Entry d F (orbit (word (n-2)) t) := by
  intro h
  have event := period h
  rw [show n-2+2 = n by omega] at event
  apply (three n e).2
  refine ⟨t,twice F.unit,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  have eq := event.path j (Nat.zero_le _)
  rw [← orbit_tail] at eq
  simpa only [Nat.add_assoc] using eq

theorem no_second (n : Nat) (hn : 7 ≤ n)
    (ord : n ≠ 65 ∧ n ≠ 143 ∧ n ≠ 283) (h : 690 ≤ n ∨ pending n = false)
    (t : Nat) (d : Second.Split (n-2)) (F : Frame) :
    ¬ Second.Entry d F (orbit (word (n-2)) t) := by
  intro e
  have q := Second.from_blank t e
  rw [show n-2+2 = n by omega] at q
  have other : HasPeriod (n-2) (80*n-68) := ⟨_,_,q⟩
  have := unique (proved_ordinary n hn ord h) other
  omega

theorem remaining_spec (n : Nat) :
    n ∈ remaining ↔ (7 ≤ n ∧ n < 690) ∧ pending n = true := by
  unfold remaining
  rw [(lengths Ledger.checked).1,List.mem_filter,List.mem_range'_1]

theorem distinct_remaining : remaining.Nodup := by
  unfold remaining
  rw [(lengths Ledger.checked).1]
  exact (List.nodup_range' _).filter _

/-- Unconditional finite exhaustion of the possible failures of the proposed
classification. Includes arbitrary later times and displacements in HasPeriod. -/
theorem failure_location (n : Nat) (hn : 7 ≤ n) (h : ¬ HasPeriod (n-2) (predicted n)) :
    n ∈ remaining := by
  rw [remaining_spec]
  have lt : n < 690 := Nat.lt_of_not_ge (fun ge => h (known n hn (.inl ge)))
  have need : pending n ≠ false := fun e => h (known n hn (.inr e))
  exact ⟨⟨hn,lt⟩,by cases h : pending n with
    | false => exact False.elim (need h)
    | true => rfl⟩

/-- Only the original law is needed at the remaining lengths. In particular,
this direction does not require reproducing the ledger's sufficient clocks. -/
theorem finite_iff :
    (∀ n, 7 ≤ n → HasPeriod (n-2) (predicted n)) ↔
    (∀ n ∈ remaining, HasPeriod (n-2) (56*n-52)) := by
  have eq (n : Nat) (mem : n ∈ remaining) : predicted n = 56*n-52 := by
    have p := ((remaining_spec n).mp mem).2
    simp [pending] at p
    unfold predicted
    split
    · rename_i e
      simp [e] at p
    · rfl
  constructor
  · intro all n mem
    rw [← eq n mem]
    exact all n ((remaining_spec n).mp mem).1.1
  · intro rest n hn
    by_cases had : HasPeriod (n-2) (predicted n)
    · exact had
    have mem := failure_location n hn had
    rw [eq n mem]
    exact rest n mem

end TurmiteLean.Highways.SingleRight.Blank
