import TurmiteLean.Highways.SingleRight.Ledger

/-! Which measurements are actually needed? A proof for one length never
uses observations for a different length. The least period is unique even
if two witnesses give unrelated phases and different translations. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open Compression

def StandardPath (n : Nat) : Prop :=
  ∃ t D, PathFrom (orbit (word (n-2))) t (56*n-52) D

theorem translates {m p : Nat} (h : HasPeriod m p) :
    ∃ t D, PathFrom (orbit (word m)) t p D := by
  obtain ⟨t,d,g⟩ := h
  refine ⟨t,d,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  simpa only [Nat.add_assoc] using g.events.path j (Nat.zero_le _)

theorem bound {m p q : Nat} {t : Nat} {D : Cell} (h : HasPeriod m p)
    (pos : 0 < q) (other : PathFrom (orbit (word m)) t q D) : p ≤ q := by
  obtain ⟨s,d,g⟩ := h
  apply g.least t q D pos
  intro i hi
  dsimp only
  rw [← Nat.add_assoc]
  exact other _ (by omega)

theorem unique {m p q : Nat} (a : HasPeriod m p) (b : HasPeriod m q) : p = q := by
  obtain ⟨_,_,hp⟩ := translates a
  obtain ⟨_,_,hq⟩ := translates b
  have pp : 0 < p := by obtain ⟨_,_,g⟩ := a; exact g.positive
  have pq : 0 < q := by obtain ⟨_,_,g⟩ := b; exact g.positive
  exact Nat.le_antisymm (bound a pq hq) (bound b pp hp)

theorem standard_iff {n : Nat} (lo : 7 ≤ n) (h : HasPeriod (n-2) (predicted n)) :
    StandardPath n ↔ n ≠ 65 ∧ n ≠ 143 ∧ n ≠ 283 := by
  constructor
  · rintro ⟨_,_,e⟩
    have le := bound h (by omega : 0 < 56*n-52) e
    unfold predicted at le
    split at le
    · omega
    · rename_i no
      simp [exceptional] at no
      exact ⟨no.1.1,no.1.2,no.2⟩
  · intro no
    have he : exceptional n = false := by simp [exceptional,no.1,no.2.1,no.2.2]
    simp only [predicted,he,Bool.false_eq_true,↓reduceIte] at h
    exact translates h

theorem single_row {start : Nat} {ws : List Compression.Reading} (ok : checkRows start ws = true)
    (n : Nat) (lo : start ≤ n) (hi : n < 690)
    (obs : ∀ w ∈ ws, w.n = n → w.Recorded) :
    HasPeriod (n-2) (predicted n) := by
  induction ws generalizing start with
  | nil => simp [checkRows] at ok; omega
  | cons w ws ih =>
    simp only [checkRows,Bool.and_eq_true,beq_iff_eq] at ok
    by_cases h : start = n
    · have eq := ok.1.1.trans h
      obtain ⟨hp,hh⟩ := w.sound ok.1.2 (obs w (by simp) eq)
      rw [← eq,← hp]
      exact ⟨_,_,hh⟩
    · exact ih ok.2 (by omega) (fun r a => obs r (List.mem_cons_of_mem _ a))

/-- There is exactly one row for each finite length in the ledger. -/
theorem lengths {ws : List Compression.Reading} {start : Nat} (ok : checkRows start ws = true) :
    ws.map Compression.Reading.n = List.range' start (690-start) ∧ start ≤ 690 := by
  induction ws generalizing start with
  | nil => simp [checkRows] at ok; subst start; exact ⟨rfl,by decide⟩
  | cons w ws ih =>
    simp only [checkRows,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨h,le⟩ := ih ok.2
    refine ⟨?_,by omega⟩
    rw [List.map_cons,ok.1.1,h,show 690-start = (690-(start+1))+1 by omega]
    rfl

end TurmiteLean.Highways.SingleRight.Blank
