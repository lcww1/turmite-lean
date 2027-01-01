import Accounting
import Sound

namespace Parity
theorem begins : (row 0).testBit (index 0 0 0 0) = true := by decide +kernel
theorem excludes :
    (row finish).testBit (index 6 0 1 0) = false ∧
    (row finish).testBit (index 6 0 2 0) = false ∧
    (row finish).testBit (index 8 1 2 0) = false := by decide +kernel
def tracked (m : Nat) (a : Tally) : Prop :=
  a.cost ≤ 8 → a.opp ≤ 1 →
    (row m).testBit (index a.cost a.opp (cls a.c) (diff a)) = true

theorem cls_add (v w : Nat) : cls (v+w) = cls (cls v + w) := by
  simp only [cls, beq_iff_eq]
  by_cases h : v = 0
  · subst v; simp
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

theorem diff_add (v w : Tally) : diff (plus v w) = (diff v + diff w)%6 := by
  simp only [diff, plus, Tally.far]
  omega

variable (cert : Segment 0 78125)
include cert in
theorem keep {m i : Nat} {a : Tally} (validStart : valid m = true)
    (hi : i ∈ entries) (prev : tracked m a) :
    tracked (group m i).m (plus a (group m i).t) := by
  intro hp hd
  simp only [plus] at hp hd
  have mem := prev (by omega) (by omega)
  have step := edgeCheck cert validStart hi
  simp only [checkEdge, Bool.and_eq_true] at step
  have cc : cls a.c < 3 := by unfold cls; split <;> omega
  have ch : diff a < 6 := Nat.mod_lt _ (by decide)
  have hit := moveBit step.1.2 step.2 hp hd cc ch mem
  rw [diff_add]
  change (row _).testBit (index (_ + _) (_ + _) (cls (a.c + _)) _) = true
  rw [cls_add]
  exact hit

include cert in
theorem safe {m : Nat} {t : Tally} (path : Path 0 m t) : tracked m t := by
  induction path with
  | nil => intro _ _; exact begins
  | snoc u i ih => exact keep cert (invariant cert u).1 i ih

include cert in
theorem lower {k : Nat} (hk : 2 ≤ k) {t : Tally} (path : Path 0 finish t)
    (bal : balanced k t) : minimum k ≤ t.skips := by
  obtain ⟨hq,hp⟩ := totals cert path bal
  have res : diff t = 0 := by unfold diff; unfold balanced at bal; omega
  have ck := bal.1
  unfold minimum
  by_cases hd : t.opp ≤ 1
  · have hit := safe cert path (by omega) hd
    rw [res, ck, hp] at hit
    have hc : cls k = if k%2 = 0 then 2 else 1 := by
      simp only [cls, beq_iff_eq, ite_eq_right (show k ≠ 0 by omega)]
      split <;> omega
    rw [hc] at hit
    obtain ⟨odd0,even0,even1⟩ := excludes
    rcases Nat.eq_zero_or_pos t.opp with z | z
    · rw [z] at hit
      split at hit
      · exact absurd hit (by simpa using even0)
      · exact absurd hit (by simpa using odd0)
    · have e : t.opp = 1 := by omega
      rw [e] at hit
      split at hit
      · exact absurd hit (by simpa using even1)
      · split <;> omega
  · split <;> omega

end Parity
