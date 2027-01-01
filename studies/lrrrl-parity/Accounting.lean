import Block
namespace Parity

variable (cert : Segment 0 78125)
include cert in
theorem edgeCheck {m i : Nat} (h : valid m = true) (hi : i ∈ entries) :
    checkEdge m i = true := by
  have lm : m < 78125 := by
    simp [valid] at h
    exact h.1.1
  have v := cert m (Nat.zero_le _) lm
  simp only [checkRow, h, Bool.not_true, Bool.false_or] at v
  exact List.all_eq_true.mp v i hi

include cert in
theorem localStep {m i : Nat} (h : valid m = true) (hi : i ∈ entries) :
    (group m i).done = true ∧ valid (group m i).m = true ∧
      account m (group m i).m (group m i).t := by
  have a := edgeCheck cert h hi
  simp only [checkEdge, Bool.and_eq_true,decide_eq_true_eq] at a
  exact ⟨a.1.1.1.1, a.1.1.1.2, a.1.1.2⟩

include cert in
theorem invariant {m : Nat} {t : Tally} (path : Path 0 m t) :
    valid m = true ∧ account 0 m t := by
  induction path with
  | nil => exact ⟨by decide, by decide⟩
  | @snoc m t i _ hi ih =>
    obtain ⟨_,h,step⟩ := localStep cert ih.1 hi
    refine ⟨h,?_⟩
    have old := ih.2
    simp only [account, plus, Tally.far, Tally.sides] at old step ⊢
    constructor <;> omega

include cert in
theorem totals {k : Nat} {t : Tally} (path : Path 0 finish t)
    (bal : balanced k t) :
    t.skips = 6*k + 2*t.opp ∧ t.cost = 6 + 2*t.opp := by
  have eq := (invariant cert path).2
  unfold account at eq
  unfold balanced at bal
  have p0 : potP 0 = 0 := by decide
  have q0 : potQ 0 = 0 := by decide
  have pf : potP finish = 6 := by decide
  have qf : potQ finish = 0 := by decide
  omega

theorem equal_balanced {k : Nat} {t : Tally} (h : equalCounts k t) :
    balanced k t := by
  unfold equalCounts at h
  simp only [balanced, Tally.sides, Tally.far]
  omega

end Parity
