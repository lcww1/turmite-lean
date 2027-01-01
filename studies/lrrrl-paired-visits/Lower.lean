import Certificate
namespace PairLaw

theorem track {T n s t h e q} (ok : Part T n 0 n) (r : Run s t h e q) (endEq : t = finish)
    (j a b : Nat) (hj : j < n) (hs : state (T j) = s)
    (ha : H (T j) = min 3 a) (hb : E (T j) = min 3 b) :
    1 + extra (min 3 (a+h)) (min 3 (b+e)) + 2*(h+e) ≤ price (T j)+q := by
  induction r generalizing j a b with
  | nil s =>
    have v := ok j (Nat.zero_le _) hj
    simp only [test, Bool.and_eq_true,hs,endEq,beq_self_eq_true,Bool.not_true,Bool.false_or,
      decide_eq_true_eq,ha,hb] at v
    simpa using v.1
  | @step s u i h e q hi al _ ih =>
    have v := ok j (Nat.zero_le _) hj
    simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range] at v
    have g := v.2 i hi
    simp only [edge,hs,al,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,ha,hb] at g
    obtain ⟨⟨⟨⟨k,z⟩,l⟩,m⟩,p⟩ := g
    have w := ih endEq _ (a+fifth s i) (b+sixth s i) k z (by rw [l]; omega) (by rw [m]; omega)
    rw [←Nat.add_assoc a, ←Nat.add_assoc b]
    omega

theorem lower {h e q} (r : Run start finish h e q) : cost h e ≤ q := by
  have v := track checked r rfl 0 0 0 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have pr : price (tab 0) = 1 := by decide +kernel
  rw [pr, Nat.zero_add, Nat.zero_add] at v
  unfold cost
  omega

#print axioms lower
end PairLaw
