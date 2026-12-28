import Signals
/-!
A return-count criterion for shifted phase one. The reverse implication
uses the earlier broad-crossings theorem and the inward clock estimate.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Filter Asymptotics Budget

noncomputable def passed (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => passed t d + if pressure (d+1) t ≤ crossesRing d t then 1 else 0

def Frequent : Prop := ∃ k a : ℕ, ∀ t, First t → R t ≤ k * passed t (R t) + a

def Sparse : Prop := ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, ∃ a : ℕ, ∀ t, First t →
    a < R t → ∀ d < R t/k, m * pressure (d+1) t ≤ crossesRing d t

theorem comparison (t j : ℕ) : passed t j ≤ tally 4 4 t j := by
  induction j with
  | zero => exact le_rfl
  | succ d ih =>
    rw [passed,tally]
    split
    · next u =>
      have e : Paid 4 4 d t := by
        unfold Paid
        have := count_bound (d+1) t
        omega
      rw [ite_eq_left e];omega
    · omega

theorem enough (h : Frequent) : Many := by
  obtain ⟨k,a,u⟩ := h
  exact ⟨4,4,k,a,fun t ht => (u t ht).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left k (comparison t (R t))) _)⟩

theorem sparse_of_broad (h : Broad) : Sparse := by
  obtain ⟨k,b,hk,u⟩ := h
  refine ⟨2*k,by omega,fun m => ⟨b+2+2*k*(500*m),fun t ht large d hd => ?_⟩⟩
  have big : 14 ≤ area t := by
    unfold area
    have r : 5 ≤ 2*R t+1 := by omega
    exact le_trans (by decide : 14 ≤ 5^2) (Nat.pow_le_pow_left r _)
  have v := Nat.mul_div_le (R t) (2*k)
  have w := Nat.mul_le_mul_left (2*k) hd.le
  have l : (2*k)*d ≤ R t := w.trans v
  have space : d + 500*m ≤ R t/k := by
    rw [Nat.le_div_iff_mul_le hk, Nat.add_mul]
    rw [Nat.mul_assoc, Nat.mul_comm k d] at l
    rw [Nat.mul_assoc 2 k (500*m),Nat.mul_comm k (500*m)] at large
    omega
  have s := inward big (u t ht (by omega)) d (500*m) space
  rw [Nat.mul_assoc] at s
  have := rise d t
  exact (Nat.mul_le_mul_left m (count_size _ _)).trans (by omega)

theorem full {t j : ℕ} (h : ∀ d < j, pressure (d+1) t ≤ crossesRing d t) :
    passed t j = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [passed,ite_eq_left (h _ (by omega)),ih (fun d hd => h d (by omega))]

theorem frequent (h : Sparse) : Frequent := by
  obtain ⟨k,hk,v⟩ := h
  obtain ⟨a,u⟩ := v 1
  refine ⟨k,k+a,fun t ht => ?_⟩
  by_cases big : a < R t
  · have p : ∀ d < R t/k, pressure (d+1) t ≤ crossesRing d t := by
      intro d hd
      simpa using u t ht big d hd
    have le : R t/k ≤ passed t (R t) := by
      have g : ∀ n, R t/k ≤ passed t (R t/k+n) := by
        intro n
        induction n with
        | zero => exact (full p).ge
        | succ n ih =>
          rw [← Nat.add_assoc,passed]
          omega
      have z := g (R t-R t/k)
      rwa [Nat.add_sub_of_le (Nat.div_le_self _ _)] at z
    have := Nat.mod_add_div (R t) k
    have := Nat.mod_lt (R t) hk
    have := Nat.mul_le_mul_left k le
    omega
  · omega

theorem return_iff : Frequent ↔
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  ⟨fun h => budget_iff.mp (enough h),
   fun h => frequent (sparse_of_broad (broad_of_upper h.1))⟩

theorem sparse_iff : Sparse ↔ Frequent :=
  ⟨frequent,fun h => sparse_of_broad (broad_of_upper (return_iff.mp h).1)⟩

end TurmiteLean.Highways.PhaseOne.Returns
