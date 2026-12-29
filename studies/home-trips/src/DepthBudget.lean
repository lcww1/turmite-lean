import HomePlan
/-! A fixed loss of p levels in the common home matching still forces
one paid cut in every block of p+1. Select the cut with most switches. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Finset Filter Asymptotics
open scoped Classical
variable {d t i p q K : ℕ}

theorem half (d t : ℕ) : 2 * crossesRing d t ≤ readsRing d t := by
  rw [crossesRing,readsRing,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have e := value_eq z t
  unfold value at e
  split at e <;> omega

theorem shift (d t : ℕ) :
    snapshot d t ≤ (crossesRing d t : ℤ) + snapshot (d+1) t := by
  rw [snapshot_eq,snapshot_eq,split_C,split_I]
  have := half d t
  omega

theorem beyond (a b m : ℕ) (h : ∀ j, a ≤ j → j < a+b → crossesRing j t ≤ m) :
    snapshot a t ≤ ((b*m : ℕ):ℤ) + snapshot (a+b) t := by
  induction b with
  | zero => simp
  | succ b ih =>
    have x := ih fun j u v => h j u (by omega)
    have y := h (a+b) (by omega) (by omega)
    have z := shift (a+b) t
    rw [Nat.succ_mul,← Nat.add_assoc]
    omega

def Tail (p q t : ℕ) := ∀ d, snapshot (d+p+1) t ≤ ((2*q*crossesRing d t : ℕ):ℤ)

theorem one_per_block (h : Tail p q t) (d : ℕ) :
    ∃ i, d ≤ i ∧ i ≤ d+p ∧ Budget.Paid (2*q+p) 0 i t := by
  obtain ⟨i,l,u⟩ := exists_max_image (Icc d (d+p)) (fun j => crossesRing j t)
    ⟨d,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨a,b⟩ := mem_Icc.mp l
  refine ⟨i,a,b,?_⟩
  have v := beyond (t:=t) (i+1) (d+p-i) (crossesRing i t)
    (fun j m n => u j (mem_Icc.mpr ⟨by omega,by omega⟩))
  rw [show i+1+(d+p-i) = d+p+1 by omega] at v
  have e := Nat.mul_le_mul_left (2*q) (u d (mem_Icc.mpr ⟨le_rfl,by omega⟩))
  have f := Nat.mul_le_mul_right (crossesRing i t) (show d+p-i ≤ p by omega)
  have g := h d
  unfold Budget.Paid
  rw [Nat.add_mul]
  omega

theorem increasing (K t : ℕ) : Monotone (Budget.tally K 0 t) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Budget.tally];omega

theorem count_blocks (h : Tail p q t) (n : ℕ) :
    n ≤ Budget.tally (2*q+p) 0 t ((p+1)*n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨i,a,b,k⟩ := one_per_block h ((p+1)*n)
    have l := increasing (2*q+p) t a
    have r := increasing (2*q+p) t (show i+1 ≤ (p+1)*(n+1) by rw [Nat.mul_succ];omega)
    rw [Budget.tally,ite_eq_left k] at r
    omega

theorem many (p q : ℕ) (h : ∀ t, First t → Tail p q t) : Budget.Many := by
  refine ⟨2*q+p,0,p+1,p,fun t ht => ?_⟩
  have a := count_blocks (h t ht) (R t/(p+1))
  have b := increasing (2*q+p) t (Nat.mul_div_le (R t) (p+1))
  have c := Nat.mul_le_mul_left (p+1) (a.trans b)
  have := Nat.mod_add_div (R t) (p+1)
  have := Nat.mod_lt (R t) (show 0 < p+1 by omega)
  omega

theorem growth (p q : ℕ) (h : ∀ t, First t → Plan p q t) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  Budget.budget_iff.mp (many p q fun t ht d => deep d (h t ht))

theorem two_step (h : Plan 1 1 t) (d : ℕ) :
    70 * C (d+2) t ≤ 69 * C d t + 140 := by
  have a := deep d h
  rw [snapshot_eq] at a
  have u := local_time d t
  have v := I_le (d+2) t
  have w := H_anti (show d+1 ≤ d+2 by omega) t
  have := split_C d t
  have mono := split_C (d+1) t
  change 70 * C (d+1+1) t ≤ _
  change I (d+1+1) t ≤ H (d+1+1) t at v
  change H (d+1+1) t ≤ H (d+1) t at w
  omega

end TurmiteLean.Highways.PhaseOne.Returns.Home
