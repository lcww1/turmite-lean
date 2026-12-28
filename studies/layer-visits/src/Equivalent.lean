import Thin

/-! The published sufficient condition, logarithmic growth and a uniform
interval of heavily visited layers are equivalent for the five starts. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Asymptotics Filter
open Real (log)
open Window (weight)
variable (a : Fin 5)

/-- At every sufficiently large distance, every positive layer up to
and including ceil(R/k) has passed the visit threshold. -/
def SolidAt (k : ℕ) := ∃ b : ℕ, ∀ T, b < R a T → ∀ r, 1 ≤ r →
  k*r < R a T+k → Heavy a r T

def Solid := ∃ k, 0 < k ∧ SolidAt a k

theorem solid_at {A : ℝ} {k : ℕ} (ha : 0 ≤ A)
    (hk : A * log (28/3) < k)
    (up : ∀ᶠ T : ℕ in atTop, (R a T:ℝ) ≤ A * log T) : SolidAt a k := by
  have pos : (0:ℝ) < k := lt_of_le_of_lt
    (mul_nonneg ha (Real.log_nonneg (by norm_num))) hk
  have kp : 1 ≤ k := by exact_mod_cast pos
  obtain ⟨n,hn⟩ := eventually_atTop.1 (up.and (eventually_ge_atTop 1))
  obtain ⟨b,hb⟩ := no_miss_large a A ha k hk
  refine ⟨max b ((Finset.range n).sup (R a)), fun T big r hr close => ?_⟩
  have nt : n ≤ T := by
    by_contra! h
    have c := Finset.le_sup (f := R a) (Finset.mem_range.mpr h)
    omega
  have x : r ≤ R a T := by
    by_contra! h
    have g := Nat.mul_le_mul_left k (show R a T + 1 ≤ r by omega)
    rw [Nat.mul_add,mul_one] at g
    have u := Nat.le_mul_of_pos_left (R a T) kp
    omega
  exact hb T (hn T nt).2 (hn T nt).1 (by omega) r hr x close.le

theorem solid_of_upper
    (h : (fun T : ℕ => (R a T : ℝ)) =O[atTop] fun T : ℕ => log T) : Solid a := by
  obtain ⟨A,hA⟩ := h.bound
  let C := |A|+1
  have cp : 0 ≤ C := by unfold C; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (C * log (28/3))
  have pos : (0:ℝ) < k := lt_of_le_of_lt
    (mul_nonneg cp (Real.log_nonneg (by norm_num))) hk
  refine ⟨k,by exact_mod_cast pos, solid_at a cp hk ?_⟩
  filter_upwards [hA, RRRLL.tendsto_log.eventually_ge_atTop 0] with T ht hl
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hl] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by unfold C;linarith)) hl)

theorem frequent_of_solid (s : Solid a) : Frequent a := by
  obtain ⟨k,hk,b,h⟩ := s
  refine ⟨k,b,fun T _ hb => ?_⟩
  let r := (R a T-1)/k+1
  have top := Nat.mod_add_div (R a T-1) k
  have rem := Nat.mod_lt (R a T-1) hk
  have eq : k*r = k*((R a T-1)/k)+k := by unfold r;ring
  exact ⟨r, by omega, h T hb r (Nat.succ_pos _) (by omega)⟩

theorem frequent_iff_solid : Frequent a ↔ Solid a :=
  ⟨fun f => solid_of_upper a (upper a f), frequent_of_solid a⟩

theorem logarithmic_iff :
    ((fun T : ℕ => (R a T : ℝ)) =Θ[atTop] fun T : ℕ => log T) ↔ Solid a :=
  ⟨fun h => solid_of_upper a h.1, fun s => order a (frequent_of_solid a s)⟩

theorem quarter (A : ℝ) (ha : 0 ≤ A) (hk : A < 4 / log (28/3))
    (up : ∀ᶠ T : ℕ in atTop, (R a T:ℝ) ≤ A * log T) : SolidAt a 4 := by
  apply solid_at a ha _ up
  norm_num
  exact (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 28/3))).mp hk

end TurmiteLean.Highways.Uniform
