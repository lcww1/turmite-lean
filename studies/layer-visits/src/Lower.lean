import Diagonals

/- Account for every pre-turn time using the centered diagonal strip and
the exterior. The time estimate is unconditional, for every phase. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Finset WordAnt
open Window (windowTime faceOf weight)
variable (a : Fin 5)

theorem cover (T r : ℕ) (hr : 1 ≤ r) :
    T ≤ H a r T + ∑ i ∈ Icc (-((2*r-1:ℕ):ℤ)) ((2*r-1:ℕ):ℤ), N a T i := by
  classical
  refine (Window.windowTime_compl (PhaseOne.outside r) (world a) T).symm.trans_le
    (Nat.add_le_add_left ?_ _)
  let pred := fun t => faceOf (Window.walk (world a) t) ∈ (PhaseOne.outside r)ᶜ
  let dec : DecidablePred pred := fun _ => Classical.propDecidable _
  let s := @Finset.filter ℕ pred dec (range T)
  let m := 2*r-1
  have mem (t : ℕ) (ht : t ∈ s) : levAt a t ∈ Icc (-(m:ℤ)) (m:ℤ) := by
    have u := ((@Finset.mem_filter ℕ pred dec _ _).mp ht).2
    change ¬ r ≤ Ant.norm (faceOf (Window.walk (world a) t)) at u
    have v := level_radius a t
    rw [mem_Icc]
    unfold m
    omega
  have eq := Finset.card_eq_sum_card_fiberwise (s := s) (t := Icc (-(m:ℤ)) (m:ℤ))
    (f := levAt a) mem
  change s.card ≤ _
  rw [eq]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold N levelVisits
  apply Finset.card_le_card
  intro t ht
  obtain ⟨u,v⟩ := Finset.mem_filter.mp ht
  unfold levAt at v
  exact Finset.mem_filter.mpr ⟨((@Finset.mem_filter ℕ pred dec _ _).mp u).1,by omega⟩

noncomputable def pot (r T : ℕ) : ℝ := H a r T + extra a T

theorem strip (T r : ℕ) (hr : 1 ≤ r) :
    (∑ i ∈ Icc (-((2*r-1:ℕ):ℤ)) ((2*r-1:ℕ):ℤ), (N a T i : ℝ)) ≤
      7/3 * (28/3:ℝ)^r * pot a r T := by
  let m := 2*r-1
  have e : m+1 = 2*r := by unfold m; omega
  have b : 0 ≤ extra a T := by unfold extra; positivity
  have k : 0 ≤ pot a r T := by unfold pot; positivity
  have c : 1 < L := by linarith [lam_bounds.1]
  have s (i : ℤ) (hi : i ∈ Icc (-(m:ℤ)) m) :
      (N a T i:ℝ) ≤ L^(m+1-i.natAbs) * (7/6 * pot a r T) := by
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    exact (le_add_of_nonneg_right b).trans (diagonal a r T _ i (by omega))
  refine (Finset.sum_le_sum s).trans ?_
  rw [← Finset.sum_mul]
  have j : L^(m+1) = (28/3:ℝ)^r := by rw [e, pow_mul];exact congrArg (· ^ r) rrrll_lam
  have g : (∑ i ∈ Icc (-(m:ℤ)) m, L^(m+1-i.natAbs)) ≤ (28/3:ℝ)^r * 2 := by
    apply (WordAnt.geometric c m).trans
    rw [j,div_le_iff₀ (by linarith)]
    have h : L+1 ≤ 2*(L-1) := by linarith [lam_bounds.1]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact (mul_le_mul_of_nonneg_right g (by positivity)).trans_eq (by ring)

theorem outside_visits (r T : ℕ) (hr : 1 ≤ r) :
    (T:ℝ) ≤ (10/3:ℝ) * (28/3:ℝ)^r * (H a r T + extra a T) := by
  have b : 0 ≤ extra a T := by unfold extra; positivity
  have k : 0 ≤ pot a r T := by unfold pot; positivity
  have t : (T:ℝ) ≤ H a r T + ∑ i ∈ Icc (-((2*r-1:ℕ):ℤ)) ((2*r-1:ℕ):ℤ), (N a T i:ℝ) := by
    exact_mod_cast cover a T r hr
  have u : (H a r T:ℝ) ≤ (28/3:ℝ)^r * pot a r T :=
    (le_add_of_nonneg_right b).trans
      (le_mul_of_one_le_left k (one_le_pow₀ (by norm_num)))
  change (T:ℝ) ≤ _ * pot a r T
  linarith only [u,t,strip a T r hr]

/-- A lower bound on the visits to any layer, written without subtraction. -/
theorem lower_bound (r T : ℕ) (hr : 1 ≤ r) :
    (T:ℝ) ≤ (10/3:ℝ) * (28/3:ℝ)^r *
      (50 * visits a r 0 T + 98 * weight a.val * ((R a T:ℝ)+1)^2 + 350 +
        8*((R a T:ℝ)+1)) :=
  (outside_visits a r T hr).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (tail_bound a r T) _) (by positivity))

end TurmiteLean.Highways.Uniform
