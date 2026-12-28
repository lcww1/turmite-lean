import Outflow
import Equivalent

/-!
Exterior mass-change test for all five uniform starts.
The recurrence and record interpolation adapt Welsh's Density.lean,
using the local clock bound of Miller with both endpoint weights.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Filter Asymptotics
open Window (walk)
variable (a : Fin 5)

noncomputable def spent (d T : ℕ) := mass (world a) (edgeSet (world a) d T)
noncomputable def remaining (d T : ℕ) := mass (walk (world a) T) (edgeSet (world a) d T)

def Good (d T : ℕ) := 49 * spent a d T ≤ 49 * remaining a d T + H a (d+1) T

theorem contract (d T : ℕ) (h : Good a d T) :
    99 * (H a (d+1) T:ℝ) ≤ 98 * H a d T + 700 := by
  have x : 2 * H a (d+1) T + 49 * remaining a d T ≤
      98 * feed (world a) d T + 49 * spent a d T + 700 := rolling_cut a 0 d T
  have y : feed (world a) d T ≤ visits a d 0 T := feed_le (pose a) d T
  have z := split_time a d T
  unfold Good at h
  have r : 99 * H a (d+1) T ≤ 98 * H a d T + 700 := by omega
  exact_mod_cast r

theorem H_anti {u v : ℕ} (h : u ≤ v) (t : ℕ) : H a v t ≤ H a u t :=
  Window.windowTime_mono (fun _ e => le_trans h e) _ _

theorem H_le (d t : ℕ) : H a d t ≤ t :=
  (Window.windowTime_mono (Set.subset_univ (PhaseOne.outside d)) (world a) t).trans_eq
    (Window.windowTime_univ (world a) t)

theorem reach (d T : ℕ) : R a T ≤ d+1 + H a d T := by
  classical
  rw [sameRadius]
  refine (RRRLL.le_beyond (start a) (d+1) T).trans (Nat.add_le_add_left ?_ _)
  unfold H Window.windowTime RRRLL.timeBeyond
  apply Finset.card_le_card
  intro t ht
  obtain ⟨lt, h⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨lt, ?_⟩
  change d ≤ Ant.norm (Ant.nw (Window.walk (world a) t).p (Window.walk (world a) t).d)
  rw [pose_at]
  change d+1 ≤ max ((RRRLL.run (start a) t).site.1 - 0).natAbs
    ((RRRLL.run (start a) t).site.2 - 0).natAbs at h
  cases (Window.walk (world a) t).d <;> simp only [Ant.nw,Ant.norm] <;> omega

noncomputable instance (d T : ℕ) : Decidable (Good a d T) := by unfold Good; infer_instance

noncomputable def count (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => count T d + if Good a d T then 1 else 0

/-- Only the successful steps count in the exponent. The other cuts cost nothing. -/
theorem iterate (d T : ℕ) :
    (H a d T : ℝ) ≤ (98/99:ℝ) ^ (count a T d) * T + 700 := by
  induction d with
  | zero =>
    have h : (H a 0 T : ℝ) ≤ T := by exact_mod_cast H_le a 0 T
    rw [count,pow_zero,one_mul]
    linarith
  | succ d ih =>
    rw [count]
    by_cases hy : Good a d T
    · rw [ite_eq_left hy, pow_succ]
      linarith [contract a d T hy]
    · rw [ite_eq_right hy, Nat.add_zero]
      exact le_trans (by exact_mod_cast H_anti a (Nat.le_succ d) T : (H a (d+1) T : ℝ) ≤ H a d T) ih

theorem jump (r k T : ℕ) : count a T (r+k) ≤ count a T r + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, count]
    split <;> omega

theorem base_pos : 0 < Real.log (99/98) := Real.log_pos (by norm_num)

/-- Every horizon, with no conjecture. A superlogarithmic record requires
almost every cut up to its radius to fail the exterior weight test. -/
theorem obstruction (T : ℕ) (pos : 1 ≤ T) :
    (count a T (R a T) : ℝ) ≤ Real.log T / Real.log (99/98) + 702 := by
  let d := R a T - 702
  have small : (count a T d : ℝ) ≤ Real.log T / Real.log (99/98) := by
    by_cases h : R a T ≤ 702
    · have eq : d = 0 := by unfold d; omega
      rw [eq,count,Nat.cast_zero]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast pos)) base_pos.le
    have m : 701 ≤ H a d T := by have := reach a d T; unfold d at *; omega
    have large : (701:ℝ) ≤ H a d T := by exact_mod_cast m
    have k : 1 ≤ (98/99:ℝ)^(count a T d) * T := by linarith [iterate a d T]
    have pw : (99/98:ℝ)^(count a T d) ≤ T := by
      calc
        _ = (99/98:ℝ)^(count a T d) * 1 := by ring
        _ ≤ (99/98:ℝ)^(count a T d) * ((98/99:ℝ)^(count a T d)*T) :=
          mul_le_mul_of_nonneg_left k (by positivity)
        _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
    rw [le_div_iff₀ base_pos, ← Real.log_pow]
    exact Real.log_le_log (by positivity) pw
  have b := jump a d (R a T - d) T
  rw [Nat.add_sub_of_le (show d ≤ R a T from Nat.sub_le _ _)] at b
  have u : count a T (R a T) ≤ count a T d + 702 := by unfold d at *; omega
  exact (show (count a T (R a T):ℝ) ≤ count a T d + 702 by exact_mod_cast u).trans
    (add_le_add_left small _)

def Density : Prop := ∃ k b : ℕ, ∀ t, First a t → R a t ≤ k * count a t (R a t) + b

theorem flow_upper (den : Density a) :
    (fun T : ℕ => (R a T : ℝ)) =O[atTop] fun T : ℕ => Real.log T := by
  obtain ⟨k,b,Hk⟩ := den
  refine IsBigO.of_bound (k * (1/Real.log (99/98) + 702) + b) ?_
  filter_upwards [eventually_ge_atTop 1, RRRLL.tendsto_log.eventually_ge_atTop 1] with T pos hl
  have ex : ∃ t : ℕ, 1 ≤ t ∧ R a T ≤ R a t := ⟨T,pos,le_rfl⟩
  let t := Nat.find ex
  obtain ⟨ht,ge⟩ := Nat.find_spec ex
  have first : First a t := by
    refine ⟨ht,fun u hu ut => lt_of_lt_of_le ?_ ge⟩
    exact lt_of_not_ge (fun a => Nat.find_min ex ut ⟨hu,a⟩)
  have le : t ≤ T := Nat.find_min' ex ⟨pos,le_rfl⟩
  have hlog : Real.log t ≤ Real.log T := Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast le)
  have ct := (obstruction a t ht).trans (add_le_add_left
    (div_le_div_of_nonneg_right hlog base_pos.le) 702)
  have cc : (count a t (R a t) : ℝ) ≤ (1/Real.log (99/98)+702)*Real.log T := by
    rw [add_mul, one_div, inv_mul_eq_div]
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  calc
    _ ≤ (k:ℝ) * count a t (R a t) + b := by exact_mod_cast ge.trans (Hk t first)
    _ ≤ (k:ℝ) * ((1/Real.log (99/98)+702)*Real.log T) + b * Real.log T :=
      add_le_add (mul_le_mul_of_nonneg_left cc (by positivity))
        (le_mul_of_one_le_right (by positivity) hl)
    _ = _ := by ring

end TurmiteLean.Highways.Uniform
