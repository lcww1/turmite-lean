import Rings

/-!
A positive fraction of contracting cuts suffices. The estimate on their
number is unconditional. The density and young-ring hypotheses are open.
Uses the logarithm estimates in Josh Miller's Growth.lean (MIT).
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short Filter Asymptotics

noncomputable instance (d T : ℕ) : Decidable (Good d T) := by unfold Good; infer_instance

noncomputable def count (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => count T d + if Good d T then 1 else 0

/-- Only the successful steps count in the exponent. The other cuts cost nothing. -/
theorem iterate (d T : ℕ) :
    (H d T : ℝ) ≤ (98/99:ℝ) ^ (count T d) * T + 693 := by
  induction d with
  | zero =>
    have h : (H 0 T : ℝ) ≤ T := by exact_mod_cast H_le 0 T
    rw [count,pow_zero,one_mul]
    linarith
  | succ d ih =>
    rw [count]
    by_cases a : Good d T
    · rw [ite_eq_left a, pow_succ]
      linarith [contract d T a]
    · rw [ite_eq_right a, Nat.add_zero]
      exact le_trans (by exact_mod_cast H_anti (Nat.le_succ d) T : (H (d+1) T : ℝ) ≤ H d T) ih

theorem jump (r k T : ℕ) : count T (r+k) ≤ count T r + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, count]
    split <;> omega

theorem base_pos : 0 < Real.log (99/98) := Real.log_pos (by norm_num)

/-- Every horizon, with no conjecture. A superlogarithmic record requires
almost every cut up to its radius to fail the relaxed crossing inequality. -/
theorem obstruction (T : ℕ) (pos : 1 ≤ T) :
    (count T (R T) : ℝ) ≤ Real.log T / Real.log (99/98) + 695 := by
  let d := R T - 695
  have small : (count T d : ℝ) ≤ Real.log T / Real.log (99/98) := by
    by_cases h : R T ≤ 695
    · have a : d = 0 := by unfold d; omega
      rw [a,count,Nat.cast_zero]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast pos)) base_pos.le
    have m : 694 ≤ H d T := by have := reach d T; unfold d at *; omega
    have large : (694:ℝ) ≤ H d T := by exact_mod_cast m
    have k : 1 ≤ (98/99:ℝ)^(count T d) * T := by linarith [iterate d T]
    have pw : (99/98:ℝ)^(count T d) ≤ T := by
      calc
        _ = (99/98:ℝ)^(count T d) * 1 := by ring
        _ ≤ (99/98:ℝ)^(count T d) * ((98/99:ℝ)^(count T d)*T) :=
          mul_le_mul_of_nonneg_left k (by positivity)
        _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
    rw [le_div_iff₀ base_pos, ← Real.log_pow]
    exact Real.log_le_log (by positivity) pw
  have b := jump d (R T - d) T
  rw [Nat.add_sub_of_le (show d ≤ R T from Nat.sub_le _ _)] at b
  have u : count T (R T) ≤ count T d + 695 := by unfold d at *; omega
  exact (show (count T (R T):ℝ) ≤ count T d + 695 by exact_mod_cast u).trans
    (add_le_add_left small _)

/-- Check only first site-record horizons (plus time one). -/
def First (t : ℕ) : Prop := 1 ≤ t ∧ ∀ u, 1 ≤ u → u < t → R u < R t
def Density : Prop := ∃ k b : ℕ, ∀ t, First t → R t ≤ k * count t (R t) + b

/-- A sufficient condition for Density, with any finite number of inner rings ignored. -/
def RingHypothesis (D : ℕ) : Prop := ∀ t, First t → ∀ j ≥ D, Young j t

theorem dense_of_rings {D : ℕ} (h : RingHypothesis D) : Density := by
  refine ⟨1, D, fun t ht => ?_⟩
  have a (r : ℕ) : r ≤ count t r + D := by
    induction r with
    | zero => omega
    | succ r ih =>
      rw [count]
      by_cases x : D ≤ r
      · have g := good_of_young r t fun j hj => h t ht j (x.trans hj)
        rw [ite_eq_left g]
        omega
      · omega
  simpa using a (R t)

theorem upper (den : Density) :
    (fun T : ℕ => (R T : ℝ)) =O[atTop] fun T : ℕ => Real.log T := by
  obtain ⟨k,b,Hk⟩ := den
  refine IsBigO.of_bound (k * (1/Real.log (99/98) + 695) + b) ?_
  filter_upwards [eventually_ge_atTop 1, RRRLL.tendsto_log.eventually_ge_atTop 1] with T pos hl
  have ex : ∃ t : ℕ, 1 ≤ t ∧ R T ≤ R t := ⟨T,pos,le_rfl⟩
  let t := Nat.find ex
  obtain ⟨ht,ge⟩ := Nat.find_spec ex
  have first : First t := by
    refine ⟨ht,fun u hu ut => lt_of_lt_of_le ?_ ge⟩
    exact lt_of_not_ge (fun a => Nat.find_min ex ut ⟨hu,a⟩)
  have le : t ≤ T := Nat.find_min' ex ⟨pos,le_rfl⟩
  have hlog : Real.log t ≤ Real.log T := Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast le)
  have ct := (obstruction t ht).trans (add_le_add_left
    (div_le_div_of_nonneg_right hlog base_pos.le) 695)
  have cc : (count t (R t) : ℝ) ≤ (1/Real.log (99/98)+695)*Real.log T := by
    rw [add_mul, one_div, inv_mul_eq_div]
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  calc
    _ ≤ (k:ℝ) * count t (R t) + b := by exact_mod_cast ge.trans (Hk t first)
    _ ≤ (k:ℝ) * ((1/Real.log (99/98)+695)*Real.log T) + b * Real.log T :=
      add_le_add (mul_le_mul_of_nonneg_left cc (by positivity))
        (le_mul_of_one_le_right (by positivity) hl)
    _ = _ := by ring

theorem order (den : Density) :
    (fun T : ℕ => (R T : ℝ)) =Θ[atTop] fun T : ℕ => Real.log T := by
  refine ⟨upper den, ?_⟩
  have l : 0 < Real.log (28/3) := Real.log_pos (by norm_num)
  have c : 1 / (2 * Real.log (28/3)) < 1 / Real.log (28/3) :=
    one_div_lt_one_div_of_lt l (by linarith)
  refine IsBigO.of_bound (2 * Real.log (28/3)) ?_
  filter_upwards [lower _ c, RRRLL.tendsto_log.eventually_ge_atTop 0] with T hT hl
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hl]
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hT
  linarith

theorem young_order {D : ℕ} (h : RingHypothesis D) :
    (fun T : ℕ => (R T : ℝ)) =Θ[atTop] fun T : ℕ => Real.log T :=
  order (dense_of_rings h)

/-- Conditional exclusion in the same sense used by the atlas. -/
theorem no_highway (den : Density) : ¬ Highway LLRRL blank := by
  rintro ⟨N,P,v,hP,ne,tr⟩
  have linear (k : ℕ) :
      pos LLRRL blank (N+k*P) = pos LLRRL blank N + k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N+(k+1)*P = N+k*P+P by ring, tr _ (by omega), ih, succ_nsmul, ← add_assoc]
      rfl
  let z := pos LLRRL blank N
  let a := max z.1.natAbs z.2.natAbs
  have big (k : ℕ) : k ≤ R (N+k*P) + a := by
    let t := N+k*P
    have f : max (pos LLRRL blank (N+k*P)).1.natAbs
        (pos LLRRL blank (N+k*P)).2.natAbs ≤ R (N+k*P) := by
      have b := Finset.le_sup (f := fun u =>
        max ((pos LLRRL blank u).1-blank.cell.1).natAbs ((pos LLRRL blank u).2-blank.cell.2).natAbs)
        (Finset.mem_range.mpr (show t < t+1 from Nat.lt_succ_self _))
      simpa [R,MillerMirror.radius,blank,t] using b
    rw [linear] at f
    have nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra! h
      exact ne (Prod.ext h.1 h.2)
    have g (x : ℤ) (hx : x ≠ 0) : k ≤ ((k:ℤ)*x).natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hx)
    change max (z + k • v).1.natAbs (z + k • v).2.natAbs ≤ R _ at f
    have e1 : (k • v).1 = k * v.1 := by simp
    have e2 : (k • v).2 = k * v.2 := by simp
    simp only [Prod.fst_add,Prod.snd_add,e1,e2] at f
    unfold a
    rcases nz with h | h
    · have := g _ h; omega
    · have := g _ h; omega
  have o := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)
  have lim := ((upper den).trans_isLittleO o).tendsto_div_nhds_zero.comp
    (tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_right k hP).trans (Nat.le_add_left _ N))
      tendsto_id : Tendsto (fun k : ℕ => N+k*P) atTop atTop)
  have δ : (0:ℝ) < 1/(4*P) := by positivity
  obtain ⟨k,hk,lo⟩ := ((lim.eventually (gt_mem_nhds δ)).and
    (eventually_ge_atTop (N+2*a+1))).exists
  simp only [Function.comp, Real.rpow_one] at hk
  have tpos : (0:ℝ) < ((N+k*P:ℕ):ℝ) := by
    have : 0 < k*P := Nat.mul_pos (by omega) hP
    exact_mod_cast (by omega : 0 < N+k*P)
  rw [div_lt_div_iff₀ tpos (by positivity),one_mul] at hk
  have u : R (N+k*P) * (4*P) < N+k*P := by exact_mod_cast hk
  have b := big k
  have : 2 * R (N+k*P) ≥ k := by omega
  nlinarith

theorem returns (den : Density) : Excursions.DeepRead LLRRL blank :=
  Excursions.deep_read (by unfold Mixed; decide) (valid_blank _) paint_blank (no_highway den)

end TurmiteLean.Highways.PhaseOne
