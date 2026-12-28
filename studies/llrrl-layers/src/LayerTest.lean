import Collar

/- A single layer suffices. This follows the architecture of Density.lean,
but does not require a sign condition on any exterior. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Memory Short Filter Asymptotics
open Window (weight)

variable (p : Fin 5)
def First (t : ℕ) := 1 ≤ t ∧ ∀ u, 1 ≤ u → u < t → R p u < R p t
def Heavy (r T : ℕ) := 19600 * weight p.val * r + 350 < visits p r 0 T

theorem heavy_bound (r T : ℕ) (h : Heavy p r T) :
    (r : ℝ) ≤ Real.log T / Real.log (50/49) := by
  have a : 19600 * (weight p.val : ℝ) * r + 350 + 1 ≤ visits p r 0 T := by
    exact_mod_cast Nat.succ_le_iff.mpr h
  have k : (1:ℝ) ≤ (49/50:ℝ)^r*T := by linarith [single_layer p r T]
  have pw : (50/49:ℝ)^r ≤ T := by
    calc
      _ = (50/49:ℝ)^r * 1 := by ring
      _ ≤ (50/49:ℝ)^r * ((49/50:ℝ)^r*T) :=
        mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  rw [le_div_iff₀ (show 0 < Real.log (50/49) from Real.log_pos (by norm_num)), ← Real.log_pow]
  exact Real.log_le_log (by positivity) pw

/-- Permit arbitrary finite exceptions and any proportional layer. -/
def Frequent := ∃ k b : ℕ, ∀ t, First p t → b < R p t →
    ∃ r, R p t ≤ k*r ∧ Heavy p r t

theorem record_bound (den : Frequent p) :
    ∃ k b : ℕ, ∀ T : ℕ, 1 ≤ T →
      (R p T : ℝ) ≤ k * (Real.log T / Real.log (50/49)) + b := by
  obtain ⟨k,b,Hk⟩ := den
  refine ⟨k,b,fun T pos => ?_⟩
  have ex : ∃ t : ℕ, 1 ≤ t ∧ R p T ≤ R p t := ⟨T,pos,le_rfl⟩
  let t := Nat.find ex
  obtain ⟨ht,ge⟩ := Nat.find_spec ex
  have first : First p t := ⟨ht, fun u hu ut => lt_of_lt_of_le
    (lt_of_not_ge (fun a => Nat.find_min ex ut ⟨hu,a⟩)) ge⟩
  have le : t ≤ T := Nat.find_min' ex ⟨pos,le_rfl⟩
  have base : 0 < Real.log (50/49) := Real.log_pos (by norm_num)
  by_cases h : R p t ≤ b
  · have a : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast pos)
    exact (show (R p T : ℝ) ≤ b by exact_mod_cast ge.trans h).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨r,kr,hr⟩ := Hk t first (by omega)
  have blog : Real.log t ≤ Real.log T := Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast le)
  have u := (heavy_bound p r t hr).trans (div_le_div_of_nonneg_right blog base.le)
  exact (show (R p T : ℝ) ≤ k*(r:ℝ) by exact_mod_cast ge.trans kr).trans
    ((mul_le_mul_of_nonneg_left u (Nat.cast_nonneg k)).trans (le_add_of_nonneg_right (by positivity)))

theorem upper (den : Frequent p) :
    (fun T : ℕ => (R p T : ℝ)) =O[atTop] fun T : ℕ => Real.log T := by
  obtain ⟨k,b,h⟩ := record_bound p den
  refine IsBigO.of_bound (k/Real.log (50/49) + b) ?_
  filter_upwards [eventually_ge_atTop 1, RRRLL.tendsto_log.eventually_ge_atTop 1] with T pos hl
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  have a := h T pos
  have u := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) b) hl
  exact a.trans ((add_le_add_right u _).trans_eq (by ring))

theorem order (den : Frequent p) :
    (fun T : ℕ => (R p T : ℝ)) =Θ[atTop] fun T : ℕ => Real.log T := by
  refine ⟨upper p den, ?_⟩
  have l : 0 < Real.log (28/3) := Real.log_pos (by norm_num)
  have c : 1 / (2 * Real.log (28/3)) < 1 / Real.log (28/3) :=
    one_div_lt_one_div_of_lt l (by linarith)
  refine IsBigO.of_bound (2 * Real.log (28/3)) ?_
  filter_upwards [lower p _ c, RRRLL.tendsto_log.eventually_ge_atTop 0] with T hT hl
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hl]
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hT
  linarith

theorem no_highway (den : Frequent p) : ¬ Highway (rule p) blank := by
  rintro ⟨N,P,v,hP,ne,tr⟩
  have linear (k : ℕ) :
      pos (rule p) blank (N+k*P) = pos (rule p) blank N + k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N+(k+1)*P = N+k*P+P by ring, tr _ (by omega), ih, succ_nsmul, ← add_assoc]
      rfl
  let z := pos (rule p) blank N
  let a := max z.1.natAbs z.2.natAbs
  have big (k : ℕ) : k ≤ R p (N+k*P) + a := by
    let t := N+k*P
    have f : max (pos (rule p) blank (N+k*P)).1.natAbs
        (pos (rule p) blank (N+k*P)).2.natAbs ≤ R p (N+k*P) := by
      have b := Finset.le_sup (f := fun u =>
        max ((pos (rule p) blank u).1-blank.cell.1).natAbs ((pos (rule p) blank u).2-blank.cell.2).natAbs)
        (Finset.mem_range.mpr (show t < t+1 from Nat.lt_succ_self _))
      simpa [R,MillerMirror.radius,blank,t] using b
    rw [linear] at f
    have nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra! h
      exact ne (Prod.ext h.1 h.2)
    have g (x : ℤ) (hx : x ≠ 0) : k ≤ ((k:ℤ)*x).natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hx)
    change max (z + k • v).1.natAbs (z + k • v).2.natAbs ≤ R p _ at f
    have e1 : (k • v).1 = k * v.1 := by simp
    have e2 : (k • v).2 = k * v.2 := by simp
    simp only [Prod.fst_add,Prod.snd_add,e1,e2] at f
    unfold a
    rcases nz with h | h
    · have := g _ h; omega
    · have := g _ h; omega
  have o := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)
  have lim := ((upper p den).trans_isLittleO o).tendsto_div_nhds_zero.comp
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
  have u : R p (N+k*P) * (4*P) < N+k*P := by exact_mod_cast hk
  have b := big k
  have : 2 * R p (N+k*P) ≥ k := by omega
  nlinarith

theorem returns (den : Frequent p) : Excursions.DeepRead (rule p) blank :=
  Excursions.deep_read (by fin_cases p <;> unfold Mixed <;> decide) (valid_blank _) paint_blank (no_highway p den)

end TurmiteLean.Highways.Uniform
