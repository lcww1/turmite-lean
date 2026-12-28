import Range

/-! Work done at an earlier horizon remains a certificate of the time needed
to reach all later records within a fixed factor of the tested distance. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror Filter Asymptotics
open Real (log)

/-- An earlier test at a comparable radius. No assumption that the exterior
score, the number of active colours, or the ratio stays monotone. -/
def Covered (T d : ℕ) : Prop :=
  ∃ t, 1 ≤ t ∧ t ≤ T ∧ ∃ X : ℕ,
    (∀ j ≤ d, snapshot j t ≤ 2*(X:ℤ)) ∧ sufficient d t X

def Often : Prop := ∃ k b : ℕ, ∀ T, First T → b < R T →
  ∃ d, R T ≤ k * (d+1) ∧ Covered T d

def Broad : Prop := ∃ k b : ℕ, 0 < k ∧ ∀ T, First T → b < R T → rich (R T/k) T

theorem earlier_shell {T t d m : ℕ} (ht : First t) (le : t ≤ T) (far : d+m < R t)
    (hit : 20*fours t + 140 < A (landing t) m t) : Covered T d :=
  ⟨t,ht.1,le,fours t,fun j _ => cap j t,.inr (hit.trans_le (record_shell ht far))⟩

theorem from_rich {d T : ℕ} (ht : First T) (large : 2 ≤ R T) (many : rich d T) :
    Covered T d := by
  refine ⟨T,ht.1,le_rfl,fours T,fun j _ => cap j T,.inr ?_⟩
  have u := (fours_le T).trans (area_bound T)
  have v : 25 ≤ area T := by
    unfold area
    exact Nat.pow_le_pow_left (show 5 ≤ 2 * R T + 1 by omega) 2
  unfold rich at many
  omega

theorem broad_often (h : Broad) : Often := by
  obtain ⟨k,b,hk,u⟩ := h
  refine ⟨k,b+1,fun T ht large => ⟨R T/k,?_,from_rich ht (by omega) (u T ht (by omega))⟩⟩
  have := Nat.mod_add_div (R T) k
  have := Nat.mod_lt (R T) hk
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem cover_log {T d : ℕ} (h : Covered T d) :
    (d:ℝ) ≤ log T / log (50/49) := by
  obtain ⟨u,hu,le,X,f,hx⟩ := h
  apply (exposed f hx).trans
  exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hu)
    (by exact_mod_cast le)) (Real.log_nonneg (by norm_num))

theorem all_times (h : Often) : ∃ k b : ℕ, ∀ T, 1 ≤ T →
    (R T:ℝ) ≤ k * (log T / log (50/49) + 1) + b := by
  obtain ⟨k,b,f⟩ := h
  refine ⟨k,b,fun T ht => ?_⟩
  have ex : ∃ t : ℕ, 1 ≤ t ∧ R T ≤ R t := ⟨T,ht,le_rfl⟩
  let t := Nat.find ex
  obtain ⟨ht',ge⟩ := Nat.find_spec ex
  have first : First t := ⟨ht',fun u hu ut => lt_of_lt_of_le
    (lt_of_not_ge (fun a => Nat.find_min ex ut ⟨hu,a⟩)) ge⟩
  have le : t ≤ T := Nat.find_min' ex ⟨ht,le_rfl⟩
  by_cases small : R t ≤ b
  · have hn := Real.log_nonneg (show 1 ≤ (T:ℝ) by exact_mod_cast ht)
    have ld : 0 < log (50/49) := Real.log_pos (by norm_num)
    exact (show (R T:ℝ) ≤ b by exact_mod_cast ge.trans small).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨d,cmp,p,lo,hi,X,u,hx⟩ := f t first (by omega)
  have q := cover_log (T:=T) (d:=d) ⟨p,lo,hi.trans le,X,u,hx⟩
  have a : (R T:ℝ) ≤ k*((d:ℝ)+1) := by exact_mod_cast ge.trans cmp
  exact (a.trans (mul_le_mul_of_nonneg_left (add_le_add_left q 1)
    (Nat.cast_nonneg k))).trans (le_add_of_nonneg_right (Nat.cast_nonneg b))

theorem upper_often (h : Often) :
    (fun T : ℕ => (R T:ℝ)) =O[atTop] fun T : ℕ => log T := by
  obtain ⟨k,b,hk⟩ := all_times h
  refine IsBigO.of_bound ((k:ℝ)*(1/log (50/49)+1)+b) ?_
  filter_upwards [RRRLL.tendsto_log.eventually_ge_atTop 1, eventually_ge_atTop 1] with T hl ht
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by linarith : 0 ≤ log T)]
  have x := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) k)
  have y := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) b)
  have hh := hk T ht
  simp only [div_eq_mul_inv] at *
  linarith

theorem broad_of_upper (h : (fun T : ℕ => (R T:ℝ)) =O[atTop] fun T : ℕ => log T) :
    Broad := by
  obtain ⟨a,ha⟩ := h.bound
  let z := |a|+1
  have zp : 0 ≤ z := by unfold z; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (z * log (28/3))
  have kp : 0 < (k:ℝ) := lt_of_le_of_lt
    (mul_nonneg zp (Real.log_nonneg (by norm_num))) hk
  obtain ⟨b,hb⟩ := no_sparse z zp k hk
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ha.and (RRRLL.tendsto_log.eventually_ge_atTop 0))
  refine ⟨k,max b ((Finset.range n).sup R),by exact_mod_cast kp, fun T ht big => ?_⟩
  have nt : n ≤ T := by
    by_contra! lt
    have := Finset.le_sup (f:=R) (Finset.mem_range.mpr lt)
    omega
  obtain ⟨bd,pos⟩ := hn T nt
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg pos] at bd
  have ub : (R T:ℝ) ≤ z*log T :=
    bd.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by unfold z;linarith)) pos)
  exact hb T ht.1 ub (by omega) _ (Nat.mul_div_le _ _)

theorem crossing_iff_upper : Broad ↔
    ((fun T : ℕ => (R T:ℝ)) =O[atTop] fun T : ℕ => log T) :=
  ⟨fun h => upper_often (broad_often h),broad_of_upper⟩

theorem witnessed_iff_upper : Often ↔
    ((fun T : ℕ => (R T:ℝ)) =O[atTop] fun T : ℕ => log T) :=
  ⟨upper_often, fun h => broad_often (broad_of_upper h)⟩

end TurmiteLean.Highways.PhaseOne
