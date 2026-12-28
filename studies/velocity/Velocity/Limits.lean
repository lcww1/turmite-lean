import Velocity.Radius
import Velocity.LimitImports

/-! Transfer the integer bounds to real limits. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Memory Filter Asymptotics Topology

theorem slow_little {f : ℕ → ℤ}
    (slow : ∀ k : ℕ, 0 < k → ∃ C : ℕ, ∀ t, (f t).natAbs ≤ C + t/k) :
    (fun t : ℕ => (f t:ℝ)) =o[atTop] fun t : ℕ => (t:ℝ) := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have kp : 0 < (k:ℝ) := lt_trans (by positivity) hk
  obtain ⟨C,h⟩ := slow k (by exact_mod_cast kp)
  filter_upwards [eventually_ge_atTop (k*C)] with t ht
  have m := Nat.mul_le_mul_left k (h t)
  rw [Nat.mul_add] at m
  have v := Nat.mul_div_le t k
  have upper : k * (f t).natAbs ≤ 2*t := by omega
  have a : (k:ℝ) * (f t).natAbs ≤ 2*t := by exact_mod_cast upper
  have u := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hk).le
    (Nat.cast_nonneg (α:=ℝ) t)
  have b : ((f t).natAbs:ℝ) ≤ ε*t := by
    apply le_of_mul_le_mul_left _ kp
    linarith only [a,u]
  have compare : |(f t : ℝ)| ≤ ((f t).natAbs:ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs,Int.cast_natCast]
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact compare.trans b

theorem error_limit {f : ℕ → ℤ} {d : ℤ} {C p : ℕ} (hp : 0 < p) (h : Error f p d C) :
    Tendsto (fun t : ℕ => (f t:ℝ)/t) atTop (𝓝 ((d:ℝ)/p)) := by
  let g (t : ℕ) := (p:ℤ)*f t - t*d
  have small := slow_little (f:=g) (fun k _ => ⟨C,fun t => (h t).trans (Nat.le_add_right _ _)⟩)
  have tend := (small.tendsto_div_nhds_zero.add_const (d:ℝ)).div_const (p:ℝ)
  rw [zero_add] at tend
  refine tend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have pt : 0 < (t:ℝ) := by exact_mod_cast ht
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  simp only [g,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  field_simp
  ring

noncomputable def average (w : Word) (s : State) (t : ℕ) : ℝ × ℝ :=
  (((offset w s t).1:ℝ)/t, ((offset w s t).2:ℝ)/t)

noncomputable def rate (w : Word) (s : State) (t : ℕ) : ℝ := (radius w s t:ℝ)/t

noncomputable def vector (v : Cell) (p : ℕ) : ℝ × ℝ := ((v.1:ℝ)/p,(v.2:ℝ)/p)

def Sublinear (w : Word) (s : State) :=
  (fun t : ℕ => (radius w s t:ℝ)) =o[atTop] fun t : ℕ => (t:ℝ)

variable {w : Word} {s : State}

theorem highway_limits {A p : ℕ} {v : Cell} (hp : 0 < p) (tr : Translates w s A p v) :
    Tendsto (average w s) atTop (𝓝 (vector v p)) ∧
    Tendsto (rate w s) atTop (𝓝 ((size v:ℝ)/p)) := by
  obtain ⟨C,x,y⟩ := components hp tr
  refine ⟨(error_limit hp x).prodMk_nhds (error_limit hp y),?_⟩
  unfold rate
  simpa only [Int.cast_natCast] using error_limit hp (radius_error x y)

theorem sublinear_of_no_tail (valid : Valid w s) (paint : Painted s)
    (no : ¬ ∃ e, Tail w s e) : Sublinear w s := by
  have slow : ∀ k : ℕ, 0 < k → ∃ C : ℕ, ∀ t,
      (radius w s t : ℤ).natAbs ≤ C + t/k := by
    simpa only [Int.natAbs_natCast] using slow_radius valid paint no
  simpa only [Sublinear,Int.cast_natCast] using
    slow_little (f:=fun t => (radius w s t:ℤ)) slow

theorem sublinear_rate (h : Sublinear w s) : Tendsto (rate w s) atTop (𝓝 0) :=
  IsLittleO.tendsto_div_nhds_zero h

theorem sublinear_velocity (h : Sublinear w s) :
    Tendsto (average w s) atTop (𝓝 (0,0)) := by
  have aux (f : ℕ → ℤ) (le : ∀ t, (f t).natAbs ≤ radius w s t) :
      Tendsto (fun t : ℕ => (f t:ℝ)/t) atTop (𝓝 0) := by
    apply IsLittleO.tendsto_div_nhds_zero
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [IsLittleO.bound h hε] with t ht
    have a := le t
    refine le_trans ?_ ht
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (Nat.cast_nonneg _),abs_le]
    exact_mod_cast (show -(↑(radius w s t):ℤ) ≤ f t ∧ f t ≤ (radius w s t:ℤ) by omega)
  exact (aux (fun t => (offset w s t).1)
    (fun t => (le_max_left _ _).trans (at_most w s (le_refl t)))).prodMk_nhds
    (aux (fun t => (offset w s t).2)
      (fun t => (le_max_right _ _).trans (at_most w s (le_refl t))))

end TurmiteLean.Highways.Velocity
