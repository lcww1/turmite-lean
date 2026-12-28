import Exterior

/-!
Center the level coordinate on the home face instead of the starting site.
An exit from the central strip forces a visit to the exterior. This lets
us stop the diagonal comparison at any chosen layer.
Uses Josh Miller's WordAnt level comparison (MIT).
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open WordAnt
open Window (faceOf)
variable (a : Fin 5)

noncomputable abbrev L := lam rrrll
abbrev initial := RRRLL.toState (start a)
def levAt (t : ℕ) : ℤ := lev (run rrrll (initial a) t).site - 1
def N (T : ℕ) (i : ℤ) := levelVisits rrrll (initial a) T (1+i)
noncomputable def extra (T : ℕ) : ℝ := 8*((R a T:ℝ)+1)

theorem lam_bounds : 3 ≤ L ∧ L ≤ 31/10 := by
  have k := one_lt_lam rrrll_mixed
  unfold L
  constructor <;> nlinarith [rrrll_lam]

theorem level_radius (t : ℕ) :
    (levAt a t).natAbs ≤ 2 * Ant.norm (faceOf (Window.walk (world a) t)) + 1 := by
  unfold levAt initial
  rw [← RRRLL.toState_run]
  unfold faceOf
  rw [pose_at]
  change ((RRRLL.run (start a) t).site.1 + (RRRLL.run (start a) t).site.2 - 1).natAbs ≤ _
  cases (Window.walk (world a) t).d <;> simp only [Ant.nw, Ant.norm] <;> omega

theorem outside_level (r T : ℕ) (i : ℤ) (hi : 2*r ≤ i.natAbs) : N a T i ≤ H a r T := by
  classical
  unfold N levelVisits H Window.windowTime
  apply Finset.card_le_card
  intro t ht
  obtain ⟨m,h⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨m,?_⟩
  have e : levAt a t = i := by unfold levAt; rw [h]; omega
  have u := level_radius a t
  rw [e] at u
  change r ≤ Ant.norm (faceOf (Window.walk (world a) t))
  omega

theorem manhattan (T : ℕ) : ∀ t < T, dist1 (run rrrll (initial a) t).site
    (initial a).site ≤ 2*R a T := by
  intro t h
  unfold initial
  rw [← RRRLL.toState_run]
  have u := distance a h.le
  simp only [dist1, RRRLL.toState, start, sub_zero, Ant.norm] at *
  omega

theorem shares : p rrrll = 2/5 ∧ q rrrll = 3/5 := by
  have h : p rrrll = 2/5 := by
    have e : (Finset.univ.filter fun i => rrrll i = .L).card = 2 := by decide
    rw [p,e]; norm_num
  exact ⟨h,by rw [q,h]; norm_num⟩

theorem pass_coeff (f : Turn) : 8/3 ≤ pass rrrll f ∧ pass rrrll f ≤ 7/2 := by
  cases f <;> norm_num [pass,frac_L,frac_R,shares.1,shares.2]

theorem next (T : ℕ) (i e : ℤ) (he : e = 1 ∨ e = -1) :
    (N a T i : ℝ) + extra a T ≤
      pass rrrll (lett (initial a) (1+i)) * ((N a T (i+e) : ℝ) + extra a T) := by
  have b := WordAnt.neighbour rrrll_mixed (initial a) T (2*R a T) (1+i) e he (manhattan a T)
  rw [slack,shares.1,shares.2,min_eq_left (by norm_num : (2:ℝ)/5 ≤ 3/5),add_assoc (1:ℤ)] at b
  push_cast at b
  have k := (pass_coeff (lett (initial a) (1+i))).1
  have u := mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α := ℝ) (R a T))
  unfold N extra
  linarith

theorem two_steps (T : ℕ) (i e : ℤ) (he : e = 1 ∨ e = -1) :
    (N a T i : ℝ) + extra a T ≤ L^2 * ((N a T (i+e+e) : ℝ) + extra a T) := by
  have b := next a T (i+e) e he
  rw [← add_assoc (1:ℤ), lett_step _ _ _ he] at b
  refine (next a T i e he).trans ?_
  have k := mul_le_mul_of_nonneg_left b (pass_pos rrrll_mixed (lett (initial a) (1+i))).le
  rw [← mul_assoc, pass_mul rrrll_mixed] at k
  exact k

theorem diagonal (r T n : ℕ) (i : ℤ) (hi : i.natAbs+n=2*r) :
    (N a T i : ℝ) + extra a T ≤ L^n * (7/6 * (H a r T + extra a T)) := by
  have pos : 0 ≤ extra a T := by unfold extra; positivity
  have low : 0 < L := by linarith [lam_bounds.1]
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    obtain ⟨e,he,u,v⟩ : ∃ e : ℤ, (e=1 ∨ e= -1) ∧
        (i+e).natAbs=i.natAbs+1 ∧ (i+e+e).natAbs=i.natAbs+2 := by
      by_cases k : 0 ≤ i
      · exact ⟨1,.inl rfl, by omega, by omega⟩
      · exact ⟨-1,.inr rfl, by omega, by omega⟩
    match n with
    | 0 =>
      have b : (N a T i : ℝ) ≤ H a r T := by exact_mod_cast outside_level a r T i (by omega)
      rw [pow_zero]
      linarith [(Nat.cast_nonneg (α := ℝ) (H a r T))]
    | 1 =>
      have b : (N a T (i+e) : ℝ) ≤ H a r T := by exact_mod_cast outside_level a r T (i+e) (by omega)
      rw [pow_one]
      refine (next a T i e he).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul ((pass_coeff _).2.trans (by linarith [lam_bounds.1]))
        (add_le_add_left b _) (by positivity) (by positivity)
    | m+2 =>
      rw [pow_add, mul_comm (L^m), mul_assoc]
      exact (two_steps a T i e he).trans
        (mul_le_mul_of_nonneg_left (ih m (by omega) (i+e+e) (by omega)) (sq_nonneg L))

end TurmiteLean.Highways.Uniform
