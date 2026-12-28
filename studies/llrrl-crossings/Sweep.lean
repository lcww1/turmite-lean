import Link

/-! Good cuts may occur at different times. Use increasing cut indices
and decreasing running radii, so every change of horizon can only reduce
the pre-turn count at the next cut. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror Filter Asymptotics
open Real (log)

theorem radius_mono : Monotone R := by
  intro t T le
  exact Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right le 1))

theorem radius_step (t : ℕ) : R (t+1) ≤ R t + 1 := by
  rw [sameRadius]
  unfold RRRLL.farthest
  rw [Finset.range_add_one, Finset.sup_insert]
  refine max_le ?_ (Nat.le_succ _)
  rw [RRRLL.run]
  exact (RRRLL.dist_step _ _).2.trans (Nat.add_le_add_right
    (Finset.le_sup (f := fun u => RRRLL.dist (RRRLL.run start u).site start.site)
      (Finset.mem_range.mpr (Nat.lt_succ_self t))) 1)

theorem first_radius {r T : ℕ} (hr : 0 < r) (le : r ≤ R T) :
    ∃ t, First t ∧ R t = r := by
  have ex : ∃ t, r ≤ R t := ⟨T,le⟩
  have ge := Nat.find_spec ex
  have pos : 1 ≤ Nat.find ex := by
    by_contra! h
    rw [show Nat.find ex = 0 by omega] at ge
    have z : R 0 = 0 := by decide +kernel
    omega
  have h := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
  have next := radius_step (Nat.find ex - 1)
  rw [Nat.sub_add_cancel pos] at next
  exact ⟨Nat.find ex,⟨pos,fun u _ hu => lt_of_lt_of_le
    (lt_of_not_ge (Nat.find_min ex hu)) ge⟩, by omega⟩

theorem time_mono (d : ℕ) : Monotone (H d) := by
  classical
  intro t T le
  unfold H Window.windowTime
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono le))

/-- A rectangle is indexed by cut and running radius. Every time in the
radius interval is eligible, including the time spent on excursions. -/
def Hit (j r w : ℕ) := ∃ t d : ℕ, r ≤ R t ∧ R t < r+w ∧ j ≤ d ∧ d < j+w ∧ Good d t

def Windows (k w b : ℕ) := ∀ T r j : ℕ, b < r → r+w ≤ R T → k*(j+w) ≤ r → Hit j r w

def BoundedGaps : Prop := ∃ k w b : ℕ, 0 < k ∧ 0 < w ∧ Windows k w b

theorem windows_of_broad (h : Broad) : BoundedGaps := by
  obtain ⟨k,b,hk,h⟩ := h
  refine ⟨k,1,b,hk,by decide,fun T r j big within near => ?_⟩
  obtain ⟨t,ht,eq⟩ := first_radius (r:=r) (T:=T) (by omega) (by omega)
  have le : j ≤ R t / k := by
    rw [eq,Nat.le_div_iff_mul_le hk,mul_comm]
    rw [Nat.mul_add,Nat.mul_one] at near
    omega
  exact ⟨t,j,eq.ge,by omega,le_rfl,by omega,paid_interior (h t ht (by omega)) j le⟩

theorem sweep {k w b : ℕ} (h : Windows k w b) (T n : ℕ)
    (room : b+695+(k+2)*(n*w) ≤ R T) :
    ∃ v, R T ≤ R v + n*w ∧ (H (n*w) v:ℝ) ≤ (98/99:ℝ)^n * T + 693 := by
  induction n with
  | zero =>
    refine ⟨T,by simp,?_⟩
    rw [zero_mul,pow_zero,one_mul]
    have a : (H 0 T:ℝ) ≤ T := by exact_mod_cast H_le 0 T
    linarith
  | succ n ih =>
    rw [Nat.succ_mul n w] at room ⊢
    have prev := Nat.mul_le_mul_left (k+2) (Nat.le_add_right (n*w) w)
    obtain ⟨v,hv,paid⟩ := ih (by omega)
    let r := R T - (n*w+w)
    have bound : b+695+k*(n*w+w)+2*(n*w+w) ≤ R T := by
      rw [Nat.add_mul] at room; omega
    obtain ⟨t,d,lo,hi,left,right,good⟩ := h T r (n*w)
      (by unfold r; omega) (by unfold r; omega) (by unfold r; omega)
    have tv : t ≤ v := by
      by_contra! a
      have := radius_mono a.le
      unfold r at hi
      omega
    have one : (H d t:ℝ) ≤ H (n*w) v := by
      exact_mod_cast (H_anti left t).trans (time_mono _ tv)
    have two : (H (n*w+w) t:ℝ) ≤ H (d+1) t := by exact_mod_cast H_anti right t
    refine ⟨t,by unfold r at lo;omega,?_⟩
    rw [pow_succ]
    linarith only [paid,one,two,contract d t good]

theorem windows_bound {k w b : ℕ} (h : Windows k w b) (T n : ℕ)
    (room : b+695+(k+2)*(n*w) ≤ R T) :
    (n:ℝ) ≤ log T / log (99/98) := by
  obtain ⟨v,hv,c⟩ := sweep h T n room
  have big : 694 ≤ H (n*w) v := by
    rw [Nat.add_mul] at room
    have := reach (n*w) v
    omega
  have r : (694:ℝ) ≤ H (n*w) v := by exact_mod_cast big
  have a : 1 ≤ (98/99:ℝ)^n*T := by linarith
  have pw : (99/98:ℝ)^n ≤ T := by
    calc
      _ = (99/98:ℝ)^n * 1 := by ring
      _ ≤ (99/98:ℝ)^n * ((98/99:ℝ)^n*T) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  rw [le_div_iff₀ base_pos, ← Real.log_pow]
  exact Real.log_le_log (by positivity) pw

theorem upper_windows (h : BoundedGaps) :
    (fun T : ℕ => (R T:ℝ)) =O[atTop] fun T : ℕ => log T := by
  obtain ⟨k,w,b,_,wp,h⟩ := h
  let K := (k+2)*w
  have kp : 0 < K := by unfold K; positivity
  refine IsBigO.of_bound ((K:ℝ)*(1/log (99/98)+1) + (b+695:ℕ)) ?_
  filter_upwards [RRRLL.tendsto_log.eventually_ge_atTop 1] with T hl
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by linarith : 0 ≤ log T)]
  let n := (R T - (b+695)) / K
  have le : (n:ℝ) ≤ log T / log (99/98) := by
    by_cases big : b+695 ≤ R T
    · apply windows_bound h
      have a : K*n ≤ R T - (b+695) := Nat.mul_div_le _ _
      have e : (k+2)*(n*w) = K*n := by unfold K; ring
      omega
    · have e : n = 0 := by simp [n,Nat.sub_eq_zero_of_le (by omega : R T ≤ b+695)]
      rw [e,Nat.cast_zero]
      exact div_nonneg (by linarith) base_pos.le
  have small : R T ≤ K*(n+1) + (b+695) := by
    have x : (R T-(b+695))%K + K*n = R T-(b+695) := Nat.mod_add_div _ _
    have := Nat.mod_lt (R T-(b+695)) kp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have z : (R T:ℝ) ≤ (K:ℝ)*(n+1)+(b+695:ℕ) := by exact_mod_cast small
  have x := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) K)
  have y := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (b+695))
  have v := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) K)
  simp only [div_eq_mul_inv] at *
  linarith

theorem windows_iff_upper : BoundedGaps ↔
    ((fun T : ℕ => (R T:ℝ)) =O[atTop] fun T : ℕ => log T) :=
  ⟨upper_windows, fun h => windows_of_broad (broad_of_upper h)⟩

end TurmiteLean.Highways.PhaseOne
