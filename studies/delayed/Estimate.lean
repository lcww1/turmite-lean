import Window
import WordLower

/-! From a delayed clock to a distance estimate. The time and recurrence
arguments are adapted from Miller's Growth.lean. Coordinates here are
east and south positive, with an arbitrary initial site. -/
set_option autoImplicit false
set_option linter.concreteInstances false
namespace Window
open Ant hiding norm flip
open Filter Asymptotics
variable [clk : Clock]

def Ready (s : World) := PoseOK s ∧ {p | clk.label (s.v p) ≠ 0}.Finite

def farthest (s : World) (T : ℕ) : ℕ :=
  (Finset.range (T+1)).sup fun t => WordAnt.distInf (walk s t).p s.p

def timeWithin (s : World) (R T : ℕ) : ℕ :=
  ((Finset.range T).filter fun t => WordAnt.distInf (walk s t).p s.p ≤ R).card

theorem dist_step (s : World) (x : P) :
    WordAnt.distInf (step s).p x ≤ WordAnt.distInf s.p x + 1 := by
  change WordAnt.distInf (go s.p (out s)) x ≤ _
  cases out s <;> simp only [WordAnt.distInf, go] <;> omega

theorem dist_back (s : World) (x : P) (t i : ℕ) :
    WordAnt.distInf (walk s (t + i)).p x ≤ WordAnt.distInf (walk s t).p x + i := by
  induction i with
  | zero => simp
  | succ i ih => have := (dist_step (walk s (t + i)) x); change WordAnt.distInf (step (walk s (t + i))).p x ≤ _; omega

/-- The number of times `t < n` at distance `a` or more from the starting site. -/
def timeBeyond (s : World) (a n : ℕ) : ℕ :=
  ((Finset.range n).filter fun t => a ≤ WordAnt.distInf (walk s t).p s.p).card

/-- To get far out, the ant has to spend time far out. -/
theorem le_beyond (s : World) (a T : ℕ) : farthest s T ≤ a + timeBeyond s a T := by
  refine Finset.sup_le fun t ht => ?_
  have ht : t ≤ T := by simpa [Nat.lt_succ_iff] using ht
  by_contra h
  push Not at h
  have z : WordAnt.distInf (walk s 0).p s.p = 0 := by simp [walk, WordAnt.distInf]
  have far : ∀ i < WordAnt.distInf (walk s t).p s.p - a, i + 1 ≤ t := by
    intro i hi
    have := dist_back s s.p 0 t
    rw [zero_add, z] at this
    omega
  have sub : (Finset.range (WordAnt.distInf (walk s t).p s.p - a)).image (fun i => t - (i + 1)) ⊆
      (Finset.range T).filter fun u => a ≤ WordAnt.distInf (walk s u).p s.p := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have hi := Finset.mem_range.mp hi
    have l := far i hi
    have b := dist_back s s.p (t - (i + 1)) (i + 1)
    rw [Nat.sub_add_cancel l] at b
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have c := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn, Finset.card_range] at c
  · unfold timeBeyond at h; omega
  · intro i hi j hj e
    have := far i (by simpa using hi)
    have := far j (by simpa using hj)
    simp only at e
    omega

theorem within_add_beyond (s : World) (R T : ℕ) :
    timeWithin s R T + timeBeyond s (R + 1) T = T := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.range T)
    (fun t => WordAnt.distInf (walk s t).p s.p ≤ R)
  rw [Finset.card_range] at this
  refine Eq.trans ?_ this
  unfold timeWithin timeBeyond
  congr 2
  exact Finset.filter_congr fun t _ => by omega

/-! ## The time far from a finite start -/
/-- From a finite start, the time at distance `c + r` or more falls by the factor 49/50 with each
further step in `r`, up to a constant. The constants depend on the start. -/
theorem beyond_le {s : World} (h : Ready s) : ∃ c K : ℕ, ∀ r n : ℕ,
    (timeBeyond s (c + r) n : ℝ) ≤ (49 / 50) ^ r * n + K := by
  obtain ⟨c, hc⟩ := layer_finite s h.1 h.2
  refine ⟨c + Ant.norm s.p + 1, 147 * nonzero s + 350, fun r n => ?_⟩
  refine le_trans ?_ ((hc r n).trans (by push_cast; linarith))
  unfold timeBeyond windowTime
  refine Nat.cast_le.mpr (Finset.card_le_card fun t ht => ?_)
  classical
  obtain ⟨ht, k⟩ := Finset.mem_filter.mp ht
  simp only [Finset.mem_filter]
  refine ⟨ht, ?_⟩
  change c + r ≤ Ant.norm (Ant.nw (walk s t).p (walk s t).d)
  simp only [WordAnt.distInf, Ant.norm] at k ⊢
  cases (walk s t).d <;> simp only [Ant.nw] <;> omega

omit clk in
theorem log_pos' : 0 < Real.log (50 / 49) := Real.log_pos (by norm_num)

/-- **Upper bound.** From every finite start the greatest distance is at most
`log T / log (50/49)` plus a constant that depends on the start. -/
theorem upper {s : World} (h : Ready s) :
    ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → (farthest s T : ℝ) ≤ Real.log T / Real.log (50 / 49) + C := by
  obtain ⟨c, K, hb⟩ := beyond_le h
  refine ⟨c + K + 2, fun T hT => ?_⟩
  have T0 : (0 : ℝ) < T := by exact_mod_cast hT
  set r := ⌈Real.log T / Real.log (50 / 49)⌉₊ with hr
  have r1 : Real.log T / Real.log (50 / 49) ≤ r := Nat.le_ceil _
  have r2 : (r : ℝ) < Real.log T / Real.log (50 / 49) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by exact_mod_cast hT)) log_pos'.le)
  have small : (49 / 50 : ℝ) ^ r * T ≤ 1 := by
    have k : (T : ℝ) ≤ (50 / 49) ^ r := by
      rw [← Real.log_le_log_iff T0 (by positivity), Real.log_pow]
      exact (div_le_iff₀ log_pos').mp r1
    calc (49 / 50 : ℝ) ^ r * T ≤ (49 / 50) ^ r * (50 / 49) ^ r :=
          mul_le_mul_of_nonneg_left k (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have f : (farthest s T : ℝ) ≤ c + r + timeBeyond s (c + r) T := by
    exact_mod_cast le_beyond s (c + r) T
  have := hb r T
  linarith

/-- **Nearly all the time is spent near the start.** For each `ε > 0` there is a distance `R` such that
the ant is within `R` of its starting site for all but a share `ε` of the time, up to a constant. -/
theorem mostly_near {s : World} (h : Ready s) (ε : ℝ) (hε : 0 < ε) :
    ∃ (R : ℕ) (C : ℝ), ∀ T : ℕ, (1 - ε) * T - C ≤ timeWithin s R T := by
  obtain ⟨c, K, hb⟩ := beyond_le h
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (49 / 50 : ℝ) < 1)
  refine ⟨c + r, K, fun T => ?_⟩
  have a : (timeWithin s (c + r) T : ℝ) + timeBeyond s (c + r + 1) T = T := by
    exact_mod_cast within_add_beyond s (c + r) T
  have b := hb (r + 1) T
  have d : (49 / 50 : ℝ) ^ (r + 1) * T ≤ ε * T := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg T)
    rw [pow_succ]
    have : (0 : ℝ) < (49 / 50) ^ r := by positivity
    linarith
  rw [← add_assoc] at b
  linarith

/-- **Some site is visited again and again.** From every finite start there is a site to which the ant
returns at arbitrarily late times. The proof does not say which. -/
theorem some_site_forever {s : World} (h : Ready s) :
    ∃ x : P, ∀ N : ℕ, ∃ t ≥ N, (walk s t).p = x := by
  obtain ⟨R, C, hR⟩ := mostly_near h (1/2) (by norm_num)
  by_contra c
  push Not at c
  choose N hN using c
  let B : Finset P := Finset.Icc (s.p.1 - R) (s.p.1 + R) ×ˢ Finset.Icc (s.p.2 - R) (s.p.2 + R)
  let M := B.sup N
  have late : ∀ t, WordAnt.distInf (walk s t).p s.p ≤ R → t < M := by
    intro t d
    by_contra k
    push Not at k
    have m : (walk s t).p ∈ B := by
      simp only [B, Finset.mem_product, Finset.mem_Icc, WordAnt.distInf] at d ⊢; omega
    exact hN _ t ((Finset.le_sup (f := N) m).trans k) rfl
  have b : ∀ T, timeWithin s R T ≤ M := by
    intro T
    rw [← Finset.card_range M]
    exact Finset.card_le_card fun t ht => Finset.mem_range.mpr (late t (Finset.mem_filter.mp ht).2)
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * (M + C))
  have := hR T
  have b' : (timeWithin s R T : ℝ) ≤ M := by exact_mod_cast b T
  linarith

end Window
