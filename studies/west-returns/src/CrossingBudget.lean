import Link

/-!
For LLRRL, a cut can be paid by physical right turns at the preceding
ring. The amount allowed per crossing can be arbitrarily large but fixed.
The argument uses Josh Miller's window inequality via PhaseOne.local_time,
and adapts the iteration and interpolation in Density.lean.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Budget
open Filter Asymptotics

/-- At d the crossing count on ring d+1 pays the net loss strictly beyond it. -/
def Paid (K b d t : ℕ) : Prop :=
  snapshot (d+1) t ≤ ((K * crossesRing d t + b : ℕ) : ℤ)

noncomputable instance (K b d t : ℕ) : Decidable (Paid K b d t) := by
  unfold Paid
  infer_instance

noncomputable def tally (K b t : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => tally K b t d + if Paid K b d t then 1 else 0

def Many : Prop := ∃ K b k a : ℕ, ∀ t, First t → R t ≤ k * tally K b t (R t) + a

def scale (K : ℕ) := 50 + 10*K
def floorCost (b : ℕ) := 140 + 10*b
def skip (b : ℕ) := 3*floorCost b + 11

theorem paid_step {K b d t : ℕ} (p : Paid K b d t) :
    scale K * C (d+1) t ≤ (49+10*K) * C d t + floorCost b := by
  unfold Paid at p
  rw [snapshot_eq] at p
  have h := local_time d t
  have u := I_le (d+1) t
  have v := congrArg (fun n => K*n) (split_C d t)
  rw [Nat.mul_add] at v
  unfold scale floorCost
  simp only [Nat.add_mul, Nat.mul_assoc]
  omega

theorem initial (t : ℕ) : C 0 t ≤ t := by
  refine le_trans ?_ ((I_le 0 t).trans (H_le 0 t))
  unfold C I total
  apply Finset.sum_le_sum
  intro z _
  unfold Window.turnsOf Window.readsOf
  apply Finset.card_le_card
  exact Finset.monotone_filter_right _ fun _ _ e => e.1

theorem mono (t : ℕ) {d e : ℕ} (h : d ≤ e) : C e t ≤ C d t := by
  induction e, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih => have := split_C i t; omega

noncomputable def base (K : ℕ) : ℝ := (scale K : ℝ) / (49+10*(K:ℝ))

theorem growth (K : ℕ) : 1 < base K := by
  unfold base scale
  rw [one_lt_div (by positivity)]
  push_cast
  linarith

theorem iterate (K b d t : ℕ) :
    (C d t : ℝ) ≤ (base K)⁻¹ ^ tally K b t d * t + floorCost b := by
  induction d with
  | zero =>
    have init : (C 0 t : ℝ) ≤ t := by exact_mod_cast initial t
    rw [tally,pow_zero,one_mul]
    linarith [Nat.cast_nonneg (α:=ℝ) (floorCost b)]
  | succ d ih =>
    rw [tally]
    by_cases p : Paid K b d t
    · rw [ite_eq_left p,pow_succ]
      have v : (scale K:ℝ) * C (d+1) t ≤
          (49+10*(K:ℝ)) * C d t + floorCost b := by exact_mod_cast paid_step p
      have u : (49+10*(K:ℝ)) * C d t ≤ (49+10*(K:ℝ)) *
          ((base K)⁻¹ ^ tally K b t d * t + floorCost b) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have a : 0 < (scale K:ℝ) := by unfold scale; positivity
      have e : (base K)⁻¹ * (scale K:ℝ) = 49+10*(K:ℝ) := by
        unfold base
        rw [inv_div,div_mul_cancel₀ _ a.ne']
      have f : (scale K:ℝ) = 49+10*(K:ℝ)+1 := by unfold scale; push_cast; ring
      apply le_of_mul_le_mul_left _ a
      rw [mul_add,mul_comm (scale K:ℝ) (_ * _ * _),mul_right_comm _ (t:ℝ),
          mul_assoc _ (base K)⁻¹, e]
      linarith [congrArg (fun x : ℝ => x * (floorCost b:ℝ)) f]
    · rw [ite_eq_right p,Nat.add_zero]
      exact (show (C (d+1) t : ℝ) ≤ C d t by exact_mod_cast mono t (Nat.le_succ d)).trans ih

theorem jump (K b r k T : ℕ) : tally K b T (r+k) ≤ tally K b T r + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,tally]
    split <;> omega

theorem obstruction (K b t : ℕ) (pos : 1 ≤ t) :
    (tally K b t (R t):ℝ) ≤ Real.log t / Real.log (base K) + skip b := by
  let d := R t - skip b
  have hlog := Real.log_pos (growth K)
  have small : (tally K b t d : ℝ) ≤ Real.log t / Real.log (base K) := by
    by_cases h : R t ≤ skip b
    · have e : d=0 := Nat.sub_eq_zero_of_le h
      rw [e,tally,Nat.cast_zero]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast pos)) hlog.le
    have big : floorCost b + 1 ≤ C d t := by
      have u := local_time d t
      have w := reach (d+1) t
      unfold d skip at *
      omega
    have a : (floorCost b:ℝ)+1 ≤ C d t := by exact_mod_cast big
    have k : 1 ≤ (base K)⁻¹ ^ tally K b t d * t := by linarith [iterate K b d t]
    have bpos : 0 < base K := zero_lt_one.trans (growth K)
    have pw : (base K)^tally K b t d ≤ t := by
      calc
        _ = (base K)^tally K b t d * 1 := by ring
        _ ≤ (base K)^tally K b t d * ((base K)⁻¹ ^ tally K b t d * t) :=
          mul_le_mul_of_nonneg_left k (by positivity)
        _ = _ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ bpos.ne',one_pow,one_mul]
    rw [le_div_iff₀ hlog, ← Real.log_pow]
    exact Real.log_le_log (by positivity) pw
  have j := jump K b d (R t-d) t
  rw [Nat.add_sub_of_le (show d ≤ R t from Nat.sub_le _ _)] at j
  have u : tally K b t (R t) ≤ tally K b t d + skip b := by unfold d at *; omega
  exact (show (tally K b t (R t):ℝ) ≤ tally K b t d + (skip b:ℝ)
    by exact_mod_cast u).trans (add_le_add_left small _)

end TurmiteLean.Highways.PhaseOne.Budget
