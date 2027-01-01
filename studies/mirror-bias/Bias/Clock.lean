import Locks
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- Local alternatives for a pair. I and J are the initial indicator and
forecast final indicator of a majority lock, Y the forecast minority exit. -/
def casesAtHome (a b I J Y : ℝ) : Prop :=
  (I=1 ∧ J ≤ a ∧ 0 ≤ Y) ∨
  (I=0 ∧ J ≤ a ∧ b ≤ Y) ∨
  (I=0 ∧ ∃ z ≥ (0:ℝ), J ≤ a*(z+a*b) ∧ b^2+b*z ≤ Y)

theorem minority {a b I J Y : ℝ} (hb : 0 ≤ b) (ab : a+b=1)
    (cases : casesAtHome a b I J Y) :
    b^2 + b*(J-I) ≤ (1+a^2)*Y := by
  rcases cases with ⟨rfl,h,j⟩|⟨rfl,h,j⟩|⟨rfl,z,h,k,l⟩
  · linarith only [mul_nonneg (show 0 ≤ 1+a^2 by positivity) j,
      mul_le_mul_of_nonneg_left h hb,congrArg (fun u => u*b) ab]
  · linarith only [mul_le_mul_of_nonneg_left h hb,congrArg (fun u => u*b) ab,
      mul_le_mul_of_nonneg_left j (show 0 ≤ 1+a^2 by positivity),
      mul_nonneg (sq_nonneg a) hb]
  · have t : 0 ≤ 1+a^2-a := by nlinarith [sq_nonneg (a-1/2)]
    linarith only [mul_le_mul_of_nonneg_left k hb,
      mul_le_mul_of_nonneg_left l (show 0 ≤ 1+a^2 by positivity),
      mul_nonneg (mul_nonneg hb h) t]

/-- A finite sum statement. No stationary distribution is used. -/
theorem pairLedger {a b : ℝ} (hb : 0 ≤ b) (ab : a+b=1)
    (I J Y : ℕ → ℝ) (m : ℕ)
    (localCases : ∀ i < m, casesAtHome a b (I i) (J i) (Y i)) :
    m*b^2 + b*(I m - I 0) ≤
    (1+a^2)*(∑ i ∈ Finset.range m, Y i) +
    b*(∑ i ∈ Finset.range m, (I (i+1) - J i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih (fun i hi => localCases i (by omega)),
      minority hb ab (localCases m (by omega))]

/-- Pending signs and the incomplete lap are the only errors on the clock. -/
theorem clockError {D S U N t m n Z : ℝ}
    (turn : 2*D=2*S-U) (count : m=t/4+N/2)
    (pending : |U| ≤ N) (time : t ≤ n) (steps : |S-Z| ≤ |m-n/4|+1) :
    |D-Z| ≤ N+(n-t)/4+1 := by
  rcases abs_le.mp pending with ⟨a,b⟩
  rcases abs_le.mp steps with ⟨c,d⟩
  rcases le_total 0 (m-n/4) with u|u
  · rw [abs_of_nonneg u] at c d
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [abs_of_nonpos u] at c d
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sumDistance (e : ℕ → ℝ) (b : ∀ i, |e i| ≤ 1) (m k : ℕ) :
    |(∑ i ∈ Finset.range m, e i) - ∑ i ∈ Finset.range k, e i| ≤ |(m:ℝ)-k| := by
  have h (j i : ℕ) (u : i ≤ j) :
      |(∑ t ∈ Finset.range j, e t) - ∑ t ∈ Finset.range i, e t| ≤ |(j:ℝ)-i| := by
    rw [← Finset.sum_range_add_sum_Ico e u,add_sub_cancel_left,
      abs_of_nonneg (sub_nonneg.mpr (show (i:ℝ) ≤ j by exact_mod_cast u))]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => b i)).trans
      (by simp [Nat.cast_sub u]))
  rcases le_total k m with r|r
  · exact h m k r
  · rw [abs_sub_comm,abs_sub_comm (m:ℝ)]
    exact h k m r

/-- The physical clock uses an integer prefix even between lap boundaries. -/
theorem roundedClock (e : ℕ → ℝ) (b : ∀ i, |e i| ≤ 1) {m n : ℕ}
    {D U N t : ℝ} (turn : 2*D=2*(∑ i ∈ Finset.range m, e i)-U)
    (count : (m:ℝ)=t/4+N/2) (pending : |U| ≤ N) (time : t ≤ n) :
    |D - ∑ i ∈ Finset.range (n/4), e i| ≤ N+((n:ℝ)-t)/4+1 := by
  apply clockError turn count pending time
  refine (sumDistance e b m (n/4)).trans ?_
  have a : (↑(n/4:ℕ):ℝ)*4 ≤ n := by exact_mod_cast (show n/4*4 ≤ n by omega)
  have c : (n:ℝ) < (↑(n/4:ℕ):ℝ)*4+4 := by exact_mod_cast (show n < n/4*4+4 by omega)
  have r := abs_le.mp (le_refl |(m:ℝ)-n/4|)
  exact abs_le.mpr ⟨by linarith [r.1],by linarith [r.2]⟩

/-- Transfer a signed lower bound and a minority lower bound to all returns. -/
theorem unsigned {a b n H L err noise : ℝ} (gap : 0 < 1+a^2-2*b^2)
    (signed : n*(a-b)/4 - err ≤ H - 2*L)
    (rareSide : b^2*H ≤ (1+a^2)*L + noise) :
    ((1+a^2)*(n*(a-b)/4 - err) - 2*noise)/(1+a^2-2*b^2) ≤ H := by
  rw [div_le_iff₀ gap]
  linarith only [rareSide,mul_le_mul_of_nonneg_left signed (show 0 ≤ 1+a^2 by positivity)]

theorem endpoint {n H L err noise : ℝ}
    (signed : n/12 - err ≤ H-2*L) (rareSide : H/13 ≤ L+noise) :
    13/132*n - 13/11*(err+2*noise) ≤ H := by linarith

theorem constants :
    (1/3:ℝ)^2 / (1+(2/3:ℝ)^2) = 1/13 ∧
    (2/3-1/3:ℝ)/(4*(1-2*(1/13))) = 13/132 := by norm_num

end
end TurmiteLean.Redraw.Probability.Bias
