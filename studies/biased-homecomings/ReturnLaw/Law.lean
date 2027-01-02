import ReturnLaw.Clock
import ReturnLaw.Boundary
open Real Filter
open scoped Topology
namespace Biased
noncomputable section

open TurmiteLean.Redraw.Probability.Rate

/-- The two finite expected signs bound every candidate. The interval
can be chosen separately for each tolerance. -/
def signBoxes {Z : Type*} (test : ℕ → Z → ℝ) (f : Z → ℝ) (m : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ l u : ℝ, l ≤ m ∧ m ≤ u ∧ u-l < ε ∧
    ∀ z, (∀ j, test j z ≤ 0) → l ≤ f z ∧ f z ≤ u

theorem signID {Z : Type*} {test : ℕ → Z → ℝ} {f : Z → ℝ} {m : ℝ}
    (boxes : signBoxes test f m) (z : Z) (pass : ∀ j, test j z ≤ 0) :
    f z = m := by
  by_contra bad
  obtain ⟨l,u,hl,hu,small,h⟩ := boxes _ (abs_pos.mpr (sub_ne_zero.mpr bad))
  obtain ⟨a,b⟩ := h z pass
  rcases le_total m (f z) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at small; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at small; linarith

/-- Main pathwise reduction. D k is the signed sum through k laps.
Clock identities, compact records, tests and finite sign enclosures
are explicit hypotheses. Neither rate limit is assumed. -/
theorem twoClocks {Z : Type*} [TopologicalSpace Z] [SeqCompactSpace Z]
    {d m : ℝ} (hd : 0<d) (D T : ℕ → ℝ) (H : ℕ → ℕ)
    (grow : Tendsto H atTop atTop)
    (long : ∀ k : ℕ, 4*(k:ℝ) ≤ T k)
    (finish : ∀ k, ∃ n : ℕ, T k=n ∧ H n=k)
    (drift : Tendsto (fun t => D (H t)/t) atTop (𝓝 (d/4)))
    (test : ℕ → Z → ℝ) (ct : ∀ j, Continuous (test j))
    (f : Z → ℝ) (cf : Continuous f)
    (boxes : signBoxes test f m)
    (record : ℕ → Z)
    (sign : ∀ᶠ k in atTop, f (record k) = D k/k)
    (pass : ∀ j, Tendsto (fun k => test j (record k)) atTop (𝓝 0)) :
    d ≤ m ∧ Tendsto (fun t => (H t:ℝ)/t) atTop (𝓝 (d/(4*m))) ∧
    Tendsto (fun k => T k/k) atTop (𝓝 (4*m/d)) := by
  have signs := (observable test ct f cf m (signID boxes) record pass).congr' sign
  choose n clk count using finish
  have large : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro k
    have h := long k
    rw [clk] at h
    have q : (k:ℝ) ≤ n k := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    exact_mod_cast q
  have endDrift : Tendsto (fun k => D k/T k) atTop (𝓝 (d/4)) := by
    refine (drift.comp large).congr' (Eventually.of_forall fun k => ?_)
    simp [clk,count]
  have h := signFloor endDrift signs (Eventually.of_forall long) hd
  exact ⟨h, physicalClock grow drift signs (hd.trans_le h),
    lapClock endDrift signs (Eventually.of_forall long) hd⟩

/-- Conditional on the duration ledger, the finite test argument works
at the exact threshold, with constants common to all histories S. -/
theorem fast {Z S : Type*} [TopologicalSpace Z] [SeqCompactSpace Z]
    {a b m u : ℝ} (norm : a+b=1) (bias : b<a) (hm : 0<m)
    (above : (a-b)/(4*m)<u)
    (test : ℕ → Z → ℝ) (ct : ∀ j, Continuous (test j))
    (f : Z → ℝ) (boxes : signBoxes test f m)
    (ledger : ∀ z, (∀ j, test j z ≤ 0) → ∃ L, L≤1/u ∧ account a b (f z) L)
    (mass : S → ℕ → ℝ) (unit : ∀ s t, mass s t ≤ 1)
    (records : ∀ J s t, 0<t → sample test J ⌈u*(t:ℕ)⌉₊ 0 (mass s t)) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ s t, 0<t → mass s t ≤ C*exp (-c*t) := by
  have d := sub_pos.mpr bias
  have up : 0<u := lt_trans (by positivity) above
  have impossible : ∀ z, (∀ j, test j z ≤ 0) → False := by
    intro z pass
    obtain ⟨L,le,data⟩ := ledger z pass
    rw [signID boxes z pass] at data
    rw [exactMean norm bias data] at le
    have h := (div_le_div_iff₀ d up).mp le
    linarith [(div_lt_iff₀ (by positivity : 0<4*m)).mp above]
  obtain ⟨J,r,hr,est⟩ := rare test ct impossible
  refine ⟨u*r^2, (J:ℝ)+exp r, by positivity, by positivity, ?_⟩
  intro s t ht
  let k := ⌈u*(t:ℝ)⌉₊
  have kt : u*t ≤ (k:ℝ) := Nat.le_ceil _
  have kp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) kt
  by_cases big : 1/(k:ℝ) ≤ r
  · apply (est k 0 _ hr.le big (records J s t ht)).trans
    apply mul_le_mul (by linarith [exp_pos r]) _ (exp_pos _).le (by positivity)
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right kt (sq_nonneg r)]
  · have small := (lt_div_iff₀ kp).mp (not_le.mp big)
    have aux := mul_le_mul_of_nonneg_left kt hr.le
    have lim : 0 ≤ r + -(u*r^2)*(t:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left (aux.trans small.le) hr.le]
    apply (unit s t).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (Nat.cast_nonneg (α := ℝ) J)) (exp_pos _).le)
    rw [← exp_add]
    exact one_le_exp_iff.mpr lim
end
end Biased
