import Rate.Clock
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

/-- A separate compact record space may be used for each duration budget.
The two substantive bridge hypotheses are named, rather than hidden
behind typeclass instances. -/
theorem balancedClock {Ω : Type*} {Z : ℝ → Type*} [MeasurableSpace Ω] [∀ r, TopologicalSpace (Z r)]
    [∀ r, SeqCompactSpace (Z r)] (μ : Measure Ω) [IsProbabilityMeasure μ] (H : ℕ → Ω → ℕ)
    (test : ∀ r, ℕ → Z r → ℝ)
    (cont : ∀ r : ℝ, 0 < r → ∀ j, Continuous (test r j))
    (bridge : ∀ r : ℝ, 0 < r → ∀ z, (∀ j, test r j z ≤ 0) → ∃ ν P Q, limitData ν P Q)
    (records : ∀ r : ℝ, 0 < r → ∀ J (t : ℕ), 0 < t →
       sample (test r) J ⌈r*t⌉₊ 0 (μ.real (frequent H r t))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (H n ω : ℝ) / n) atTop (𝓝 0) := by
  apply zeroRate
  intro r hr
  let mass := fun (_ : ℝ) t => μ.real (frequent H r t)
  have h : ∀ b t, mass b t ≤ 1 := by
    intro b t
    simpa [measureReal_def,mass] using
      (measureReal_mono (μ := μ) (subset_univ (frequent H r t)))
  obtain ⟨δ,c,C,hd,hc,_,e⟩ := exponential (test r) (cont r hr) (bridge r hr) mass h hr
    (by
      intro J t b hb _ ht
      obtain ⟨N,m,A,S,g,o,j,f,k⟩ := records r hr J t ht
      refine ⟨N,m,A,S,g,o,j,f,?_⟩
      intro i hi
      obtain ⟨z,hz⟩ := k i hi
      exact ⟨z,fun l hl => (hz l hl).imp (fun u => le_trans u hb) id⟩)
  exact ⟨c,C,hc,fun n hn => e 0 n le_rfl hd.le hn⟩

/-- The clock evaluated at successive exact completion times. -/
theorem lapMean (H T : ℕ → ℕ) (inv : ∀ k, H (T k) = k) (time : ∀ k, k ≤ T k)
    (rate : Tendsto (fun n : ℕ => (H n : ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (T k : ℝ)/k) atTop atTop := by
  have grows : Tendsto T atTop atTop := tendsto_atTop_mono time tendsto_id
  have h : Tendsto (fun k : ℕ => (k:ℝ)/T k) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Function.comp_def, inv] using rate.comp grows
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have ht := hk.trans_le (time k)
      change 0 < (k : ℝ) / T k
      exact div_pos (by exact_mod_cast hk) (by exact_mod_cast ht)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h

theorem shortShare (H used : ℕ → ℕ) (B : ℕ)
    (budget : ∀ n, used n ≤ B*(H n + 1))
    (rate : Tendsto (fun n : ℕ => (H n : ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (used n : ℝ)/n) atTop (𝓝 0) := by
  have t := (rate.add (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (B:ℝ)
  rw [add_zero,mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => by positivity) (fun n => ?_)
  have h : (used n:ℝ) ≤ B*((H n : ℝ)+1) := by exact_mod_cast budget n
  simpa only [Function.comp_def,mul_div_assoc,add_div,one_div] using
    div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

end
end TurmiteLean.Redraw.Probability.Rate

