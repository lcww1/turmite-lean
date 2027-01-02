import Rate.Compact
import ReturnLaw.Turns
open Real Filter
open scoped Topology
namespace Biased
noncomputable section

open TurmiteLean.Redraw.Probability.Rate

/-- In a compact record space, passing each test in the limit suffices.
There is no assumption that the full sequence of records converges. -/
theorem observable {Z : Type*} [TopologicalSpace Z] [SeqCompactSpace Z]
    (test : ℕ → Z → ℝ) (ct : ∀ j, Continuous (test j))
    (f : Z → ℝ) (cf : Continuous f) (m : ℝ)
    (identify : ∀ z, (∀ j, test j z ≤ 0) → f z = m)
    (record : ℕ → Z) (pass : ∀ j, Tendsto (fun k => test j (record k)) atTop (𝓝 0)) :
    Tendsto (fun k => f (record k)) atTop (𝓝 m) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let extra : ℕ → Z → ℝ := fun j z => if j=0 then ε - dist (f z) m else test (j-1) z
  have hc : ∀ j, Continuous (extra j) := by
    intro j
    by_cases h : j=0
    · simp only [extra,h,ite_true]; exact continuous_const.sub (cf.dist continuous_const)
    · simpa [extra,h] using ct (j-1)
  have impossible : ∀ z, (∀ j, extra j z ≤ 0) → False := by
    intro z hz
    have eq := identify z (fun j => by simpa [extra] using hz (j+1))
    simpa [extra,eq,he.not_ge] using hz 0
  obtain ⟨J,a,ha,_,detect⟩ := finiteTests extra hc impossible
  have ev : ∀ᶠ k : ℕ in atTop, ∀ j ∈ Finset.range J, test (j-1) (record k) < a :=
    (eventually_all_finset (Finset.range J)).mpr fun j _ =>
      (pass (j-1)).eventually (gt_mem_nhds ha)
  filter_upwards [ev] with k hk
  obtain ⟨j,hj,v⟩ := detect (record k)
  have h := hk j (Finset.mem_range.mpr hj)
  by_cases e : j=0 <;> simp only [extra,e,ite_true,ite_false] at v <;> linarith

/-- If the records include empirical signs and a physical clock, the
limiting average sign cannot be smaller than the bias. -/
theorem signFloor {D T : ℕ → ℝ} {d m : ℝ}
    (drift : Tendsto (fun k => D k/T k) atTop (𝓝 (d/4)))
    (signs : Tendsto (fun k => D k/k) atTop (𝓝 m))
    (long : ∀ᶠ k : ℕ in atTop, 4*(k:ℝ) ≤ T k) (hd : 0<d) : d ≤ m := by
  have q := drift.const_mul 4
  rw [show 4*(d/4)=d by ring] at q
  apply le_of_tendsto_of_tendsto q signs
  filter_upwards [long, eventually_gt_atTop 0, drift.eventually
    (lt_mem_nhds (show 0<d/4 by positivity))] with k h hk hp
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have tp : 0<T k := by linarith
  have dp := (lt_div_iff₀ tp).mp hp
  change 4*(D k/T k) ≤ D k/k
  rw [← mul_div_assoc, div_le_div_iff₀ tp kp]
  nlinarith

theorem lapClock {D T : ℕ → ℝ} {d m : ℝ}
    (drift : Tendsto (fun k => D k/T k) atTop (𝓝 (d/4)))
    (signs : Tendsto (fun k => D k/k) atTop (𝓝 m))
    (long : ∀ᶠ k : ℕ in atTop, 4*(k:ℝ) ≤ T k) (hd : 0<d) :
    Tendsto (fun k => T k/k) atTop (𝓝 (4*m/d)) := by
  have pos : 0<d/4 := by positivity
  have h := signs.div drift pos.ne'
  rw [show m/(d/4)=4*m/d by ring] at h
  refine h.congr' ?_
  filter_upwards [long, eventually_gt_atTop 0,drift.eventually (lt_mem_nhds pos)]
    with k h hk hp
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have tp : 0<T k := by linarith
  have dp : 0 < D k := by simpa using (lt_div_iff₀ tp).mp hp
  change D k/k/(D k/T k)=T k/k
  field_simp

/-- H counts completed laps. At an arbitrary move, exactly those laps
contribute to D. This is the transfer to the physical clock. -/
theorem physicalClock {H : ℕ → ℕ} {D : ℕ → ℝ} {d m : ℝ}
    (unbounded : Tendsto H atTop atTop)
    (drift : Tendsto (fun t => D (H t)/t) atTop (𝓝 (d/4)))
    (signs : Tendsto (fun k => D k/k) atTop (𝓝 m)) (hm : 0<m) :
    Tendsto (fun t => (H t:ℝ)/t) atTop (𝓝 (d/(4*m))) := by
  have h := drift.div (signs.comp unbounded) hm.ne'
  rw [show d/4/m=d/(4*m) by ring] at h
  refine h.congr' ?_
  filter_upwards [unbounded.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0,
    (signs.comp unbounded).eventually (lt_mem_nhds hm)] with t hk ht hp
  have tp : (0:ℝ)<t := by exact_mod_cast ht
  have kp : (0:ℝ)<H t := by exact_mod_cast hk
  change 0 < D (H t)/H t at hp
  have dp : 0 < D (H t) := by simpa using (lt_div_iff₀ kp).mp hp
  change D (H t)/t/(D (H t)/H t)=(H t:ℝ)/t
  field_simp

theorem interval {d m lo hi : ℝ} (hd : 0<d) (h : d≤m) (l : lo≤m) (u : m≤hi) :
    d/(4*hi) ≤ d/(4*m) ∧ d/(4*m) ≤ d/(4*max d lo) := by
  constructor
  · exact div_le_div_of_nonneg_left hd.le (by linarith) (by linarith)
  · have v := max_le h l
    exact div_le_div_of_nonneg_left hd.le (by positivity) (by linarith)
end
end Biased
