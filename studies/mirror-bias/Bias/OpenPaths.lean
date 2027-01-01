import Bias.Prefixes
import Bias.Distinct
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

theorem pathBound (v : Word) (s : Rotor) (x y : Cell) {k : ℕ}
    (far : 2*(3*k+1) ≤ taxicab (y-x)) :
    (plane v).real {g | Joined s g x y} ≤ 4*chance v s*(25*chance v s^3)^k := by
  let E := fun ds : List Cell => {g | Short s g x ds ∧ ds.length = 3*k+1}
  have sub : {g | Joined s g x y} ⊆ ⋃ ds ∈ itineraries k, E ds := by
    intro g h
    obtain ⟨ds,m,t⟩ := fixedPrefix h far
    exact mem_iUnion.mpr ⟨ds,mem_iUnion.mpr ⟨m,t⟩⟩
  refine (measureReal_mono (μ:=plane v) sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun ds _ => pathChance v s x ds (3*k+1)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have u : ((itineraries k).card : ℝ) ≤ 4*25^k := by exact_mod_cast countPaths k
  refine (mul_le_mul_of_nonneg_right u (pow_nonneg (ch01 v s).1 _)).trans ?_
  rw [pow_succ,pow_mul,mul_pow]
  exact le_of_eq (by ring)

theorem stretch {p : ℝ} (h : 25*p^3 < 1) :
    ∃ D : ℝ, 1 < D ∧ (25*p^3)*D^6 ≤ 1 := by
  have c : Continuous (fun z : ℝ => (25*p^3)*z^6) := by fun_prop
  have u : ∀ᶠ z in 𝓝[>] (1:ℝ), (25*p^3)*z^6 < 1 :=
    (c.tendsto 1 |>.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using h))
  obtain ⟨D,d,a⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] (1:ℝ), 1 < z from self_mem_nhdsWithin).and u).exists
  exact ⟨D,d,a.le⟩

theorem twoPointSmall {s : Rotor} (low : 25*chance v s^3 < 1) : TwoPoint v s := by
  obtain ⟨D,d,a⟩ := stretch low
  have dp : 0 < D := by linarith
  obtain ⟨p,b⟩ := ch01 v s
  refine ⟨4*D^7,D,by positivity,d,?_⟩
  intro x y
  let t := taxicab (y-x)
  rw [le_div_iff₀ (by positivity)]
  by_cases h : 2 ≤ t
  · let k := (t-2)/6
    have e : t ≤ 7+6*k := by unfold k;omega
    have g := pathBound v s x y (k:=k) (by change _ ≤ t;unfold k;omega)
    refine (mul_le_mul g (pow_le_pow_right₀ d.le e) (by positivity) (by positivity)).trans ?_
    rw [pow_add,pow_mul]
    calc
      _ = 4*D^7 * chance v s * ((25*chance v s^3)*D^6)^k := by rw [mul_pow];ring
      _ ≤ 4*D^7 * 1 * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left b (by positivity))
          (pow_le_one₀ (by positivity) a) (by positivity) (by positivity)
      _ = _ := by ring
  · exact mul_le_mul ((measureReal_le_one).trans (by norm_num : (1:ℝ) ≤ 4))
      (pow_le_pow_right₀ d.le (show t ≤ 7 by omega)) (by positivity) (by norm_num)

end
end TurmiteLean.Redraw.Probability.Bias
