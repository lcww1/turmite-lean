import Rate.Deviations
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Sequences
open Filter Real
open scoped Topology
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

/-- Tests include both signs, as well as distance to balance and reciprocal
record size. Z can be the compact closure of the bounded-duration records. -/
theorem finiteTests {Z : Type*} [TopologicalSpace Z] [SeqCompactSpace Z]
    (test : ℕ → Z → ℝ) (cont : ∀ j, Continuous (test j))
    (impossible : ∀ z, (∀ j, test j z ≤ 0) → False) :
    ∃ (J : ℕ) (a : ℝ), 0 < a ∧ a ≤ 1 ∧ ∀ z, ∃ j < J, 2*a ≤ test j z := by
  by_contra! bad
  have obtainBad (n : ℕ) : ∃ z, ∀ j < n, test j z < 2 * (1 / ((n:ℝ)+1)) :=
    bad n _ (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
  choose z small using obtainBad
  obtain ⟨x,φ,incr,lim⟩ := SeqCompactSpace.tendsto_subseq z
  apply impossible x
  intro j
  have dec := (tendsto_one_div_add_atTop_nhds_zero_nat.comp incr.tendsto_atTop).const_mul (2:ℝ)
  rw [mul_zero] at dec
  apply le_of_tendsto_of_tendsto ((cont j).continuousAt.tendsto.comp lim) dec
  filter_upwards [incr.tendsto_atTop.eventually (eventually_gt_atTop j)] with n hn
  exact (small (φ n) j hn).le

/-- The first J tests on the fast records are either harmless deterministic
coordinates or dominated by the matching normalised martingale. -/
def sample {Z : Type*} (test : ℕ → Z → ℝ) (J k : ℕ) (bias mass : ℝ) : Prop :=
  ∃ (N : ℕ) (m : Fin N → ℝ) (A : Finset (Fin N)) (S : ℕ → ℕ → Fin N → ℝ),
    (∀ i, 0 ≤ m i) ∧ (∑ i, m i = 1) ∧ mass = ∑ i ∈ A, m i ∧
    (∀ j < J, centred m (S j) k) ∧
    ∀ i ∈ A, ∃ z : Z, ∀ j < J,
      test j z ≤ bias ∨ test j z ≤ 1/(k:ℝ) ∨ test j z * k ≤ S j k i

theorem rare {Z : Type*} [TopologicalSpace Z] [SeqCompactSpace Z]
    (test : ℕ → Z → ℝ) (cont : ∀ j, Continuous (test j))
    (impossible : ∀ z, (∀ j, test j z ≤ 0) → False) :
    ∃ (J : ℕ) (a : ℝ), 0 < a ∧ ∀ (k : ℕ) (b m : ℝ), b ≤ a →
      1/(k:ℝ) ≤ a → sample test J k b m → m ≤ J * exp (-(k:ℝ)*a^2) := by
  obtain ⟨J,a,pos,sm,hit⟩ := finiteTests test cont impossible
  refine ⟨J,a,pos,?_⟩
  rintro k b mass hb hk ⟨N,m,A,S,hm,one,rfl,fair,trace⟩
  apply concentration m hm one A S fair pos sm
  intro i hi
  obtain ⟨z,p⟩ := trace i hi
  obtain ⟨j,hj,large⟩ := hit z
  refine ⟨j,hj,?_⟩
  rcases p j hj with h|h|h
  · linarith
  · linarith
  · exact (mul_le_mul_of_nonneg_right large (by positivity : (0:ℝ) ≤ k)).trans h

end
end TurmiteLean.Redraw.Probability.Rate

