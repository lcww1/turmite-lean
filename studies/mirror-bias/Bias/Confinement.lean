import Bias.Quiet
import Bias.Departure
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}
open Paired
open scoped symmDiff


def outside (K R : ℕ) : Set Weather :=
  {w | ∃ x y, 0 < countAt w K x y ∧ (x,y) ∉ rect R}

/-- The remaining exterior exploration input. Each candidate ring is
deterministic. The same comparison must hold at every radius R. -/
def Exploration (v : Word) : Prop :=
  ∀ q : ℕ, ∃ B M L : ℝ, 0 < B ∧ 1 ≤ M ∧ 1 < L ∧
  ∀ᶠ n : ℕ in atTop, ∀ i ≤ 2*(q*n), ∃ W : ℕ → Weather → ℝ,
    let J := fun t => departures i t ∅
    (∫ w, W 0 w / M^J 0 w ∂weather v) ≤ B^n ∧
    (∀ t < 2^n, (∫ w, W (t+1) w / M^J (t+1) w ∂weather v) ≤
      ∫ w, W t w / M^J t w ∂weather v) ∧
    (∀ᵐ w ∂weather v, 0 ≤ W (2^n) w) ∧
    (∀ t ≤ 2^n, Integrable (fun w => W t w / M^J t w) (weather v)) ∧
    (∀ R, ∀ᵐ w ∂weather v, w ∈ outside (2^n) R → L^(R-1) ≤ W (2^n) w)

theorem outerEstimate (V : Both v) {r l : Rotor} (ne : r ≠ l) (bias : chance v l < chance v r)
    (geometry : Turning v r) (explore : Exploration v) :
    ∃ a : ℕ, 0 < a ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (weather v).real (outside (2^n) (a*n)) ≤ C*(1/2:ℝ)^n := by
  obtain ⟨q,h,quietPart⟩ := quietRings ne bias geometry
  obtain ⟨B,M,L,b,m,g,p⟩ := explore q
  obtain ⟨a,k⟩ := pow_unbounded_of_one_lt (4*B*M^h) g
  refine ⟨a+1,by omega,2*(2*q+1:ℝ),?_⟩
  filter_upwards [p,eventually_ge_atTop 1] with n t hn
  let U := outside (2^n) ((a+1)*n)
  let E (i : ℕ) := {w | w ∈ U ∧ volume (rim i) (2^n) ∅ w ≤ (↑(h*n):ℝ)}
  have cost : (weather v).real (⋃ i ∈ Finset.range (2*(q*n)+1), E i) ≤
      (2*q+1:ℝ)*(1/2:ℝ)^n := by
    apply unionRate E
    intro i hi
    obtain ⟨W,init,step,pos,int,z⟩ := t i hi
    apply exterior m b (H:=h*n) (J:=fun t => departures i t ∅) init step pos (int _ le_rfl)
    filter_upwards [departuresBound V i (2^n),z ((a+1)*n)] with w l j e
    refine ⟨by exact_mod_cast l.trans e.2,le_trans ?_ (j e.1)⟩
    refine le_trans ?_ (pow_le_pow_right₀ g.le (show a*n ≤ (a+1)*n-1 by rw [add_mul,one_mul];omega))
    rw [pow_mul M,← mul_pow,pow_mul L]
    have : 0 < M := by linarith
    exact pow_le_pow_left₀ (by positivity) k.le n
  have sub : U ⊆ crowded q h n ∪ ⋃ i ∈ Finset.range (2*(q*n)+1), E i := by
    intro w hw
    by_cases e : w ∈ crowded q h n
    · exact .inl e
    change ¬∀ i ≤ 2*(q*n), (↑(h*n):ℝ) < volume (rim i) (2^n) ∅ w at e
    push Not at e
    obtain ⟨i,hi,j⟩ := e
    exact .inr (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),hw,j⟩)
  have c := (measureReal_mono (μ:=weather v) sub).trans (measureReal_union_le _ _)
  exact c.trans ((add_le_add (quietPart n hn) cost).trans (by linarith))

theorem rangeRedraw (V : Both v) {r l : Rotor} (ne : r ≠ l) (bias : chance v l < chance v r)
    (geometry : Turning v r) (explore : Exploration v) :
    ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ ∀ᵐ w ∂weather v, ∀ᶠ K : ℕ in atTop, ∀ x y,
      (inside (K.log2/(8*b)) x y → K.log2/(8*b)+1 ≤ countAt w K x y) ∧
      (0 < countAt w K x y → inside (a*(K.log2+1)) x y) := by
  obtain ⟨b,h,i⟩ := innerRedraw V
  obtain ⟨a,u,C,c⟩ := outerEstimate V ne bias geometry explore
  refine ⟨b,a,h,u,?_⟩
  filter_upwards [i,ultimately (E:=fun n => outside (2^n) (a*n)) c] with w p t
  obtain ⟨j,q⟩ := eventually_atTop.mp t
  filter_upwards [p,eventually_ge_atTop (2^j)] with K f hk
  intro x y
  refine ⟨f x y,fun e => ?_⟩
  have m : j ≤ K.log2 := (Nat.le_log2 (ne_of_gt (lt_of_lt_of_le (by positivity) hk))).mpr hk
  exact Classical.byContradiction fun bad => q (K.log2+1) (by omega)
    ⟨x,y,e.trans_le (countsMono (x,y) ∅ w Nat.lt_log2_self.le),fun t => bad ((inBox _ _ _).mp t)⟩

end
end TurmiteLean.Redraw.Probability.Bias
