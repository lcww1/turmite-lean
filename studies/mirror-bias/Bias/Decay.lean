import Bias.Memory
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

def taxicab (u : Cell) := u.1.natAbs + u.2.natAbs
def priceAt (L : ℝ) (u : Cell) := L ^ taxicab u
def worth (L : ℝ) (A : Finset Cell) := ∑ u ∈ A, priceAt L u

/-- Static two-point function on the full diagonal lattice, with no ant or locks. -/
def TwoPoint (v : Word) (s : Rotor) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 1 < D ∧ ∀ x y : Cell,
    (plane v).real {g | Joined s g x y} ≤ C / D ^ taxicab (y-x)

def Susceptible (v : Word) (s : Rotor) (L M : ℝ) : Prop :=
  ∀ x : Cell, (∑' y : Cell, ENNReal.ofReal (priceAt L y) * plane v {g | Joined s g x y})
    ≤ ENNReal.ofReal (M * priceAt L x)

theorem pricePos {L : ℝ} (h : 1 < L) (u : Cell) : 0 ≤ priceAt L u :=
  pow_nonneg (by linarith) _

theorem worthPos {L : ℝ} (h : 1 < L) (A : Finset Cell) : 0 ≤ worth L A :=
  Finset.sum_nonneg fun _ _ => pricePos h _

theorem radialSum {t : ℝ} (h : 0 ≤ t) (u : t < 1) :
    Summable (fun x : Cell => t ^ taxicab x) := by
  have b := summable_geometric_of_lt_one h u
  have m : Summable (fun z : ℤ => t^z.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro b b
  simpa only [taxicab,pow_add] using m.mul_of_nonneg m
    (fun _ => pow_nonneg h _) (fun _ => pow_nonneg h _)

theorem discounted {C D L p : ℝ} {x y : Cell} (c : 0 < C) (d : 1 < D) (l : 1 < L)
    (h : p ≤ C / D ^ taxicab (y-x)) :
    priceAt L y * p ≤ (C * priceAt L x) * (L/D)^taxicab (y-x) := by
  have a : taxicab y ≤ taxicab x + taxicab (y-x) := by
    simp only [taxicab,Prod.fst_sub,Prod.snd_sub];omega
  have z := pow_le_pow_right₀ l.le a
  rw [pow_add] at z
  refine (mul_le_mul_of_nonneg_left h (pricePos l y)).trans ?_
  have g : 0 < D := by linarith
  refine (mul_le_mul_of_nonneg_right z (show 0 ≤ C / D^taxicab (y-x) by positivity)).trans_eq ?_
  rw [div_pow]; unfold priceAt;ring

theorem exponentialMoment {s : Rotor} (t : TwoPoint v s) :
    ∃ L M : ℝ, 1 < L ∧ 1 ≤ M ∧ Susceptible v s L M := by
  obtain ⟨C,D,c,d,h⟩ := t
  obtain ⟨L,l,u⟩ := exists_between d
  have g : 0 < D := by linarith
  have e : 0 ≤ L / D := div_nonneg (by linarith) g.le
  let F := fun x : Cell => (L/D)^taxicab x
  have r : Summable F := radialSum e ((div_lt_one g).mpr u)
  let T := ∑' x : Cell, F x
  refine ⟨L,max 1 (C*T),l,le_max_left _ _,?_⟩
  intro x
  let k := C * priceAt L x
  have hk : 0 ≤ k := mul_nonneg c.le (pricePos l _)
  calc
    _ ≤ ∑' y : Cell, ENNReal.ofReal k * ENNReal.ofReal (F (y-x)) := by
      refine ENNReal.tsum_le_tsum fun y => ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top (plane v) {g | Joined s g x y}),
        ← ENNReal.ofReal_mul (pricePos l _),← ENNReal.ofReal_mul hk]
      exact ENNReal.ofReal_le_ofReal (discounted c d l (h x y))
    _ = ENNReal.ofReal (k*T) := by
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hk]
      congr 1
      unfold T
      rw [ENNReal.ofReal_tsum_of_nonneg (fun x => pow_nonneg e _) r]
      exact (Equiv.subRight x).tsum_eq (fun y => ENNReal.ofReal (F y))
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show k*T = C*T*priceAt L x by unfold k; ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pricePos l _)

end
end TurmiteLean.Redraw.Probability.Bias
