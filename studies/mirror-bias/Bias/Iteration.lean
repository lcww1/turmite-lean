import Bias.Conditional
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {s : Rotor} {i : ℕ} {x : Mask} {A : Finset Cell} {L M : ℝ}

def costMean (v : Word) (s : Rotor) (i : ℕ) (L M : ℝ) (n : ℕ) (x : Mask)
    (A : Finset Cell) := ∫⁻ w, ENNReal.ofReal (discountedWeight s i L M n x A w) ∂weather v

theorem initialMean (v s i L M x A) :
    costMean v s i L M 0 x A = ENNReal.ofReal (worth L A) := by
  simp [costMean,discountedWeight,footprint,departures]

theorem firstField (v s i L) (m : 1 ≤ M) (n x A) :
    costMean v s i L M (n+1) x A =
    ∫⁻ g, ENNReal.ofReal ((M ^ ind (leaves i (board x g)))⁻¹) *
      costMean v s i L M n (advance x g) (addArc s A (board x g)) ∂plane v := by
  let D := fun (p : (Mask × Finset Cell) × Weather) =>
    discountedWeight s i L M n p.1.1 p.1.2 p.2
  let F := fun z : Tiles × Weather =>
    ENNReal.ofReal ((M ^ ind (leaves i (board x z.1)))⁻¹) *
      ENNReal.ofReal (D ((advance x z.1,addArc s A (board x z.1)),z.2))
  have a : 0 < M := by linarith
  have md : Measurable D :=
    measurable_from_prod_countable_right fun p => discountM s i L M n p.1 p.2
  have mf : Measurable F := by
    have q := (measurable_of_countable (fun j : ℕ => ((M ^ j)⁻¹))).comp (departM i x)
    exact (q.comp measurable_fst).ennreal_ofReal.mul
      (md.comp ((((advanceM x).prodMk (updateM s A x)).comp measurable_fst).prodMk
        measurable_snd)).ennreal_ofReal
  have eq (w : Weather) : ENNReal.ofReal (discountedWeight s i L M (n+1) x A w) =
      F (w 0,rest w) := by
    dsimp [F,D,discountedWeight,footprint,departures]
    rw [pow_add, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  unfold costMean
  simp_rw [eq]
  rw [(weatherSplit v).lintegral_comp mf,lintegral_prod F mf.aemeasurable]
  apply lintegral_congr
  intro g
  dsimp only [F,D]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem costStep (V : Both v) (l : 1 < L) (m : 1 ≤ M) (c : Susceptible v s L M)
    (n : ℕ) (k : AnyKey v x) (h : Stored s i x A) :
    costMean v s i L M (n+1) x A ≤ costMean v s i L M n x A := by
  induction n generalizing x A with
  | zero =>
    rw [firstField _ _ _ _ m,initialMean]
    refine le_trans ?_ (oneLapCost V k h l m c)
    apply lintegral_mono
    intro g
    have a : 0 < M := by linarith
    dsimp only
    rw [initialMean,← ENNReal.ofReal_mul (by positivity), afterOne,div_eq_inv_mul]
  | succ n ih =>
    rw [firstField _ _ _ _ m,firstField v s i L m n]
    apply lintegral_mono_ae
    filter_upwards [(actualLap V k).2] with g e
    exact mul_le_mul_right (ih e.2 (remember h e.1)) _

theorem weightIntegrable (V : Both v) (l : 1 < L) (m : 1 ≤ M) (c : Susceptible v s L M)
    (n : ℕ) (k : AnyKey v x) (h : Stored s i x A) :
    Integrable (discountedWeight s i L M n x A) (weather v) := by
  have b : Antitone fun j => costMean v s i L M j x A :=
    antitone_nat_of_succ_le fun j => costStep V l m c j k h
  have p := b (Nat.zero_le n)
  simp only [initialMean] at p
  refine ⟨(discountM ..).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (discountPos l m s i n x A))).mpr
  exact lt_of_le_of_lt p ENNReal.ofReal_lt_top

theorem weightStep (V : Both v) (l : 1 < L) (m : 1 ≤ M) (c : Susceptible v s L M)
    (n : ℕ) (k : AnyKey v x) (h : Stored s i x A) :
    (∫ w, discountedWeight s i L M (n+1) x A w ∂weather v) ≤
      ∫ w, discountedWeight s i L M n x A w ∂weather v := by
  have g (j) : 0 ≤ᵐ[weather v] discountedWeight s i L M j x A :=
    Eventually.of_forall (discountPos l m s i j x A)
  rw [integral_eq_lintegral_of_nonneg_ae (g _) (discountM ..).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (g _) (discountM ..).aestronglyMeasurable]
  have t := (hasFiniteIntegral_iff_ofReal (g n)).mp
    (weightIntegrable V l m c n k h).hasFiniteIntegral
  exact ENNReal.toReal_mono t.ne (costStep V l m c n k h)

end
end TurmiteLean.Redraw.Probability.Bias
