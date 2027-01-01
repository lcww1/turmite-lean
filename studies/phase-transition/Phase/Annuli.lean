import Phase.Growth
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


theorem boundedBox (A : Patch) : ∃ n : ℕ, A ⊆ squareV (2^n) := by
  obtain ⟨j,h⟩ := boxBound A (0,0)
  refine ⟨j,?_⟩
  intro x a
  have b := Nat.lt_two_pow_self (n:=j)
  have w := h x a
  simp only [taxicab,Prod.fst_sub,Prod.snd_sub,sub_zero] at w
  rw [sqV]
  omega

def level (A : Patch) := Nat.find (boundedBox A)
theorem levelSpec (A : Patch) : A ⊆ squareV (2^level A) := Nat.find_spec (boundedBox A)
theorem levelSmall (a : A ⊆ squareV (2^n)) : level A ≤ n := Nat.find_min' (boundedBox A) a

theorem area (A : Patch) : A.card ≤ 9*4^level A := by
  refine (Finset.card_le_card (levelSpec A)).trans ?_
  rw [sqSize]
  let m := level A
  have u : 1 ≤ 2^m := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ (3*2^m)^2 := Nat.pow_le_pow_left (by change 2*2^m+1 ≤ 3*2^m;omega) _
    _ = _ := by rw [mul_pow,← pow_mul,mul_comm m,pow_mul];rfl

def crossing (s : Rotor) (j n : ℕ) : Set Tiles :=
  {g | ∃ a ∈ squareV (2^j), ∃ b ∉ squareV (2^(j+n)), Joined s g a b}

theorem crossingM (s j n) : MeasurableSet (crossing s j n) := by
  simp only [crossing,Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun a => MeasurableSet.inter ?_ (MeasurableSet.iUnion fun b =>
    MeasurableSet.inter ?_ (joinedM s a b))
  · by_cases h : a ∈ squareV (2^j) <;> simp [h]
  · by_cases h : b ∈ squareV (2^(j+n)) <;> simp [h]

/-- Static input only. The field is unconditioned and no lap appears. -/
def Annuli (v : Word) (s : Rotor) (C q : ℝ) :=
  ∀ j n, plane v (crossing s j n) ≤ ENNReal.ofReal (C*q^n)

theorem overshoot {X : Mask} (h : Stored s 0 X A) (g : Tiles) (p : board X g ∈ fits X)
    (m : level A + n < level (addArc s A (board X g))) :
    g ∈ crossing s (level A) n := by
  by_contra a
  refine not_le.mpr m (levelSmall ?_)
  intro b u
  obtain ⟨x,d,f⟩ := contains h g p b u
  by_contra l
  exact a ⟨x,levelSpec A d,b,l,f⟩

theorem weightedSeries {C : ℝ} (c : 0 ≤ C) (b : 0 ≤ q) (a : 1 < t) (l : t*q < 1)
    (g : Annuli v s C q) (j : ℕ) :
    (∑' n, ENNReal.ofReal (t^(n+1)) * plane v (crossing s j n)) ≤
      ENNReal.ofReal (t*C/(1-t*q)) := by
  have u : 0 < t := by linarith
  have r := (hasSum_geometric_of_lt_one (mul_nonneg u.le b) l).mul_left (t*C)
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (t*C*((t*q)^n)) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      refine (mul_le_mul_right (g j n) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity),mul_pow,pow_succ];ring_nf
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) r.summable,r.tsum_eq,
        div_eq_mul_inv]

def scaleCost (t : ℝ) (A : Patch) := ENNReal.ofReal (t^level A)
def penalty (s : Rotor) (j : ℕ) (t : ℝ) (n : ℕ) :=
  (crossing s j n).indicator (fun _ => ENNReal.ofReal (t^(n+1)))

theorem levelStep {X : Mask} {C : ℝ} (V : Both v) (c : 0 ≤ C) (b : 0 ≤ q)
    (a : 1 < t) (l : t*q < 1) (g : Annuli v s C q)
    (m : AnyKey v X) (h : Stored s 0 X A) :
    (∫⁻ f, scaleCost t (addArc s A (board X f)) ∂plane v) ≤
      (1 + ENNReal.ofReal (t*C/(1-t*q))) * scaleCost t A := by
  have z : 0 < t := by linarith
  have e : (∫⁻ f, ∑' n, penalty s (level A) t n f ∂plane v) ≤ ENNReal.ofReal (t*C/(1-t*q)) := by
    have u (n) : Measurable (penalty s (level A) t n) :=
      measurable_const.indicator (crossingM _ _ _)
    rw [lintegral_tsum fun n => (u n).aemeasurable]
    simp only [penalty,lintegral_indicator_const (crossingM _ _ _)]
    exact weightedSeries c b a l g _
  calc
    _ ≤ ∫⁻ f, (1 + ∑' n, penalty s (level A) t n f) * scaleCost t A ∂plane v := by
      apply lintegral_mono_ae
      filter_upwards [(actualLap V m).2] with f v
      let B := addArc s A (board X f)
      by_cases d : level B ≤ level A
      · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ a.le d)).trans
          (le_mul_of_one_le_left' le_self_add)
      let i := level B - level A - 1
      have u : level A + i < level B := by unfold i;omega
      have eq : level B = i+1 + level A := by unfold i;omega
      have w : penalty s (level A) t i f = ENNReal.ofReal (t^(i+1)) :=
        Set.indicator_of_mem (overshoot h f v.1.1 u) _
      refine le_trans ?_ (mul_le_mul_left (le_add_left (ENNReal.le_tsum
        (f:=fun n => penalty s (level A) t n f) i)) _)
      change scaleCost t B ≤ _
      rw [w,scaleCost,scaleCost,eq,pow_add,ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ (show scaleCost t A ≠ ∞ from ENNReal.ofReal_ne_top),lintegral_add_left measurable_const]
      simpa using mul_le_mul_left (add_le_add (le_refl (1:ℝ≥0∞)) e) (scaleCost t A)

end
end TurmiteLean.Redraw.Probability.Phase
