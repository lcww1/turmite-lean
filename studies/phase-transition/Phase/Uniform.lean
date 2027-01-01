import Phase.Annuli
import Phase.Duration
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


variable {X : Mask} {C : ℝ}

theorem rememberSize (s : Rotor) (k : ℕ) (X : Mask) (A : Patch) (w : Weather) :
    A ⊆ footprint s k X A w ∧ elapsed k X w ≤ 8*k*(footprint s k X A w).card := by
  induction k generalizing X A w with
  | zero => simp [Bias.footprint,elapsed]
  | succ k ih =>
    let B := addArc s A (board X (w 0))
    obtain ⟨h,e⟩ := ih (advance X (w 0)) B (rest w)
    have t := (spanSize s (board X (w 0))).trans (Nat.mul_le_mul_left 4
      (Finset.card_le_card (Finset.Subset.trans Finset.subset_union_right h)))
    rw [Bias.footprint,elapsed]
    refine ⟨Finset.Subset.trans Finset.subset_union_left h,?_⟩
    rw [Nat.mul_succ,Nat.add_mul]
    unfold B at t e
    omega

theorem scaleIterate (V : Both v) (c : 0 ≤ C) (b : 0 ≤ q)
    (a : 1 < t) (l : t*q < 1) (g : Annuli v s C q)
    (k : ℕ) (m : AnyKey v X) (h : Stored s 0 X A) :
    (∫⁻ w, scaleCost t (footprint s k X A w) ∂weather v) ≤
      (1 + ENNReal.ofReal (t*C/(1-t*q))) ^ k * scaleCost t A := by
  induction k generalizing X A with
  | zero => simp [Bias.footprint]
  | succ k ih =>
    let M := 1 + ENNReal.ofReal (t*C/(1-t*q))
    let J := fun p : (Mask × Patch) × Weather => footprint s k p.1.1 p.1.2 p.2
    let F := fun z : Tiles × Weather =>
      scaleCost t (J ((advance X z.1,addArc s A (board X z.1)),z.2))
    have hJ : Measurable J :=
      measurable_from_prod_countable_right fun p => footprintM _ _ p.1 p.2
    have mf : Measurable F := (measurable_of_countable (scaleCost t)).comp
      (hJ.comp ((((advanceM X).prodMk (updateM s A X)).comp measurable_fst).prodMk
        measurable_snd))
    change (∫⁻ w, F (w 0,rest w) ∂weather v) ≤ M^(k+1)*scaleCost t A
    rw [(weatherSplit v).lintegral_comp mf,lintegral_prod F mf.aemeasurable]
    calc
      _ ≤ ∫⁻ f, M^k * scaleCost t (addArc s A (board X f)) ∂plane v := by
        apply lintegral_mono_ae
        filter_upwards [(actualLap V m).2] with f e
        exact ih e.2 (remember h e.1)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by unfold M;finiteness),pow_succ,mul_assoc]
        exact mul_le_mul_right (levelStep V c b a l g m h) _

def seed (s : Rotor) := baseCorners s 0
def rangeLevel (s : Rotor) (k : ℕ) (w : Weather) := level (footprint s k ∅ (seed s) w)

theorem deterministicBound (s : Rotor) (k : ℕ) (w : Weather) :
    elapsed k ∅ w ≤ 72*k*4^rangeLevel s k w := by
  refine (rememberSize s k ∅ (seed s) w).2.trans ((Nat.mul_le_mul_left _ (area _)).trans_eq ?_)
  unfold rangeLevel;ring

theorem criticalInput (V : Both v) (c : 0 ≤ C) (b : 0 ≤ q) (u : q < 1)
    (g : Annuli v s C q) :
    ∃ t M : ℝ, 1 < t ∧ 1 ≤ M ∧ ∀ k : ℕ,
      (∫⁻ w, ENNReal.ofReal (t^rangeLevel s k w) ∂weather v) ≤
        ENNReal.ofReal (M^k * t^level (seed s)) := by
  have co : Continuous (fun t : ℝ => t*q) := by fun_prop
  have near : ∀ᶠ t in 𝓝[>] (1:ℝ), t*q < 1 :=
    ((co.tendsto 1).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using u))
  obtain ⟨t,l,j⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] (1:ℝ), 1 < t from self_mem_nhdsWithin).and near).exists
  have z : 0 < t := by linarith
  have e : 0 ≤ t*C/(1-t*q) := div_nonneg (by positivity) (sub_nonneg.mpr j.le)
  refine ⟨t,1+t*C/(1-t*q),l,by linarith,?_⟩
  intro k
  have key : AnyKey v ∅ := ⟨(home_good v).1,_,blank⟩
  have st : Stored s 0 ∅ (seed s) := ⟨Finset.Subset.refl _,by simp⟩
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by norm_num) e,ENNReal.ofReal_one]
  exact scaleIterate V c b l j g k key st

end
end TurmiteLean.Redraw.Probability.Phase
