import Escape.Transience
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {v : Word}

def state : ℕ → Mask → Home.Stream → Mask
  | 0,x,_ => x
  | n+1,x,w => state n (w 0 x) (skip w)

theorem last_step (n : ℕ) (x : Mask) (w : Home.Stream) :
    state (n+1) x w = w n (state n x w) ∧
    Home.visits (n+1) x w = Home.visits n x w + if state (n+1) x w = ∅ then 1 else 0 := by
  induction n generalizing x w with
  | zero => simp [state,Home.visits];rfl
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (w 0 x) (skip w)
    constructor
    · exact a
    · rw [Home.visits,b,← Nat.add_assoc];rfl

theorem location (n : ℕ) (w : Home.Stream) : state n ∅ w = atLap w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(last_step n ∅ w).1,ih,atLap]

def hereAt (n : ℕ) (x z : Mask) : Set Home.Stream := {w | state n x w = z}

theorem split_at (n : ℕ) (x z : Mask) :
    hereAt (n+1) x z = ⋃ y, branch x y (hereAt n y z) := by
  ext w
  simp [hereAt,branch,state]

theorem here_meas (n : ℕ) (x z : Mask) : MeasurableSet (hereAt n x z) := by
  induction n generalizing x with
  | zero => by_cases e : x=z <;> simp [hereAt,state,e]
  | succ n ih =>
    rw [split_at]
    exact MeasurableSet.iUnion fun y => branch_meas _ _ (ih y)

theorem here_law (V : Both v) (n : ℕ) (x z : Mask) :
    Home.law V (hereAt (n+1) x z) = ∑' y, kernel v x y * Home.law V (hereAt n y z) := by
  rw [split_at,measure_iUnion _ (fun y => branch_meas _ _ (here_meas n y z))]
  · exact tsum_congr fun y => factor V _ _ (here_meas _ _ _)
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ a b => ne (a.1.symm.trans b.1)

theorem onward (V : Both v) (n : ℕ) (x y z : Mask) :
    Home.law V (hereAt n x y) * kernel v y z ≤ Home.law V (hereAt (n+1) x z) := by
  induction n generalizing x with
  | zero =>
    by_cases e : x=y
    · subst x
      rw [here_law]
      exact le_trans (by simp [hereAt,state]) (ENNReal.le_tsum (f := fun i =>
        kernel v y i * Home.law V (hereAt 0 i z)) z)
    · simp [hereAt,state,e]
  | succ n ih =>
    rw [here_law V n x y,here_law V (n+1) x z,← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i => by rw [mul_assoc];exact mul_le_mul_right (ih i) _

def arrival (k n : ℕ) : Set Home.Stream :=
  {w | Home.visits n ∅ w = k ∧ state (n+1) ∅ w = ∅}

theorem budget_arrivals (V : Both v) (k : ℕ) :
    ∑' n, Home.law V (arrival k n) ≤ Home.law V (reaches ∅ k) := by
  have h (i j : ℕ) (l : i<j) : Disjoint (arrival k i) (arrival k j) := by
    refine disjoint_left.mpr fun w a b => ?_
    have g := visits_mono ∅ w l
    rw [(last_step i ∅ w).2,a.2,ite_eq_left rfl,a.1,b.1] at g
    omega
  have d : Pairwise (Function.onFun Disjoint (arrival k)) :=
    fun i j t => (lt_or_gt_of_ne t).elim (h i j) (fun a => (h j i a).symm)
  have m (n : ℕ) : MeasurableSet (arrival k n) :=
    (count_meas n ∅ (fun i => i=k)).inter (here_meas (n+1) ∅ ∅)
  rw [← measure_iUnion d m]
  exact measure_mono (iUnion_subset fun n w a => mem_iUnion.mpr ⟨n,le_of_eq a.1.symm⟩)

def spent (V : Both v) (x : Mask) := ∑' n, Home.law V (hereAt n ∅ x)

theorem root_finite (V : Both v) : spent V ∅ ≠ ∞ := by
  rw [spent,tsum_eq_zero_add' ENNReal.summable,ENNReal.add_ne_top]
  refine ⟨measure_ne_top _ _,?_⟩
  have u (n : ℕ) : hereAt (n+1) ∅ ∅ ⊆ ⋃ k, arrival k n :=
    fun w a => mem_iUnion.mpr ⟨_,rfl,a⟩
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum fun n =>
    (measure_mono (μ := Home.law V) (u n)).trans (measure_iUnion_le _))
  rw [ENNReal.tsum_comm]
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum (budget_arrivals V))
  rw [green]
  exact ENNReal.inv_ne_top.mpr (positive_escape V).ne'

theorem inherit_bound (V : Both v) {x y : Mask} (fx : spent V x ≠ ∞)
    (wx : weight v x ≠ 0) (a : kernel v x y ≠ 0) : spent V y ≠ ∞ := by
  have r : kernel v y x ≠ 0 := by
    have b := mul_ne_zero wx a
    rw [balance] at b
    exact right_ne_zero_of_mul b
  have d : spent V y * kernel v y x ≤ spent V x := by
    unfold spent
    rw [← ENNReal.tsum_mul_right]
    refine (ENNReal.tsum_le_tsum fun n => onward V n ∅ y x).trans ?_
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
    exact le_add_self
  intro e
  rw [e,ENNReal.top_mul r] at d
  exact fx (top_unique d)

/-- Every finite list of allowed labelled cells is eventually insufficient. -/
theorem far_locks (V : Both v) :
    ∀ᵐ w ∂Home.law V, ∀ D : Mask, ∀ᶠ n in atTop, ∃ d ∈ atLap w n, d ∉ D := by
  have a : ∀ᵐ w ∂Home.law V, ∀ (n : ℕ) (x y : Mask), w n x = y → kernel v x y ≠ 0 := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
    by_cases p : kernel v x y = 0
    · have e := congrArg (fun μ : Measure Home.Menu => μ (Home.first x y))
        (Measure.infinitePi_map_eval (fun _ : ℕ => Home.menu V) n)
      rw [Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ => Home.Menu) n) (first_meas x y),first_prob,p] at e
      rw [ae_iff]
      simp only [p,ne_eq,not_true_eq_false,imp_false,not_not]
      exact e
    · exact Eventually.of_forall fun _ _ => p
  have b : ∀ᵐ w ∂Home.law V, ∀ x : Mask, spent V x ≠ ∞ →
      ∀ᶠ n in atTop, w ∉ hereAt n ∅ x := by
    refine ae_all_iff.mpr fun x => ?_
    by_cases g : spent V x ≠ ∞
    · filter_upwards [ae_eventually_notMem (μ := Home.law V) (s := fun n => hereAt n ∅ x) g]
        with w h using fun _ => h
    · exact Eventually.of_forall fun _ t => (g t).elim
  filter_upwards [a,b] with w hw u
  have g (n : ℕ) : spent V (atLap w n) ≠ ∞ ∧ weight v (atLap w n) ≠ 0 := by
    induction n with
    | zero => exact ⟨root_finite V,by simp [atLap,weight_free]⟩
    | succ n ih =>
      rw [atLap]
      exact ⟨inherit_bound V ih.1 ih.2 (hw n _ _ rfl),(odd_change ih.2 (hw n _ _ rfl)).1⟩
  intro D
  have h (x : Mask) : ∀ᶠ n in atTop, atLap w n ≠ x := by
    by_cases p : spent V x ≠ ∞
    · filter_upwards [u x p] with n t using fun e => t ((location n w).trans e)
    · exact Eventually.of_forall fun n e => p (e ▸ (g n).1)
  filter_upwards [(eventually_all_finset D.powerset).mpr fun x _ => h x] with n hn
  by_contra! sub
  exact hn _ (Finset.mem_powerset.mpr sub) rfl

end
end TurmiteLean.Redraw.Probability.Escape
