import Locks.Pair
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open scoped Topology
variable {v : Word}

theorem identify {x y : Mask} {f : Tiles} (a : f ∈ event x y) :
    short x y = 1 ↔ ∃ z, f (0,0) = z ∧ f (neighborX z,0) = z := by
  unfold short
  rw [ite_eq_left_iff]
  constructor
  · intro h
    have t : ∃ z, y = dest x z := by by_contra e;exact zero_ne_one (h e)
    obtain ⟨z,rfl⟩ := t
    have w := a.2
    rw [dest,change] at w
    exact ⟨z,w.agree ((0,0),z) (by simp [pairMask]),
      w.agree ((neighborX z,0),z) (by simp [pairMask])⟩
  · rintro ⟨z,h,j⟩ e
    have m : f ∈ fits (pairMask z) := by
      intro d hd
      simp [pairMask] at hd
      rcases hd with rfl|rfl
      · exact h
      · exact j
    exact (e ⟨z,by rw [dest,← a.2.unique (single_arc m),change]⟩).elim

theorem backwards (V : Both v) (n : ℕ) (x y : Mask) :
    Home.law V (hereAt (n+1) x y) =
      ∑' z, Home.law V (hereAt n x z) * kernel v z y := by
  induction n generalizing x with
  | zero =>
    rw [here_law,tsum_eq_single y,tsum_eq_single x]
    · simp [hereAt,Escape.state]
    · intro i h; simp [hereAt,Escape.state,Ne.symm h]
    · intro i h; simp [hereAt,Escape.state,h]
  | succ n ih =>
    rw [here_law]
    simp_rw [ih, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun i => by rw [here_law,← ENNReal.tsum_mul_right];simp_rw [mul_assoc]

theorem backwards_balance (V : Both v) (n : ℕ) (x y : Mask) :
    weight v x * Home.law V (hereAt n x y) =
    weight v y * Home.law V (hereAt n y x) := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x=y
    · rw [h]
    · simp [hereAt,Escape.state,h,Ne.symm h]
  | succ n ih =>
    rw [here_law,backwards V n y x,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => by
      rw [← mul_assoc,balance,← mul_assoc (weight v y),ih]
      ac_rfl

theorem rootBudget (V : Both v) : spent V ∅ ≤ (Home.law V never)⁻¹ := by
  have h (k : ℕ) : ∑' n, Home.law V (arrival k n) ≤ Home.law V (reaches ∅ (k+1)) := by
    have d : Pairwise (Function.onFun Disjoint (arrival k)) := by
      have t (i j : ℕ) (l : i<j) : Disjoint (arrival k i) (arrival k j) := by
        refine disjoint_left.mpr fun w a b => ?_
        have g := visits_mono ∅ w l
        rw [(last_step i ∅ w).2,a.2,ite_eq_left rfl,a.1,b.1] at g
        omega
      exact fun i j ne => (lt_or_gt_of_ne ne).elim (t i j) (fun l => (t j i l).symm)
    have m (n : ℕ) : MeasurableSet (arrival k n) :=
      (count_meas n ∅ (fun i => i=k)).inter (here_meas (n+1) ∅ ∅)
    rw [← measure_iUnion d m]
    refine measure_mono (iUnion_subset fun n w a => mem_iUnion.mpr ⟨n+1,?_⟩)
    change k+1 ≤ Home.visits (n+1) ∅ w
    rw [(last_step n ∅ w).2,a.1,a.2,ite_eq_left rfl]
  rw [← green V,spent,tsum_eq_zero_add' ENNReal.summable]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  apply add_le_add
  · exact measure_mono fun w _ => mem_iUnion.mpr ⟨0,Nat.zero_le _⟩
  have u (n : ℕ) : hereAt (n+1) ∅ ∅ ⊆ ⋃ k, arrival k n :=
    fun w a => mem_iUnion.mpr ⟨_,rfl,a⟩
  refine (ENNReal.tsum_le_tsum fun n =>
    (measure_mono (μ := Home.law V) (u n)).trans (measure_iUnion_le _)).trans ?_
  rw [ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum h

theorem budget (V : Both v) (y : Mask) :
    spent V y ≤ weight v y * (Home.law V never)⁻¹ := by
  have u (n : ℕ) (x : Mask) :
      ∑ i ∈ Finset.range n, Home.law V (hereAt i x ∅) ≤ spent V ∅ := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      by_cases e : x = ∅
      · subst x;exact ENNReal.sum_le_tsum _
      rw [Finset.sum_range_succ',show Home.law V (hereAt 0 x ∅) = 0 by simp [hereAt,Escape.state,e],add_zero]
      simp_rw [here_law]
      rw [finite_swap]
      refine le_trans (b := ∑' z, kernel v x z * spent V ∅) ?_ ?_
      · exact ENNReal.tsum_le_tsum fun i => by rw [← Finset.mul_sum];exact mul_le_mul_right (ih _) _
      · rw [ENNReal.tsum_mul_right,rows V,one_mul]
  have e (n : ℕ) : Home.law V (hereAt n ∅ y) = weight v y * Home.law V (hereAt n y ∅) := by
    simpa [weight_free] using backwards_balance V n ∅ y
  unfold spent
  simp_rw [e]
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right (le_trans ?_ (rootBudget V)) _
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => u n y

theorem weightBudget (v : Word) (D : Finset Cell) (s : Finset Mask)
    (h : ∀ x ∈ s, x.image Prod.fst ⊆ D) :
    ∑ x ∈ s, weight v x ≤ 2^D.card := by
  let f := fun x => (fits x).indicator (fun _ => (1 : ℝ≥0∞))
  have e (x : Mask) : weight v x = ∫⁻ r, f x r ∂plane v := by simp [weight,f,lintegral_indicator (mfit x)]
  simp_rw [e]
  rw [← lintegral_finsetSum _ (fun x _ => measurable_const.indicator (mfit x))]
  refine le_trans (lintegral_mono (g := fun _ => (2:ℝ≥0∞)^D.card) ?_) (by simp)
  intro r
  have sub : s.filter (fun x => r ∈ fits x) ⊆ (pins r D).powerset := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_powerset.mpr
    intro i hi
    exact Finset.mem_image.mpr ⟨i.1,h _ a (Finset.mem_image_of_mem _ hi),Prod.ext rfl (b _ hi)⟩
  have l := Finset.card_le_card sub
  rw [Finset.card_powerset,show (pins r D).card = D.card from Finset.card_image_of_injective _
    (fun _ _ m => congrArg Prod.fst m)] at l
  simp only [Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast l

theorem region (V : Both v) (D : Finset Cell) (s : Finset Mask)
    (h : ∀ x ∈ s, x.image Prod.fst ⊆ D) :
    ∑ x ∈ s, spent V x ≤ 2^D.card * (Home.law V never)⁻¹ := by
  refine (Finset.sum_le_sum (fun i _ => budget V i)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (weightBudget v D s h) _

end
end TurmiteLean.Redraw.Probability.Locks
