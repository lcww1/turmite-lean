import Phase.Volume
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


theorem cylinderM (s : Rotor) (E A : Patch) :
    MeasurableSet {f | selected s E f = A} := by
  by_cases a : A ⊆ E
  · rw [selectedEq a]
    apply MeasurableSet.pi E.countable_toSet
    intro c _
    unfold bondSet
    split
    · exact measurableSet_singleton _
    · exact (measurableSet_singleton _).compl
  · have g : {f | selected s E f = A} = ∅ :=
      Set.eq_empty_of_forall_notMem fun f e => a ((show selected s E f = A from e) ▸
        (show selected s E f ⊆ E from Finset.filter_subset _ _))
    rw [g];exact MeasurableSet.empty

theorem finiteMean (μ : Measure Rotor) [IsProbabilityMeasure μ] (s : Rotor) (E : Patch)
    (F : Patch → ℝ) (h : ∀ A, 0 ≤ F A) :
    (∫⁻ f, ENNReal.ofReal (F (selected s E f)) ∂bondLaw μ) =
      ENNReal.ofReal (av (μ.real {s}) E F) := by
  let X := fun A => {f | selected s E f = A}
  let G := fun A => (X A).indicator (fun _ => ENNReal.ofReal (F A))
  have eq (f : Tiles) : ENNReal.ofReal (F (selected s E f)) = ∑ A ∈ E.powerset, G A f := by
    have m : selected s E f ⊆ E := Finset.filter_subset _ _
    rw [Finset.sum_eq_single_of_mem (selected s E f) (Finset.mem_powerset.mpr m)]
    · simp [G,X]
    · intro b _ n; simp [G,X,n.symm]
  simp_rw [eq]
  rw [lintegral_finsetSum _ (fun A _ => measurable_const.indicator (cylinderM s E A)),av,
    ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro A a
    rw [← cylinderAv μ s (Finset.mem_powerset.mp a),ENNReal.ofReal_mul measureReal_nonneg,
      lintegral_indicator_const (cylinderM s E A),ofReal_measureReal, mul_comm]
  · intro A a
    rw [← cylinderAv μ s (Finset.mem_powerset.mp a)]
    exact mul_nonneg measureReal_nonneg (h _)

def observe (s : Rotor) (Q : Patch) (t : ℝ) (E : Patch) (f : Tiles) :=
  ENNReal.ofReal (moment t s E Q (selected s E f))

theorem obsMono (s : Rotor) (Q : Patch) (l : 1 < t) : Monotone (observe s Q t) := by
  intro E U h f
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_right₀ l.le
  apply Finset.card_le_card
  intro y hy
  obtain ⟨c,x,b,d⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨h c,x,b,liftNet (Finset.filter_subset_filter _ h) d⟩

theorem obsM (s : Rotor) (Q : Patch) (t : ℝ) (E : Patch) : Measurable (observe s Q t E) :=
  (measurable_of_countable fun A => ENNReal.ofReal (moment t s E Q A)).comp
    (measurable_to_countable' fun A => cylinderM s E A)

def sizeBound (s : Rotor) (Q : Patch) (t : ℝ) (f : Tiles) := ⨆ E, observe s Q t E f

theorem volume (μ : Measure Rotor) [IsProbabilityMeasure μ] (s : Rotor)
    (h : μ.real {s} < 1/2) :
    ∃ r t : ℝ, 1 < r ∧ 1 < t ∧ ∀ Q,
      (∫⁻ f, sizeBound s Q t f ∂bondLaw μ) ≤ ENNReal.ofReal (r^Q.card) := by
  obtain ⟨r,t,l,j,u⟩ := finiteVolume measureReal_nonneg h
  refine ⟨r,t,l,j,fun Q => ?_⟩
  unfold sizeBound
  rw [lintegral_iSup_directed_of_measurable (obsM s Q t) (obsMono s Q j).directed_le]
  refine iSup_le fun E => ?_
  unfold observe
  rw [finiteMean μ s E (moment t s E Q) (fun A => pow_nonneg (by linarith : 0 ≤ t) _)]
  exact ENNReal.ofReal_le_ofReal (u s E Q E)

theorem covered (l : 1 < t) (h : ∀ b ∈ B, ∃ a ∈ Q, Joined s f a b) :
    ENNReal.ofReal (t^B.card) ≤ sizeBound s Q t f := by
  have g (b) (i : b ∈ B) : ∃ E, ∃ a ∈ Q, Net s (selected s E f) a b := by
    obtain ⟨a,j,d⟩ := h b i
    obtain ⟨E,e⟩ := joinFinite d
    exact ⟨E,a,j,e⟩
  choose! W w using g
  let E := B ∪ B.biUnion W
  refine le_iSup_of_le E (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ l.le (Finset.card_le_card ?_)))
  intro b i
  obtain ⟨a,j,d⟩ := w b i
  have m : W b ⊆ E := fun _ p => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,i,p⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ i,a,j,liftNet (Finset.filter_subset_filter _ m) d⟩

end
end TurmiteLean.Redraw.Probability.Phase
