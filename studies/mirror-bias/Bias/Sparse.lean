import Locks
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}

def bin (m h : ℕ) := ∑ i ∈ Finset.range (h+1), m.choose i

theorem sparseWeight (v : Word) (h : ℕ) (D : Finset Cell) (s : Finset Mask)
    (hs : ∀ x ∈ s, x.image Prod.fst ⊆ D ∧ x.card ≤ h) :
    ∑ x ∈ s, weight v x ≤ (bin D.card h : ℝ≥0∞) := by
  let f := fun x => (fits x).indicator (fun _ => (1 : ℝ≥0∞))
  have e (x : Mask) : weight v x = ∫⁻ r, f x r ∂plane v := by simp [weight,f,lintegral_indicator (mfit x)]
  simp_rw [e]
  rw [← lintegral_finsetSum _ (fun x _ => measurable_const.indicator (mfit x))]
  refine le_trans (lintegral_mono (g := fun _ => (bin D.card h : ℝ≥0∞)) ?_) (by simp)
  intro r
  have sub : s.filter (fun x => r ∈ fits x) ⊆ (Finset.range (h+1)).biUnion (fun k => (pins r D).powersetCard k) := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_biUnion.mpr ⟨x.card,Finset.mem_range.mpr (Nat.lt_succ_of_le (hs _ a).2), Finset.mem_powersetCard.mpr ⟨?_,rfl⟩⟩
    intro i hi
    exact Finset.mem_image.mpr ⟨i.1,(hs _ a).1 (Finset.mem_image_of_mem _ hi),Prod.ext rfl (b _ hi)⟩
  have l := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  simp only [Finset.card_powersetCard,show (pins r D).card = D.card from Finset.card_image_of_injective _
    (fun _ _ m => congrArg Prod.fst m)] at l
  simp only [Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold bin
  exact_mod_cast l

theorem sparseVisits (V : Both v) (h : ℕ) (D : Finset Cell) (s : Finset Mask)
    (hs : ∀ x ∈ s, x.image Prod.fst ⊆ D ∧ x.card ≤ h) :
    ∑ x ∈ s, spent V x ≤ (bin D.card h : ℝ≥0∞) * (Home.law V never)⁻¹ := by
  refine (Finset.sum_le_sum (fun i _ => budget V i)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (sparseWeight v h D s hs) _

theorem smallCount (V : Both v) (D : Finset Cell) (h K : ℕ) (bad : Set Home.Stream)
    (box : ∀ w ∉ bad, ∀ i < K, (Escape.state i ∅ w).image Prod.fst ⊆ D) :
    ∑ i ∈ Finset.range K, Home.law V {w | (Escape.state i ∅ w).card ≤ h} ≤
      K * Home.law V bad + bin D.card h * (Home.law V never)⁻¹ := by
  let s : Finset Mask := (D ×ˢ ({.left,.right} : Finset Rotor)).powerset.filter (fun x => x.card ≤ h)
  have hs : ∀ x ∈ s, x.image Prod.fst ⊆ D ∧ x.card ≤ h := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    refine ⟨?_,b⟩
    intro i hi
    obtain ⟨y,u,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_product.mp (Finset.mem_powerset.mp a u)).1
  have one (i : ℕ) (hi : i ∈ Finset.range K) :
      Home.law V {w | (Escape.state i ∅ w).card ≤ h} ≤
      Home.law V bad + ∑ x ∈ s, Home.law V (hereAt i ∅ x) := by
    refine le_trans (measure_mono ?_) ((measure_union_le bad _).trans
      (add_le_add le_rfl (measure_biUnion_finset_le s (fun x => hereAt i ∅ x))))
    intro w hw
    by_cases b : w ∈ bad
    · exact .inl b
    refine .inr (mem_iUnion₂.mpr ⟨Escape.state i ∅ w,Finset.mem_filter.mpr ⟨?_,hw⟩,rfl⟩)
    exact Finset.mem_powerset.mpr fun y hy => Finset.mem_product.mpr
      ⟨box w b i (Finset.mem_range.mp hi) (Finset.mem_image_of_mem _ hy),by cases y.2 <;> simp⟩
  refine (Finset.sum_le_sum one).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_comm]
  exact add_le_add le_rfl ((Finset.sum_le_sum fun _ _ => ENNReal.sum_le_tsum _).trans
    (sparseVisits V h D s hs))

end
end TurmiteLean.Redraw.Probability.Bias
