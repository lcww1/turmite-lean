import MirrorProbability.Return
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section

abbrev Tiles := Cell → Rotor
def move (k : ℤ) (c : Cell) : Cell := (c.1 + k, c.2)
def shift (k : ℤ) (x : Tiles) (c : Cell) : Rotor := x (move k c)

instance plane_prob (v : Word) : IsProbabilityMeasure (plane v) := by unfold plane; infer_instance

theorem shift_preserves (v : Word) (k : ℤ) :
    MeasurePreserving (shift k) (plane v) (plane v) := by
  refine ⟨Measurable.of_eval (fun c => measurable_pi_apply _),?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Cell => mass v)
    (f := move k) (by rintro ⟨x,y⟩ ⟨a,b⟩; simp [move])

theorem separated (v : Word) (C : Set Tiles)
    (hc : C ∈ measurableCylinders (fun _ : Cell => Rotor)) :
    ∃ k : ℤ, k % 2 = 1 ∧
      (plane v).real (C ∩ (shift k) ⁻¹' C) = (plane v).real C * (plane v).real C := by
  obtain ⟨s,b,hb,rfl⟩ := (mem_measurableCylinders C).mp hc
  obtain ⟨B,hB⟩ := bounded_list s.toList
  let k : ℤ := 2*B+1
  let t := s.image (move k)
  have dis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro c cs ct
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ct
    have i := (hB a (by simpa using ha)).1
    have j := (hB (move k a) (by simpa using cs)).1
    simp only [move,k] at j
    omega
  let e := fun i : s => (⟨move k i.val,Finset.mem_image_of_mem _ i.property⟩ : t)
  let lift := fun f : t → Rotor => fun i : s => f (e i)
  have ml : Measurable lift := Measurable.of_eval (fun i => measurable_pi_apply (e i))
  let μ := plane v
  have all : iIndepFun (fun i : Cell => fun x : Tiles => x i) μ :=
    iIndepFun_infinitePi (P := fun _ => mass v) (X := fun _ => id) (fun _ => measurable_id)
  have ind := all.indepFun_finset s t dis fun i => measurable_pi_apply i
  have w := indepFun_iff_measure_inter_preimage_eq_mul.mp ind b (lift ⁻¹' b) hb (ml hb)
  let A : Set Tiles := cylinder s b
  have ma : MeasurableSet A := (Finset.measurable_restrict s) hb
  change μ (A ∩ shift k ⁻¹' A) = μ A * μ (shift k ⁻¹' A) at w
  have pr : μ (shift k ⁻¹' A) = μ A := (shift_preserves v k).measure_preimage ma.nullMeasurableSet
  rw [pr] at w
  refine ⟨k,by unfold k;omega,?_⟩
  exact (congrArg ENNReal.toReal w).trans ENNReal.toReal_mul

/-- No measurable binary statistic of independent tiles can flip under
all odd horizontal translations, even up to a null set. -/
theorem no_stripes (v : Word) (A : Set Tiles) (ma : MeasurableSet A)
    (flip : ∀ k : ℤ, k%2 = 1 → shift k ⁻¹' A =ᵐ[plane v] Aᶜ) : False := by
  let μ := plane v
  let R := measurableCylinders (fun _ : Cell => Rotor)
  have cov : ∃ D : Set (Set Tiles), D.Countable ∧ D ⊆ R ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{univ},countable_singleton _,singleton_subset_iff.mpr (univ_mem_measurableCylinders _),by simp⟩
  obtain ⟨C,c,err⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders cov generateFrom_measurableCylinders.symm ma
    (show (0 : ℝ≥0∞) < ENNReal.ofReal (1/16) by norm_num)
  have mc : MeasurableSet C := by
    obtain ⟨s,b,hb,rfl⟩ := (mem_measurableCylinders C).mp c
    exact (Finset.measurable_restrict s) hb
  let D := C ∆ A
  have md : MeasurableSet D := mc.symmDiff ma
  have small : μ.real D < 1/16 := by
    have z := (ENNReal.toReal_lt_toReal (measure_ne_top μ D)
      (ENNReal.ofReal_ne_top (r := 1/16))).mpr err
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/16)] at z
    exact z
  obtain ⟨k,odd,ind⟩ := separated v C c
  let T := shift k
  have pr (U : Set Tiles) (h : MeasurableSet U) : μ.real (T ⁻¹' U) = μ.real U :=
    congrArg ENNReal.toReal ((shift_preserves v k).measure_preimage h.nullMeasurableSet)
  have half : μ.real A = 1/2 := by
    have z : μ.real (T ⁻¹' A) = μ.real Aᶜ := measureReal_congr (flip k odd)
    have all : μ.real univ = 1 := by simp [measureReal_def, μ]
    rw [pr A ma,measureReal_compl ma,all] at z
    linarith
  have lt : μ.real A ≤ μ.real C + μ.real D :=
    (measureReal_mono (show A ⊆ C ∪ D by
      intro x h; by_cases e : x ∈ C
      · exact .inl e
      · exact .inr (.inr ⟨h,e⟩))).trans (measureReal_union_le _ _)
  have almost : C ∩ T ⁻¹' C ≤ᵐ[μ] D ∪ T ⁻¹' D := by
    filter_upwards [flip k odd] with x hx
    intro h
    change (x ∈ C ∧ T x ∈ C) at h
    change (T x ∈ A) = (x ∈ Aᶜ) at hx
    by_cases e : x ∈ A
    · exact .inr (.inl ⟨h.2,fun w => (hx.mp w) e⟩)
    · exact .inl (.inl ⟨h.1,e⟩)
  have hi : μ.real (C ∩ T ⁻¹' C) ≤ μ.real D + μ.real (T ⁻¹' D) :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae almost)).trans
      (measureReal_union_le _ _)
  change μ.real (C ∩ T ⁻¹' C) = μ.real C * μ.real C at ind
  rw [pr D md,ind] at hi
  nlinarith [sq_nonneg (μ.real C - 7/16)]

end
end TurmiteLean.Redraw.Probability
