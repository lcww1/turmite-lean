import Bias.Contract
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {p q : ℝ} {E T A B S U : Patch} {s : Rotor} {x y z u w c e : Cell}

def selected (s : Rotor) (E : Patch) (f : Tiles) := E.filter fun c => f c = s

def bondSet (s : Rotor) (A : Patch) (c : Cell) : Set Rotor :=
  if c ∈ A then {s} else {s}ᶜ

theorem selectedEq (h : A ⊆ E) (s : Rotor) :
    {f | selected s E f = A} = (↑E : Set Cell).pi (bondSet s A) := by
  ext f
  change selected s E f = A ↔ ∀ c ∈ E, f c ∈ bondSet s A c
  constructor
  · intro j c m
    have r := Finset.ext_iff.mp j c
    simp only [selected,Finset.mem_filter,m,true_and] at r
    by_cases a : c ∈ A <;> simp [bondSet,a,r]
  · intro j
    ext c
    by_cases a : c ∈ A
    · have r := j c (h a)
      simp [bondSet,a] at r
      simp [selected,a,r,h a]
    · simp [selected,a]
      intro m
      simpa [bondSet,a] using j c m

def bondLaw (μ : Measure Rotor) [IsProbabilityMeasure μ] :=
  Measure.infinitePi (fun _ : Cell => μ)

instance iidProb (μ : Measure Rotor) [IsProbabilityMeasure μ] : IsProbabilityMeasure (bondLaw μ) := by
  unfold bondLaw;infer_instance

theorem cylinderAv (μ : Measure Rotor) [IsProbabilityMeasure μ] (s : Rotor) (h : A ⊆ E) :
    (bondLaw μ).real {f | selected s E f = A} = atomWt (μ.real {s}) E A := by
  rw [selectedEq h,measureReal_def,bondLaw,Measure.infinitePi_pi (fun _ : Cell => μ)
    (fun _ _ => by unfold bondSet;split;exact measurableSet_singleton _;exact (measurableSet_singleton _).compl),ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases a : c ∈ A
  · simp [bondSet,a,measureReal_def]
  · change (μ).real (bondSet s A c) = _
    simp only [bondSet,ite_eq_right a,measureReal_compl (measurableSet_singleton s),probReal_univ]

theorem finiteConnect (μ : Measure Rotor) [IsProbabilityMeasure μ] (s : Rotor) (E : Patch) (x y : Cell) :
    (bondLaw μ).real {f | Net s (selected s E f) x y} ≤
    av (μ.real {s}) E (connect s x y) := by
  let H := fun A : Patch => {f | selected s E f = A}
  let B := E.powerset.filter fun A => Net s A x y
  have u : {f | Net s (selected s E f) x y} ⊆ ⋃ A ∈ B, H A :=
    fun f m => mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),m⟩,rfl⟩⟩
  refine (measureReal_mono (μ:=bondLaw μ) u (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have z : (∑ A ∈ B, (bondLaw μ).real (H A)) =
      ∑ A ∈ B, atomWt (μ.real {s}) E A :=
    Finset.sum_congr rfl fun A a => cylinderAv μ s
      (Finset.mem_powerset.mp (Finset.mem_filter.mp a).1)
  rw [z]
  simp [B,Finset.sum_filter,av,connect,bit,mul_ite]

theorem joinFinite (t : Joined s f x y) : ∃ E, Net s (selected s E f) x y := by
  induction t with
  | here => exact ⟨∅,.self⟩
  | @step _ _ c _ o l ih =>
    obtain ⟨E,j⟩ := ih
    refine ⟨insert c E,.step (liftNet ?_ j)
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,o⟩) l⟩
    exact Finset.filter_subset_filter _ (Finset.subset_insert _ _)

theorem liftBound {μ : Measure Rotor} [IsProbabilityMeasure μ] {b : ℝ} (n : 0 ≤ b)
    (h : ∀ E, av (μ.real {s}) E (connect s x y) ≤ b) :
    (bondLaw μ).real {g | Joined s g x y} ≤ b := by
  let H := fun E : Patch => {g | Net s (selected s E g) x y}
  have m : Monotone H := fun _ _ a _ j => liftNet (Finset.filter_subset_filter _ a) j
  refine ENNReal.toReal_le_of_le_ofReal n ((measure_mono
    (show {g | Joined s g x y} ⊆ ⋃ E, H E from fun _ a => mem_iUnion.mpr (joinFinite a))).trans ?_)
  rw [m.measure_iUnion]
  exact iSup_le fun E => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) n).mpr
    ((finiteConnect μ s E x y).trans (h E))

end
end TurmiteLean.Redraw.Probability.Bias
