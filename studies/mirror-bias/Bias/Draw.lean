import Bias.Price
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}
open Paired
open scoped symmDiff

def invert (c : Cell) (g : Tiles) : Tiles := fun i => if i = c then other (g i) else g i

theorem invertMP (B : Balanced v) (c : Cell) : MeasurePreserving (invert c) (plane v) (plane v) := by
  let f (i : Cell) (z : Rotor) := if i=c then other z else z
  have m (i) : Measurable (f i) := Measurable.of_discrete
  have e (i) : (mass v).map (f i) = mass v := by
    by_cases h : i = c
    · rw [show f i = other by funext y;simp [f,h],fair_flip B]
    rw [show f i = id by funext y;simp [f,h],Measure.map_id]
  refine ⟨Measurable.of_eval fun i => (m i).comp (measurable_pi_apply i),?_⟩
  have p := Measure.infinitePi_map_pi (fun _ : Cell => mass v) m
  simp only [e] at p
  exact p

def outcome (x : Mask) (r : Tiles) : Mask :=
  if h : ∃ y, r ∈ event x y then h.choose else x

theorem actual {x : Mask} {r} {y} (h : r ∈ event x y) : outcome x r = y := by
  have a : ∃ z, r ∈ event x z := ⟨y,h⟩
  rw [outcome,dite_eq_left a]
  by_contra b
  exact disjoint_left.mp (disjoint_events x b) a.choose_spec h

theorem outcomeMeas (x : Mask) : Measurable (outcome x) := by
  have m (i) : MeasurableSet (event x i) := (mfit x).inter (mWalk _)
  apply measurable_to_countable'
  intro i
  have eq : outcome x ⁻¹' {i} = event x i ∪ if i=x then (⋃ j, event x j)ᶜ else ∅ := by
    ext r
    by_cases a : ∃ z, r ∈ event x z
    · have t : r ∈ ⋃ j, event x j := mem_iUnion.mpr a
      have iff : r ∈ event x i ↔ outcome x r = i :=
        ⟨actual,fun e => by rw [← e,actual a.choose_spec];exact a.choose_spec⟩
      simp only [mem_preimage,mem_singleton_iff,mem_union,iff];split <;>simp only [mem_compl_iff,t,not_true_eq_false,mem_empty_iff_false,or_false]
    · have g : r ∉ event x i := fun b => a ⟨_,b⟩
      have j : r ∉ ⋃ j, event x j := fun b => a (mem_iUnion.mp b)
      simp only [mem_preimage,mem_singleton_iff,outcome,dite_eq_right a,mem_union,g,false_or]
      split <;>simp only [mem_compl_iff,j,mem_empty_iff_false] <;> tauto
  rw [eq]
  apply (m i).union
  split
  · exact (MeasurableSet.iUnion m).compl
  · exact MeasurableSet.empty

def draw (x : Mask) (f g : Tiles) := outcome x (force x f g)
theorem drawMP (V : Both v) {x} {f} (a : f ∈ fits x) :
    MeasurePreserving (draw x f) (plane v) (trans V x) ∧
    ∀ᵐ g ∂plane v, force x f g ∈ event x (draw x f g) := by
  let U (y : Mask) := {g | Walk (force x f g) home (x ∆ y)}
  have mf := (weave_mp v (x.image Prod.fst)).measurable.comp
    (measurable_id.prodMk (measurable_const (a := f)))
  have md : Measurable (draw x f) := (outcomeMeas x).comp mf
  have dj : Pairwise (Function.onFun Disjoint U) := by
    intro i j ne
    exact disjoint_left.mpr fun g l r => disjoint_left.mp (disjoint_events x ne)
      (show force x f g ∈ event x i from ⟨forced a g,l⟩) ⟨forced a g,r⟩
  have full : ∀ᵐ g ∂plane v, force x f g ∈ event x (draw x f g) := by
    have h : plane v (⋃ i, U i) = 1 := by
      rw [measure_iUnion dj (fun i => mf (mWalk _))]
      exact (tsum_congr fun i => fresh_draw V a i).trans (rows V x)
    have j : ∀ᵐ g ∂plane v, g ∈ ⋃ i, U i := by
      rw [ae_iff];change plane v (⋃ i, U i)ᶜ = 0
      have me : MeasurableSet (⋃ i, U i) := MeasurableSet.iUnion fun i => mf (mWalk _)
      rw [measure_compl me (measure_ne_top _ _),measure_univ,h,tsub_self]
    filter_upwards [j] with g hg
    obtain ⟨i,b⟩ := mem_iUnion.mp hg
    have k : force x f g ∈ event x i := ⟨forced a g,b⟩
    rw [draw,actual k];exact k
  refine ⟨⟨md,Measure.ext_of_singleton fun y => ?_⟩,full⟩
  rw [Measure.map_apply md (measurableSet_singleton _),atom,← fresh_draw V a]
  apply measure_congr
  filter_upwards [full] with g b
  apply propext
  change draw x f g = y ↔ Walk (force x f g) home (x ∆ y)
  exact ⟨fun e => e ▸ b.2,fun e => actual (show force x f g ∈ event x y from ⟨forced a g,e⟩)⟩

end
end TurmiteLean.Redraw.Probability.Bias
