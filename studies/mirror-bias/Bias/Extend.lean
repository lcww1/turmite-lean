import Bias.Unseen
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


theorem gainInt {Y : Rotor → ℝ} {B : ℝ} (b : 1 ≤ B) (bd : ∀ z, Y z ∈ Icc (0:ℝ) B)
    (x : Mask) (S T : Finset Cell) : Integrable (gain Y x S T) (plane v) :=
  real_int (gainM Y x S T) fun f =>
    (abs_of_nonneg (gainB b bd x S T f).1).trans_le (gainB b bd x S T f).2

theorem average (v : Word) (c : Cell) (F : Tiles → ℝ)
    (m : Measurable F) (i : Integrable F (plane v)) :
    (∫ f, F f ∂plane v) = ∫ f, ∫ g, F (weave {c} (f,g)) ∂plane v ∂plane v := by
  have p := weave_mp v {c}
  have t : Integrable (fun z => F (weave {c} z)) ((plane v).prod (plane v)) :=
    p.integrable_comp_of_integrable i
  have e := integral_map p.measurable.aemeasurable
    (m.aestronglyMeasurable (μ := ((plane v).prod (plane v)).map (weave {c})))
  rw [p.map_eq] at e
  rw [e,integral_prod _ t]

theorem extendGain {Y : Rotor → ℝ} {B : ℝ} (b : 1 ≤ B) (bd : ∀ z, Y z ∈ Icc (0:ℝ) B)
    (fair : ∀ c, (∫ g : Tiles, Y (g c) ∂plane v) = 1)
    (x : Mask) (S T : Finset Cell) (c : Cell) :
    (∫ g, gain Y x S (insert c T) g ∂plane v) = ∫ g, gain Y x S T g ∂plane v := by
  rw [average v c _ (gainM _ _ _ _) (gainInt b bd _ _ _),
      average v c (gain Y x S T) (gainM _ _ _ _) (gainInt b bd _ _ _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun f => ?_
  let F := fun g => weave {c} (f,g)
  have same (g : Tiles) (d) (ne : d ≠ c) : F g d = f d := by simp [F,weave,ne]
  have easy (g : Tiles) (a : c ∉ S ∨ c ∈ T ∨ freshHit x c (F g)) :
      gain Y x S (insert c T) (F g) = gain Y x S T (F g) := by
    refine Finset.prod_congr rfl fun d hd => ?_
    by_cases e : d = c
    · subst d
      have u := a.resolve_left (not_not.mpr hd)
      simp [multiplier,u]
    simp [multiplier,e]
  by_cases k : c ∉ S ∨ c ∈ T ∨ freshHit x c f
  · apply integral_congr_ae
    refine Eventually.of_forall fun g => easy g (k.imp_right (Or.imp_right ?_))
    intro h
    by_contra z
    exact z ((unexposed (fun i hi => (same g i hi).symm) z c).mp h)
  push Not at k
  obtain ⟨hc,nt,nf⟩ := k
  have eq (g : Tiles) (d) : freshHit x d (F g) ↔ freshHit x d f :=
    unexposed (same g) nf d
  let L := gain Y x (S.erase c) T f
  have other (g : Tiles) (U : Finset Cell) (h : U = T ∨ U = insert c T) :
      gain Y x (S.erase c) U (F g) = L := by
    refine Finset.prod_congr rfl fun d hd => ?_
    have ne := (Finset.mem_erase.mp hd).1
    rcases h with rfl|rfl <;> simp [multiplier,ne,same g d ne,eq]
  have expand (g : Tiles) (U : Finset Cell) :
      gain Y x S U (F g) = gain Y x (S.erase c) U (F g) * multiplier Y x U c (F g) :=
    (Finset.prod_erase_mul _ _ hc).symm
  have a (g) : gain Y x S (insert c T) (weave {c} (f,g)) = L * Y (g c) := by
    rw [expand,other _ _ (.inr rfl)]
    simp [multiplier,F,weave]
  have t (g) : gain Y x S T (weave {c} (f,g)) = L := by
    rw [expand,other _ _ (.inl rfl)]
    simp [multiplier,nt,eq,nf]
  simp_rw [a,t]
  rw [integral_const_mul,fair];simp

theorem fullGain {Y : Rotor → ℝ} {B : ℝ} (b : 1 ≤ B) (bd : ∀ z, Y z ∈ Icc (0:ℝ) B)
    (fair : ∀ c, (∫ g : Tiles, Y (g c) ∂plane v) = 1)
    (x : Mask) (S : Finset Cell) : (∫ g, gain Y x S ∅ g ∂plane v) = 1 := by
  have fillAll (y : Mask) (T : Finset Cell) :
      (∫ g, gain Y y S T g ∂plane v) = ∫ g, gain Y y S ∅ g ∂plane v := by
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert c T _ ih => rw [extendGain b bd fair,ih]
  let y := S.image fun c => (c,Rotor.right)
  have e : gain Y x S S = gain Y y S S := by
    funext g
    exact Finset.prod_congr rfl fun c hc => by simp [multiplier,hc]
  have zero (g : Tiles) : gain Y y S ∅ g = 1 := by
    refine Finset.prod_eq_one fun c hc => ?_
    have p : pinned c y := Finset.mem_image.mpr ⟨(c,.right),Finset.mem_image_of_mem _ hc,rfl⟩
    simp [multiplier,freshHit,p]
  rw [← fillAll x S,e,fillAll y S]
  simp [zero]

end
end TurmiteLean.Redraw.Probability.Bias
