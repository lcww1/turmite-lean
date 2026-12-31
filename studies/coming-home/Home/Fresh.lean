import Home.Kernel

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

/- A finite-set version of the one-tile graft in MirrorProbability.Layers. -/
def weave (s : Finset Cell) (z : Tiles × Tiles) : Tiles :=
  fun a => if a ∈ s then z.2 a else z.1 a

theorem weave_mp (v : Word) (s : Finset Cell) :
    MeasurePreserving (weave s) ((plane v).prod (plane v)) (plane v) := by
  let pair := fun x : Bool → Tiles => (x false,x true)
  have mp : Measurable pair := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  have mg : Measurable (weave s) := by
    apply Measurable.of_eval
    intro a
    by_cases h : a ∈ s
    · simpa [weave,h,Function.comp_def] using (measurable_pi_apply (X := fun _ : Cell => Rotor) a).comp
        (measurable_snd (α := Tiles) (β := Tiles))
    · simpa [weave,h,Function.comp_def] using (measurable_pi_apply (X := fun _ : Cell => Rotor) a).comp
        (measurable_fst (α := Tiles) (β := Tiles))
  let Q := MeasurableEquiv.curry Bool Cell Rotor
  let addr := fun a : Cell => (decide (a ∈ s),a)
  let R := fun x : Bool × Cell → Rotor => fun a => x (addr a)
  have eq : (weave s ∘ pair) ∘ Q = R := by
    funext x a
    by_cases t : a ∈ s
    · simp [R,addr,t];simp [weave,pair,t,Q]
    · simp [R,addr,t];simp [weave,pair,t,Q]
  have cp : (Measure.infinitePi (fun _ : Bool × Cell => mass v)).map Q =
      Measure.infinitePi (fun _ : Bool => plane v) :=
    Measure.infinitePi_map_curry (fun _ : Bool => fun _ : Cell => mass v)
  have pp : (Measure.infinitePi (fun _ : Bool => plane v)).map pair =
      (plane v).prod (plane v) :=
    Measure.infinitePi_map_eval_prod (P := fun _ : Bool => plane v)
      (show false ≠ true by decide)
  refine ⟨mg,?_⟩
  rw [← pp, Measure.map_map mg mp,← cp,Measure.map_map (mg.comp mp) Q.measurable,eq]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Bool × Cell => mass v)
    (f := addr) (by intro a b h;exact congrArg Prod.snd h)



def force (x : Mask) (f g : Tiles) : Tiles :=
  weave (x.image Prod.fst) (g,f)

/-- The kernel is exactly obtained by keeping the locked turns and
drawing all other turns afresh. Values of f off the locks are immaterial. -/
theorem fresh_draw {v : Word} (V : Both v) {x : Mask} {f : Tiles} (a : f ∈ fits x)
    (y : Mask) :
    plane v {g | Walk (force x f g) home (x ∆ y)} = kernel v x y := by
  let S := x.image Prod.fst
  let B := {g | Walk (force x f g) home (x ∆ y)}
  have mb : MeasurableSet B :=
    ((weave_mp v S).measurable.comp (measurable_id.prodMk (measurable_const (a := f)))) (mWalk _)
  have eq : weave S ⁻¹' event x y = B ×ˢ fits x := by
    ext ⟨g,h⟩
    have e : weave S (g,h) ∈ fits x ↔ h ∈ fits x := by
      rw [fixed x a]
      simp only [Set.mem_pi, Finset.mem_coe,Set.mem_singleton_iff]
      exact forall_congr' fun c => forall_congr' fun hc => by simp [weave,S,hc]
    have same (ok : h ∈ fits x) : weave S (g,h) = force x f g := by
      rw [fixed x a] at ok
      funext c
      by_cases hc : c ∈ S
      · have t : h c = f c := ok c hc
        simp [force,weave,S] at hc ⊢
        simp [hc,t]
      · simp [force,weave,← show S = x.image Prod.fst from rfl,hc]
    change (weave S (g,h) ∈ fits x ∧ Walk (weave S (g,h)) home (x ∆ y)) ↔
      Walk (force x f g) home (x ∆ y) ∧ h ∈ fits x
    rw [e]
    constructor
    · rintro ⟨k,b⟩
      exact ⟨same k ▸ b,k⟩
    · rintro ⟨b,k⟩
      exact ⟨k,by rw [same k]; exact b⟩
  have m : MeasurableSet (event x y) := (mfit x).inter (mWalk _)
  have r := (weave_mp v S).measure_preimage m.nullMeasurableSet
  rw [eq,Measure.prod_prod,← flux,← show weight v x = plane v (fits x) from rfl,mul_comm] at r
  have t := (weight_pos V a).ne'
  have k : weight v x ≠ ∞ := measure_ne_top _ _
  exact (ENNReal.mul_right_inj t k).mp r

end
end TurmiteLean.Redraw.Probability.Home
