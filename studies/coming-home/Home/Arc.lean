import Paired.Corollaries

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

/-- An upper lock records both its cell and the turn to be kept.
Conflicting masks have zero weight. -/
abbrev Mask := Finset (Cell × Rotor)

def fits (x : Mask) : Set Tiles :=
  {f | ∀ d ∈ x, f d.1 = d.2}

def pins (f : Tiles) (s : Finset Cell) : Mask := s.image fun c => (c,f c)

theorem own (f : Tiles) (s : Finset Cell) : f ∈ fits (pins f s) := by
  intro d h
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
  rfl

theorem fixed (x : Mask) {f : Tiles} (a : f ∈ fits x) :
    fits x = (↑(x.image Prod.fst) : Set Cell).pi (fun c => {f c}) := by
  ext g
  constructor
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hc
    exact (h d hd).trans (a d hd).symm
  · intro h d hd
    exact (show g d.1 = f d.1 from h d.1 (Finset.mem_image_of_mem _ hd)).trans (a d hd)

theorem mfit (x : Mask) : MeasurableSet (fits x) := by
  rw [show fits x = ⋂ d : ↥x, {f : Tiles | f d.val.1 = d.val.2} by
    ext f; simp [fits,Set.mem_iInter]]
  exact MeasurableSet.iInter fun d => (measurable_pi_apply (X := fun _ : Cell => Rotor)
    d.val.1) (measurableSet_singleton _)

def weight (v : Word) (x : Mask) := plane v (fits x)

theorem product_weight (v : Word) {x : Mask} {f : Tiles} (a : f ∈ fits x) :
    weight v x = ∏ c ∈ x.image Prod.fst, mass v {f c} := by
  rw [weight,fixed x a]
  exact Measure.infinitePi_pi (fun _ : Cell => mass v) (fun _ _ => measurableSet_singleton _)

theorem weight_pos {v : Word} (V : Both v) {x : Mask} {f : Tiles} (a : f ∈ fits x) :
    0 < weight v x := by
  rw [product_weight v a]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => (mass_pos V _).ne')

theorem weight_free (v : Word) : weight v ∅ = 1 := by
  simp [weight,fits,show {f : Tiles | True} = univ from rfl]

/-- Record the parity of each cell/turn pair on the upper walk.
The exit pose itself contributes no read. -/
inductive Walk (f : Tiles) : Position → Mask → Prop where
  | stop {p} : p.1.2 < 0 → Walk f p ∅
  | step {p : Position} {z} : 0 ≤ p.1.2 → Walk f (next f p) z →
      Walk f p (z ∆ {(p.1,f p.1)})

theorem Walk.unique {f : Tiles} {p : Position} {z t : Mask}
    (a : Walk f p z) (b : Walk f p t) : z = t := by
  induction a generalizing t with
  | stop h => cases b with
    | stop => rfl
    | step g => omega
  | step h _ ih => cases b with
    | stop g => omega
    | step _ e => rw [ih e]

theorem Walk.agree {f : Tiles} {p : Position} {z : Mask} (a : Walk f p z) :
    f ∈ fits z := by
  induction a with
  | stop => simp [fits]
  | step _ _ ih =>
    intro d h
    rcases Finset.mem_union.mp (Finset.symmDiff_subset_union h) with l|r
    · exact ih d l
    · rw [Finset.mem_singleton.mp r]

theorem Walk.locality {f : Tiles} {p : Position} {z : Mask} (a : Walk f p z) :
    ∃ d : Mask, f ∈ fits d ∧ ∀ g ∈ fits d, Walk g p z := by
  induction a with
  | stop h => exact ⟨∅,by simp [fits],fun _ _ => .stop h⟩
  | @step p z h _ ih =>
    obtain ⟨d,u,b⟩ := ih
    refine ⟨insert (p.1,f p.1) d,?_,?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl|r
      · rfl
      · exact u c r
    · intro g hg
      have e : g p.1 = f p.1 := hg _ (Finset.mem_insert_self _ _)
      have m : next g p = next f p := by simp [next,e]
      rw [← e]
      apply Walk.step h
      rw [m]
      exact b g (fun c hc => hg c (Finset.mem_insert_of_mem hc))

theorem mWalk (z : Mask) : MeasurableSet {f | Walk f home z} := by
  let I := {d : Mask // ∀ f ∈ fits d, Walk f home z}
  have e : {f | Walk f home z} = ⋃ d : I, fits d.val := by
    ext f
    rw [Set.mem_iUnion]
    constructor
    · intro a
      obtain ⟨d,u,h⟩ := Walk.locality a
      exact ⟨⟨d,h⟩,u⟩
    · rintro ⟨d,h⟩
      exact d.property f h
  rw [e]
  exact MeasurableSet.iUnion fun d => mfit _

theorem step_eq (f : Tiles) {p : Position} (a : Proper p) :
    route (directed f) p = next f p := by
  rw [oriented _ _ a]
  have e : directed (directed f) p.1 = f p.1 := by
    unfold directed
    split <;> simp_all only [other_other]
  simp only [next,e]

theorem walk_exists {f : Tiles} {p q : Position} {n : ℕ}
    (a : Ports.Path (directed f) p n q) (h : Proper p) (endpt : q.1.2 < 0) :
    ∃ z, Walk f p z := by
  induction a with
  | nil => exact ⟨_,.stop endpt⟩
  | @cons p q n hp rest ih =>
    have pr := proper_next f h
    rw [← step_eq f h] at pr
    obtain ⟨z,hz⟩ := ih pr endpt
    rw [step_eq f h] at hz
    exact ⟨_,.step hp hz⟩

theorem closed_ae {v : Word} (V : Both v) : ∀ᵐ f ∂plane v, ∃ z, Walk f home z := by
  filter_upwards [Strip.edited_half_plane V] with f hf
  obtain ⟨j,n,h⟩ := hf [] f (fun _ _ => rfl) 0
  exact walk_exists h proper_home (by simp [exitPort])

end
end TurmiteLean.Redraw.Probability.Home
