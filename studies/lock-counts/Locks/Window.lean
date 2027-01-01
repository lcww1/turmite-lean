import Locks.Write
import Locks.Quick
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 1024
open scoped Topology
variable {v : Word}

def near (x D : Mask) : Set Mask := {u | ∀ i ∈ D, i ∈ u ↔ i ∈ x}
def cp (x D : Mask) : Mask → ℝ := (near x D).indicator 1

theorem cp01 (x D : Mask) : UnitF (cp x D) := by
  intro u
  by_cases h : u ∈ near x D <;> simp [cp,h]

theorem shrink {x D F u : Mask} (h : D ⊆ F) (e : u ∈ near x F) : u ∈ near x D :=
  fun _ i => e _ (h i)

def bothSides (c : Cell) : Mask := {(c,.left),(c,.right)}
theorem both_mem (c : Cell) (r : Rotor) : (c,r) ∈ bothSides c := by
  cases r <;> simp [bothSides]

theorem close_force {x u D : Mask} (m : u ∈ near x D) {c : Cell}
    (b : bothSides c ⊆ D) {f g : Tiles} (a : f ∈ fits x) (e : g ∈ fits u) (r : Tiles) :
    force x f r c = force u g r c := by
  have eq (z : Rotor) : (c,z) ∈ u ↔ (c,z) ∈ x := m _ (b (both_mem _ _))
  have sub {z : Rotor} (h : (c,z) ∈ x) : f c = g c :=
    (a _ h).trans (e _ ((eq z).mpr h)).symm
  have M : c ∈ u.image Prod.fst ↔ c ∈ x.image Prod.fst := by
    constructor
    · intro h
      obtain ⟨⟨d,z⟩,j,e⟩ := Finset.mem_image.mp h
      change d = c at e
      subst d
      exact Finset.mem_image_of_mem _ ((eq _).mp j)
    · intro h
      obtain ⟨⟨d,z⟩,j,e⟩ := Finset.mem_image.mp h
      change d = c at e
      subst d
      exact Finset.mem_image_of_mem _ ((eq _).mpr j)
  simp only [force,weave,M]
  split
  next t =>
    obtain ⟨⟨d,z⟩,h,hc⟩ := Finset.mem_image.mp t
    change d = c at hc
    subst d
    exact sub h
  · rfl

def works (x : Mask) (z D : Mask) : Set Tiles :=
  {r | ∀ u ∈ near x D, ∀ g ∈ fits u, Walk (force u g r) home z}

theorem local_prob (V : Both v) {x} (a : (fits x).Nonempty) (y : Mask)
    (t : ℝ≥0∞) (lt : t < kernel v x y) :
    ∃ D, ∀ u ∈ near x D, AnyKey v u → t ≤ kernel v u (u ∆ (x ∆ y)) := by
  obtain ⟨f,h⟩ := a
  let W := works x (x ∆ y)
  have M : Monotone W := by
    intro i j sub r m u e g b
    exact m u (shrink sub e) g b
  have b : kernel v x y ≤ plane v (⋃ D, W D) := by
    rw [← fresh_draw V h]
    apply measure_mono
    intro r hr
    obtain ⟨s,k,p⟩ := Walk.locality hr
    refine mem_iUnion.mpr ⟨s.biUnion (fun d => bothSides d.1),?_⟩
    intro u m g e
    apply p
    intro d hd
    have H : bothSides d.1 ⊆ s.biUnion (fun j => bothSides j.1) :=
      fun _ i => Finset.mem_biUnion.mpr ⟨d,hd,i⟩
    have ef : force x f r d.1 = force u g r d.1 := close_force (c := d.1) m H h e r
    rw [← ef]
    exact k _ hd
  rw [M.measure_iUnion] at b
  obtain ⟨D,hD⟩ := lt_iSup_iff.mp (lt.trans_le b)
  refine ⟨D,fun u m K => ?_⟩
  obtain ⟨g,e⟩ := nonempty_of_measure_ne_zero K.1
  rw [← fresh_draw V e,change]
  exact hD.le.trans (measure_mono fun _ h => h u m g e)


end
end TurmiteLean.Redraw.Probability.Locks
