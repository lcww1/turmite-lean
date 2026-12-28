module
public import BlankUpper
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/- Geometry of the face graph, after Miller. -/
set_option autoImplicit false
open Ant hiding norm
namespace Window
/-- Two faces are neighbours when they touch at a corner only. -/
def Neighbour (f g : P) : Prop := |f.1 - g.1| = 1 ∧ |f.2 - g.2| = 1

/-- `S` together with all neighbours of its faces. -/
def expand (S : Set P) : Set P := S ∪ {g | ∃ f ∈ S, Neighbour f g}

theorem Neighbour.symm {f g : P} (h : Neighbour f g) : Neighbour g f := by
  unfold Neighbour at *
  rwa [abs_sub_comm g.1, abs_sub_comm g.2]

theorem Neighbour.norm_le {f g : P} (h : Neighbour f g) : Ant.norm g ≤ Ant.norm f + 1 := by
  simp only [Neighbour, abs_eq (zero_le_one' ℤ)] at h
  unfold Ant.norm
  omega

/-- A site joins two neighbouring faces. -/
theorem ends_neighbour (p : P) : Neighbour (ends p).1 (ends p).2 := by
  unfold ends Neighbour
  split <;> simp [nw]

theorem expand_far (d : ℕ) : expand {f | d + 1 ≤ Ant.norm f} ⊆ {f | d ≤ Ant.norm f} := by
  rintro g (h | ⟨f, h, n⟩)
  · exact Nat.le_of_succ_le h
  · have := n.symm.norm_le
    have : d + 1 ≤ Ant.norm f := h
    change d ≤ Ant.norm g
    omega

end Window
