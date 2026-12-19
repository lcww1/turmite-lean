import Three
import Induction

namespace TurmiteLean.Highways.Radius
open Memory Excursions Short

theorem power_trips {w : Word} {r N : Nat} {avoid : List Cell} (k : Nat) (hk : 0<k)
    (h : Trip w blank r N avoid) : Trip (power w k hk) blank r N avoid := by
  obtain ⟨a,i,j,l,p,q,e,m,n,u,g⟩ := h
  have cn : old (power w k hk) blank j≠0 := by
    intro zero
    have z := projected w k hk j
    have ink := z.ink (walk (power w k hk) blank j).cell
    rw [z.cell] at ink
    unfold old State.read at n zero
    rw [z.cell] at zero
    rw [zero,Nat.zero_mod] at ink
    exact n ink.symm
  unfold Trip
  rw [same_path]
  exact ⟨a,i,j,l,p,q,e,m,cn,u,g⟩

theorem LRL_base : Barrier LRL 2 := checked (fuel:=50) (by decide +kernel)

theorem LRL_four (s : State) (v : Valid LRL s) (p : Painted s)
    (N : Nat) (avoid : List Cell) : Trip LRL s 4 N avoid :=
  LRL_three.trips (by unfold Mixed; decide) v p N avoid

theorem LRL_powers (k : Nat) (hk : 0<k) (N : Nat) (avoid : List Cell) :
    Trip (power LRL k hk) blank 4 N avoid :=
  power_trips k hk (LRL_four blank (valid_blank LRL) paint_blank N avoid)

theorem LRL_remaining :
    (∀ r, 3≤r → ¬Saturated LRL (r+1)) ↔
      ∀ s, Valid LRL s → Painted s → ¬BoundedMemory LRL s :=
  induction_criterion (by unfold Mixed; decide) LRL_three

theorem LRL_target (h : ∀ r, 3≤r → ¬Saturated LRL (r+1)) :
    ¬BoundedMemory LRL blank ∧ DeepRead LRL blank :=
  blank_if_no_saturation (by unfold Mixed; decide) LRL_three h

#print axioms quiet_iff_memory
#print axioms last_entry
#print axioms trim_entrance
#print axioms obstruction
#print axioms barrier_iff
#print axioms radius_step
#print axioms induction_criterion
#print axioms saturated_highway
#print axioms checked
#print axioms LRL_base
#print axioms LRL_three
#print axioms LRL_four
#print axioms LRL_powers
#print axioms LRL_remaining
#print axioms LRL_target
end TurmiteLean.Highways.Radius
