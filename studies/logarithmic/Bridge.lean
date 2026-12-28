import Results
import Ledger

/-!
The Atlas literal walker and the existing TurmiteLean walker use east/north
coordinates. Conversion preserves the complete tape and does not rotate the
word. The family proof has already accounted for the upstream reflection.
-/
namespace TurmiteLean.Highways.PairedCrossings
open Memory

def rotor (c : Char) : Rotor := if c = 'L' then .left else .right

def literal (w : String) (hw : 0 < w.toList.length) : Word :=
  ⟨w.toList.map rotor, List.ne_nil_of_length_pos (by simpa using hw)⟩

def heading : Atlas.Heading → Side
  | .N => .north | .E => .east | .S => .south | .W => .west

def state (s : Atlas.State) : State := ⟨s.p, heading s.d, s.tape⟩

theorem one_step (w : String) (hw : 0 < w.toList.length) (s : Atlas.State)
    (valid : Valid (literal w hw) (state s)) :
    step (literal w hw) (state s) = state (Atlas.step w s) := by
  have lt := valid s.p
  simp only [state, literal, List.length_map] at lt
  simp only [step, State.read, literal, state, Atlas.step, List.length_map,
    List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
  by_cases h : w.toList[s.tape s.p] = 'L'
  · simp [rotor, h]
    cases s.d <;> exact ⟨rfl, rfl⟩
  · simp [rotor, h]
    cases s.d <;> exact ⟨rfl, rfl⟩

theorem trajectory (w : String) (hw : 0 < w.toList.length) (t : Nat) :
    walk (literal w hw) blank t = state (Atlas.run w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [walk, Atlas.run, ih]
    exact one_step _ _ _ (ih ▸ valid_walk (valid_blank (literal w hw)) t)

theorem highway_iff (w : String) (hw : 0 < w.toList.length) :
    Highway (literal w hw) blank ↔ Atlas.Highway w := by
  have same (t : Nat) : pos (literal w hw) blank t = (Atlas.run w t).p :=
    congrArg State.cell (trajectory w hw t)
  constructor
  · rintro ⟨N,p,⟨x,y⟩,hp,hv,h⟩
    refine ⟨N,p,hp,x,y,?_,?_⟩
    · by_cases hx : x = 0
      · exact .inr fun hy => hv (by rw [hx, hy])
      · exact .inl hx
    · intro t ht
      simpa only [same, shift] using h t ht
  · rintro ⟨N,p,hp,x,y,hv,h⟩
    refine ⟨N,p,(x,y),hp,?_,?_⟩
    · intro e
      rcases hv with hx | hy
      · exact hx (congrArg Prod.fst e)
      · exact hy (congrArg Prod.snd e)
    · intro t ht
      rw [same, same]
      exact h t ht

/-- The same literal from blank, with unbounded first returns outside
    any finite set of bases. No fixed base is required. -/
theorem consequences (w : String) (h : Atlas.Growth w)
    (mix : Mixed (literal w h.1.1)) :
    ¬ Highway (literal w h.1.1) blank ∧ Excursions.DeepRead (literal w h.1.1) blank := by
  have nh := mt (highway_iff w h.1.1).mp h.2.2
  exact ⟨nh, Excursions.deep_read mix (valid_blank _) paint_blank nh⟩

#print axioms one_step
#print axioms trajectory
#print axioms highway_iff
#print axioms consequences
end TurmiteLean.Highways.PairedCrossings
