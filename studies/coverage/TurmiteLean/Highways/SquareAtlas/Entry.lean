import TurmiteLean.Highways.SquareAtlas.Census
import TurmiteLean.Highways.SquareAtlas.TailReads

namespace TurmiteLean.Highways.SquareAtlas
open PrefixCertificate GrowingStrips SquareCircuit

structure Entry where
  circuit : Circuit
  horizon : Nat
  probe : Fin circuit.opening.turns.length → Nat
  members : List (List Rotor)
  tailIndex : Nat

structure Verified (e : Entry) : Prop where
  dynamics : Certified e.circuit
  sharp : (sample e.circuit.opening e.horizon).count (0,0)=e.circuit.opening.turns.length ∧
    (sample e.circuit.opening (e.horizon-1)).peak<e.circuit.opening.turns.length
  probed : ∀ i, e.probe i<e.horizon ∧ (sample e.circuit.opening (e.probe i)).read=i.val
  longOpening : 15≤e.circuit.opening.turns.length
  census : smallWords e.circuit.opening=e.members
  tailOK : TailCheck e.circuit e.tailIndex=true

theorem Verified.recognition {e : Entry} (v : Verified e) (w : Word) : Agrees e.circuit.opening w ↔
    ∀ t≤e.horizon, (orbit w t).cell=(orbit e.circuit.opening t).cell :=
  agrees_iff_trace (self_agrees _) (global_bound v.dynamics) e.horizon e.probe v.probed w

theorem Verified.atlas_members {e : Entry} (v : Verified e) (w : Word) :
    w.turns∈e.members ↔ w.turns.length≤16 ∧ Agrees e.circuit.opening w := by
  rw [← v.census]; exact smallWords_exact v.longOpening

theorem Verified.first_maximum {e : Entry} (v : Verified e) {w : Word} (a : Agrees e.circuit.opening w) :
    physicalDepartures w e.horizon (0,0)=e.circuit.opening.turns.length ∧
    ∀ t<e.horizon, ∀ z, physicalDepartures w t z<e.circuit.opening.turns.length := by
  constructor
  · rw [physical_count (global_bound v.dynamics) w a]; exact v.sharp.1
  · intro t ht z
    rw [physical_count (global_bound v.dynamics) w a]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (model_count_le_peak ..) (sample_peak_mono _ (by omega))) v.sharp.2

/-- The largest raw turn index after entry is attained arbitrarily late. -/
theorem Verified.recurrent_turn {e : Entry} (v : Verified e) {w : Word} (a : Agrees e.circuit.opening w) :
    (∀ t≥e.circuit.entry, physicalDepartures w t (orbit w t).cell≤e.tailIndex) ∧
    (∀ after, ∃ t≥after, physicalDepartures w t (orbit w t).cell=e.tailIndex) := by
  have raw (t : Nat) : physicalDepartures w t (orbit w t).cell=(sample e.circuit.opening t).read := by
    rw [physical_count (global_bound v.dynamics) w a,(state_law v.dynamics a t).1]; rfl
  simp only [raw]
  exact tail_reads v.dynamics v.tailOK

def conflicting (p q : Word) : Bool :=
  (List.range (min p.turns.length q.turns.length)).any (fun j => p.turns[j]? != q.turns[j]?)

theorem conflicting_disjoint {p q w : Word} (conflict : conflicting p q=true)
    (a : Agrees p w) (b : Agrees q w) : False := by
  obtain ⟨j,hj,ne⟩ := List.any_eq_true.mp conflict
  have lt := List.mem_range.mp hj
  have hp : j<p.turns.length := by omega
  have hq : j<q.turns.length := by omega
  have eqn := (a j hp).symm.trans (b j hq)
  simp only [List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq,Option.getD_some] at eqn
  simp [List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq,eqn] at ne

end TurmiteLean.Highways.SquareAtlas
