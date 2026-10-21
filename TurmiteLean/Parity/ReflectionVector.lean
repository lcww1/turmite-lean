import TurmiteLean.Parity.ReflectionLap
import TurmiteLean.Parity.VectorInterface

/-!
# Mirror compatibility of a correct answer vector

A semantic compatibility corollary: at an actual return of a block-aligned, reflection-invariant start, two
scheduled requests whose entries lie on mirror-image components have equal coordinates in every correct
answer vector (`vector_mirror_coordinates`, `vector_mirror_coordinates_entry`; `schedule_mirror_coordinates`
for the schedule of the completed fold). It combines `VecCorrect` with the proved history symmetry
(`mirror_label_eq`) and curve-label constancy. Component membership appears in the hypothesis of this
semantic theorem only — no runtime oracle, cache, request, schedule or vector definition is changed; nothing
assumes that a supplied context list contains every reflected partner, and the schedule length is not
claimed to be halved. Mirror equality gives no value for a self-mirror curve (the hypothesis then relates a
request to itself), and anchor D is not derived from it.
-/

namespace TurmiteLean.Parity
open Classical

/-- **Mirror compatibility.** Scheduled requests whose entries lie on mirror-image components at the return
T_i have equal coordinates in a correct vector. -/
theorem vector_mirror_coordinates {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (i : Nat)
    (sched : List ParityRequest) (vec : Fin sched.length → Parity) (hvec : VecCorrect σ₀ hb i sched vec)
    (j j' : Fin sched.length)
    (hmirror : (tiling (lapIter i σ₀)).CurveConnected (reflectHalfEdge (sched[j.1]'j.2).entry)
      (sched[j'.1]'j'.2).entry) : vec j = vec j' := by
  rw [← hvec j, ← hvec j']
  exact (mirror_label_eq σ₀ hb hρ i hmirror).symm

/-- The same with the entry-preserving reflected representative. -/
theorem vector_mirror_coordinates_entry {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (i : Nat)
    (sched : List ParityRequest) (vec : Fin sched.length → Parity) (hvec : VecCorrect σ₀ hb i sched vec)
    (j j' : Fin sched.length)
    (hmirror : (tiling (lapIter i σ₀)).CurveConnected (reflectEntry (sched[j.1]'j.2).entry)
      (sched[j'.1]'j'.2).entry) : vec j = vec j' := by
  rw [← hvec j, ← hvec j']
  exact (mirror_label_eq_entry σ₀ hb hρ i hmirror).symm

/-- For the schedule of the completed fold. -/
theorem schedule_mirror_coordinates {σ₀ : SymbolField} (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (i : Nat)
    (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (items : List (DecisionContext × Nat)) (vec : Fin (schedule R o ov items).length → Parity)
    (hvec : VecCorrect σ₀ hb i (schedule R o ov items) vec) (j j' : Fin (schedule R o ov items).length)
    (hmirror : (tiling (lapIter i σ₀)).CurveConnected (reflectHalfEdge ((schedule R o ov items)[j.1]'j.2).entry)
      ((schedule R o ov items)[j'.1]'j'.2).entry) : vec j = vec j' :=
  vector_mirror_coordinates hb hρ i _ vec hvec j j' hmirror

end TurmiteLean.Parity
