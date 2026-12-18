import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLLLRRRLRRRLStage0
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLLLRRRLRRRLStage1
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLLRRRLLRLLRRStage0
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLLRRRLLRLLRRStage1
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRLLRRLLRLRRStage0
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLLRLLLRLLStage0
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLLRLLLRLLStage1
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLLRLLLRLLStage2
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLRLLLLRLStage0
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLRLLLLRLStage1
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLRLLLRLLStage0
import TurmiteLean.Highways.SquareCaptures.Matches.LRLLLRRLRLLLRLLStage1
import TurmiteLean.Highways.SquareCaptures.Necessary
import TurmiteLean.Highways.SquareCaptures.Bounds

/-! Atlas rules reaching a certified clockwise square after a new blank transient.
The clock offset applies to every subsequent physical step. The raw departure
bound is the length of the unwrapped opening, which can exceed the rule length. -/
namespace TurmiteLean.Highways.AtlasSquareCaptures
open PrefixCertificate GrowingStrips SquareCircuit SquareAtlas SquareCaptures
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

structure Batch where
  basin : Basin
  arrivals : List Arrival

def batches : List Batch := [
  ⟨Matches.LRLLLLLRRRLRRRLStage0.basin,Matches.LRLLLLLRRRLRRRLStage0.arrivals⟩,
  ⟨Matches.LRLLLLLRRRLRRRLStage1.basin,Matches.LRLLLLLRRRLRRRLStage1.arrivals⟩,
  ⟨Matches.LRLLLLRRRLLRLLRRStage0.basin,Matches.LRLLLLRRRLLRLLRRStage0.arrivals⟩,
  ⟨Matches.LRLLLLRRRLLRLLRRStage1.basin,Matches.LRLLLLRRRLLRLLRRStage1.arrivals⟩,
  ⟨Matches.LRLLLRLLRRLLRLRRStage0.basin,Matches.LRLLLRLLRRLLRLRRStage0.arrivals⟩,
  ⟨Matches.LRLLLRRLLRLLLRLLStage0.basin,Matches.LRLLLRRLLRLLLRLLStage0.arrivals⟩,
  ⟨Matches.LRLLLRRLLRLLLRLLStage1.basin,Matches.LRLLLRRLLRLLLRLLStage1.arrivals⟩,
  ⟨Matches.LRLLLRRLLRLLLRLLStage2.basin,Matches.LRLLLRRLLRLLLRLLStage2.arrivals⟩,
  ⟨Matches.LRLLLRRLRLLLLRLStage0.basin,Matches.LRLLLRRLRLLLLRLStage0.arrivals⟩,
  ⟨Matches.LRLLLRRLRLLLLRLStage1.basin,Matches.LRLLLRRLRLLLLRLStage1.arrivals⟩,
  ⟨Matches.LRLLLRRLRLLLRLLStage0.basin,Matches.LRLLLRRLRLLLRLLStage0.arrivals⟩,
  ⟨Matches.LRLLLRRLRLLLRLLStage1.basin,Matches.LRLLLRRLRLLLRLLStage1.arrivals⟩]

private theorem batches_checked {p : Batch} (h : p∈batches) :
    p.basin.Valid ∧ p.arrivals.all (ready p.basin)=true := by
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨Matches.LRLLLLLRRRLRRRLStage0.valid,Matches.LRLLLLLRRRLRRRLStage0.checked⟩
  · exact ⟨Matches.LRLLLLLRRRLRRRLStage1.valid,Matches.LRLLLLLRRRLRRRLStage1.checked⟩
  · exact ⟨Matches.LRLLLLRRRLLRLLRRStage0.valid,Matches.LRLLLLRRRLLRLLRRStage0.checked⟩
  · exact ⟨Matches.LRLLLLRRRLLRLLRRStage1.valid,Matches.LRLLLLRRRLLRLLRRStage1.checked⟩
  · exact ⟨Matches.LRLLLRLLRRLLRLRRStage0.valid,Matches.LRLLLRLLRRLLRLRRStage0.checked⟩
  · exact ⟨Matches.LRLLLRRLLRLLLRLLStage0.valid,Matches.LRLLLRRLLRLLLRLLStage0.checked⟩
  · exact ⟨Matches.LRLLLRRLLRLLLRLLStage1.valid,Matches.LRLLLRRLLRLLLRLLStage1.checked⟩
  · exact ⟨Matches.LRLLLRRLLRLLLRLLStage2.valid,Matches.LRLLLRRLLRLLLRLLStage2.checked⟩
  · exact ⟨Matches.LRLLLRRLRLLLLRLStage0.valid,Matches.LRLLLRRLRLLLLRLStage0.checked⟩
  · exact ⟨Matches.LRLLLRRLRLLLLRLStage1.valid,Matches.LRLLLRRLRLLLLRLStage1.checked⟩
  · exact ⟨Matches.LRLLLRRLRLLLRLLStage0.valid,Matches.LRLLLRRLRLLLRLLStage0.checked⟩
  · exact ⟨Matches.LRLLLRRLRLLLRLLStage1.valid,Matches.LRLLLRRLRLLLRLLStage1.checked⟩

def captures : List (Basin × Arrival) :=
  batches.flatMap (fun p => p.arrivals.map (fun a => (p.basin,a)))

theorem verified {b : Basin} {d : Arrival} (mem : (b,d)∈captures) :
    b.Valid ∧ ready b d=true := by
  obtain ⟨p,h,k⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,ha,eqn⟩ := List.mem_map.mp k
  cases eqn
  exact ⟨(batches_checked h).1,List.all_eq_true.mp (batches_checked h).2 _ ha⟩

def atlasWords : List (List Rotor) := captures.flatMap (fun e => smallWords e.2.opening)

theorem coverage : captures.length=105 ∧ atlasWords.length=112 ∧ atlasWords.Nodup := by decide +kernel

theorem lengths : captures.all (fun e => decide (17≤e.2.opening.turns.length ∧ e.2.opening.turns.length≤45))=true := by decide +kernel

theorem members {w : Word} : w.turns∈atlasWords ↔ w.turns.length≤16 ∧
    ∃ e∈captures, Agrees e.2.opening w := by
  have test (e : Basin × Arrival) (h : e∈captures) :
      w.turns∈smallWords e.2.opening ↔ w.turns.length≤16 ∧ Agrees e.2.opening w := by
    have both := of_decide_eq_true (List.all_eq_true.mp lengths e h)
    exact smallWords_exact (by omega)
  constructor
  · intro h
    obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp h
    exact ⟨((test e he).mp hw).1,e,he,((test e he).mp hw).2⟩
  · rintro ⟨size,e,he,a⟩
    exact List.mem_flatMap.mpr ⟨e,he,(test e he).mpr ⟨size,a⟩⟩

theorem mutually_exclusive : captures.Pairwise (fun a b => ∀ w : Word,
    ¬(Agrees a.2.opening w ∧ Agrees b.2.opening w)) := by
  have cmp : captures.Pairwise (fun a b => conflicting a.2.opening b.2.opening=true) := by decide +kernel
  exact cmp.imp (by intro a b h w both; exact conflicting_disjoint h both.1 both.2)

theorem different_transients {e : Basin × Arrival} (h : e∈captures) {old : Entry} (ho : old∈catalogue)
    {w : Word} (a : Agrees e.2.opening w) : ¬Agrees old.circuit.opening w := by
  have cmp : captures.all (fun a => catalogue.all (fun b => conflicting a.2.opening b.circuit.opening))=true := by decide +kernel
  exact conflicting_disjoint (List.all_eq_true.mp (List.all_eq_true.mp cmp e h) old ho) a

/-- At the two recorded instants and at every later step both physical poses agree. -/
theorem same_square {b : Basin} {d : Arrival} (h : (b,d)∈captures)
    {w : Word} (a : Agrees d.opening w) (k : Nat) :
    (orbit w (d.start+k)).cell=(orbit b.reference.circuit.opening (b.time+k)).cell ∧
    (orbit w (d.start+k)).heading=(orbit b.reference.circuit.opening (b.time+k)).heading :=
  captured (verified h).1 (verified h).2 a k

theorem blank_class {b : Basin} {d : Arrival} (h : (b,d)∈captures) (w : Word) :
    Agrees d.opening w ↔ ∀ t≤d.start, (orbit w t).cell=(orbit d.opening t).cell :=
  recognition (verified h).1 (verified h).2 w

theorem consequences {b : Basin} {d : Arrival} (h : (b,d)∈captures) {w : Word} (a : Agrees d.opening w) :
    FourFrontiers (fun t => (orbit w t).cell) ∧ ¬TranslatedTail (fun t => (orbit w t).cell) ∧
    (∀ t z, physicalDepartures w t z≤d.opening.turns.length) ∧
    ∃ z, physicalDepartures w d.start z=d.opening.turns.length := by
  obtain ⟨v,ok⟩ := verified h
  exact ⟨four_frontiers_of_capture v ok a,no_highway_of_capture v ok a,sharp_departures v ok a⟩

theorem suffix_classes {b : Basin} {d : Arrival} (h : (b,d)∈captures) (suffix : List Rotor) :
    let w := extendWord d.opening suffix
    FourFrontiers (fun t => (orbit w t).cell) ∧ ¬TranslatedTail (fun t => (orbit w t).cell) :=
  ⟨(consequences h (agrees_suffix _ suffix)).1,(consequences h (agrees_suffix _ suffix)).2.1⟩

def motif : Word := ⟨[.left,.right,.left,.left,.left],by decide⟩
def clockwise : List Entry := catalogue.filter (fun e => e.tailIndex==4)

theorem clockwise_count : clockwise.length=11 := by decide +kernel

/-- Following any certified clockwise head path forever, even after two
different finite transients, forces the first five cyclic turn choices. -/
theorem motif_required {e : Entry} (h : e∈clockwise) (w : Word) (s r : Nat)
    (same : ∀ k, (orbit w (s+k)).cell=(orbit e.circuit.opening (r+k)).cell) : Agrees motif w := by
  obtain ⟨mem,idx⟩ := List.mem_filter.mp h
  have v := catalogue_verified mem
  have four := v.tailOK
  rw [beq_iff_eq.mp idx] at four
  have agree : clockwise.all (fun q => (List.range 5).all (fun j =>
      q.circuit.opening.turns[j]?.getD .left==motif.turns[j]?.getD .left))=true := by decide +kernel
  intro j hj
  change j<5 at hj
  exact (required_turns v.dynamics four w s r same j hj).trans
    (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp agree e h) j (List.mem_range.mpr hj)))

end TurmiteLean.Highways.AtlasSquareCaptures
