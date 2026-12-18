import TurmiteLean.Highways.SquareCircuit.PathClass
import TurmiteLean.Highways.SquareCircuit.Boundary
import TurmiteLean.Highways.SquareCircuit.Checks

/-!
# The expanding square for LRLLLRRLRLL

The head starts at the origin facing north on the blank lattice. A count at
time t includes departures on steps 0 through t−1. After 454 moves, stage n
consists of two laps with 364 fixed moves and n copies of each of eight
16-move segments. The north and south checkpoints are in physical coordinates.

Each template departure gives a point, ray or quadrant of sites in the
coordinates x+y and x−y. For any site the charts recover the stage, copy and
tick of each departure. Clipping the tile coordinates to the box [−5,5]²
preserves their ordering and their raw counts. Finite checks establish that
each site's reads start at zero, are consecutive and lie below 15. The motion
and history proofs then replay the whole itinerary from blank.

A compatible word uses the same turns at raw counts 0 through 14 when read
cyclically. The first 209 moves witness all fifteen choices.
-/
namespace TurmiteLean.Highways.LRLLLRRLRLL
open PrefixCertificate GrowingStrips SquareCircuit.SquareRule

theorem literal_agrees : Agrees opening literal := by
  have h : prefixOf literal 14=opening := rfl
  rw [← h]; exact agrees_original literal 14

/-- The complete physical state, with the actual target word's colour modulus. -/
theorem orbit_law (w : Word) (agree : Agrees opening w) (t : Nat) :
    (orbit w t).cell=(sample opening t).cell ∧ (orbit w t).heading=(sample opening t).heading ∧
    ∀ z, (orbit w t).symbols z=(sample opening t).count z % w.turns.length :=
  visit_bound_transfer opening w agree t (global_peak sorted ledgers t) t (Nat.le_refl _)

abbrev departures := SquareCircuit.physicalDepartures

theorem departure_law (w : Word) (agree : Agrees opening w) (t : Nat) (z : Cell) :
    departures w t z=(sample opening t).count z :=
  SquareCircuit.physical_count (global_peak sorted ledgers) w agree t z

theorem at_most_fifteen (w : Word) (agree : Agrees opening w) (t : Nat) (z : Cell) :
    departures w t z≤15 := by
  rw [departure_law w agree]
  exact Nat.le_trans (SquareCircuit.model_count_le_peak ..) (global_peak sorted ledgers t)

/-- The origin attains the lifetime bound on the 209th move. -/
theorem fifteen_at_origin (w : Word) (agree : Agrees opening w) :
    departures w 209 (0,0)=15 := by
  rw [departure_law w agree]
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 12000000 in
  decide +kernel

theorem checkpoints (w : Word) (agree : Agrees opening w) (n : Nat) :
    (orbit w (northTime n)).cell=(-3-2*(n:Int),5+2*(n:Int)) ∧
    (orbit w (southTime n)).cell=(5+2*(n:Int),-7-2*(n:Int)) := by
  have hn := congrArg SquareCircuit.Pose.cell (northern sorted ledgers n).1
  have hs := congrArg SquareCircuit.Pose.cell (southern sorted ledgers n)
  rw [(orbit_law w agree _).1,(orbit_law w agree _).1]
  simp only [corner1,corner6,affine] at hn hs
  exact ⟨by rw [hn]; congr 1 <;> omega,by rw [hs]; congr 1 <;> omega⟩

/-- After every time s the head reaches both opposite corners outside any fixed box. -/
theorem opposite_quadrants (w : Word) (agree : Agrees opening w) (s radius : Nat) :
    (∃ t≥s, (orbit w t).cell.1 < -(radius:Int) ∧ (radius:Int) < (orbit w t).cell.2) ∧
    (∃ t≥s, (radius:Int) < (orbit w t).cell.1 ∧ (orbit w t).cell.2 < -(radius:Int)) := by
  let n := s+radius
  obtain ⟨hn,hs⟩ := checkpoints w agree n
  have h := northTime_ge n
  refine ⟨⟨northTime n,?_,?_⟩,⟨southTime n,?_,?_⟩⟩
  · dsimp [n] at *; omega
  · rw [hn]; dsimp [n]; constructor <;> omega
  · unfold southTime; dsimp [n] at *; omega
  · rw [hs]; dsimp [n]; constructor <;> omega

/-- After every time s the head crosses every fixed latitude in both senses. -/
theorem opposite_frontiers (w : Word) (agree : Agrees opening w) (s : Nat) (z : Int) :
    (∃ t≥s, (orbit w t).cell.2<z) ∧ (∃ t≥s, z<(orbit w t).cell.2) := by
  obtain ⟨⟨n,hn,_,yn⟩,⟨k,hk,_,yk⟩⟩ := opposite_quadrants w agree s z.natAbs
  exact ⟨⟨k,hk,by omega⟩,⟨n,hn,by omega⟩⟩

theorem no_highway (w : Word) (agree : Agrees opening w) :
    ¬ TranslatedTail (fun t => (orbit w t).cell) :=
  opposite_frontiers_exclude _ .north (fun s z => (opposite_frontiers w agree s z).1)
    (fun s z => (opposite_frontiers w agree s z).2)

theorem literal_no_highway : ¬ TranslatedTail (fun t => (orbit literal t).cell) :=
  no_highway literal literal_agrees

/-- Every finite suffix has the literal rule's head path, headings and raw counts at all times. -/
theorem suffix_same_orbit (suffix : List Rotor) (t : Nat) :
    let w := extendWord opening suffix
    (orbit w t).cell=(orbit literal t).cell ∧ (orbit w t).heading=(orbit literal t).heading ∧
    ∀ z, departures w t z=departures literal t z := by
  obtain ⟨h,d,_⟩ := orbit_law _ (agrees_suffix opening suffix) t
  obtain ⟨h',d',_⟩ := orbit_law _ literal_agrees t
  exact ⟨h.trans h'.symm,d.trans d'.symm,fun z =>
    (departure_law _ (agrees_suffix opening suffix) t z).trans (departure_law _ literal_agrees t z).symm⟩

theorem suffix_no_highway (suffix : List Rotor) :
    ¬ TranslatedTail (fun t => (orbit (extendWord opening suffix) t).cell) :=
  no_highway _ (agrees_suffix opening suffix)

private def probeTime (j : Fin 15) : Nat :=
  ([0,4,8,16,24,60,64,68,72,76,84,88,164,204,208] : List Nat)[j.val]?.getD 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem probes : ∀ j : Fin 15, probeTime j<209 ∧ (sample opening (probeTime j)).read=j.val := by
  decide +kernel

/-- The first 209 moves decide membership of the entire infinite path class. -/
theorem agrees_iff_first_209 (w : Word) : Agrees opening w ↔
    ∀ t≤209, (orbit w t).cell=(orbit literal t).cell :=
  SquareCircuit.agrees_iff_trace literal_agrees (global_peak sorted ledgers) 209 probeTime probes w

end TurmiteLean.Highways.LRLLLRRLRLL
