import TurmiteLean.Highways.ClockSquares.Entries.LRLLLLLLLLLLRLRL
import TurmiteLean.Highways.ClockSquares.Entries.LRLLLLLLRRLLLLRL
import TurmiteLean.Highways.ClockSquares.Entries.LRLLLRRLLRLRLRLL
import TurmiteLean.Highways.ClockSquares.Entries.LRLLLLLLRLLRR
import TurmiteLean.Highways.ClockSquares.Entries.LRLLLLLRRLLLRR
import TurmiteLean.Highways.ClockSquares.Entries.LRLLLLLRRLRLRLRR
import TurmiteLean.Highways.ClockSquares.Entries.LRLLLLLRRLLRLLL
import TurmiteLean.Highways.ClockSquares.Entries.LRLLLRRRLRRLLL
import TurmiteLean.Highways.ClockSquares.Entries.LRLLLLRRLLLRRRR
import TurmiteLean.Highways.ClockSquares.Entries.LRLLLRRRLLLRLRR
import TurmiteLean.Highways.ClockSquares.Entries.LRLLLRLLLLRLLLLR
import TurmiteLean.Highways.ClockSquares.Frontiers

/-! The 22 frontier-clock matches in the left-first atlas. Every physical
departure after entry is given by its listed expanding-square itinerary. -/
namespace TurmiteLean.Highways.AtlasClockSquares
open SquareCircuit SquareAtlas ClockSquares PrefixCertificate GrowingStrips

def panel : List (Layout × ClockSquares.Entry) := [
  (LRLLLLLLLLLLRLRL.layout,LRLLLLLLLLLLRLRL.ruleLRLLLLLLLLLLRLRL),
  (LRLLLLLLRRLLLLRL.layout,LRLLLLLLRRLLLLRL.ruleLRLLLLLLLLLLRRRL),
  (LRLLLLLLRRLLLLRL.layout,LRLLLLLLRRLLLLRL.ruleLRLLLLLLRRLLLLRL),
  (LRLLLRRLLRLRLRLL.layout,LRLLLRRLLRLRLRLL.ruleLRLLLLLLLLLRLLRR),
  (LRLLLRRLLRLRLRLL.layout,LRLLLRRLLRLRLRLL.ruleLRLLLLLLLRLRRRLR),
  (LRLLLRRLLRLRLRLL.layout,LRLLLRRLLRLRLRLL.ruleLRLLLRLLLLLLRRLL),
  (LRLLLRRLLRLRLRLL.layout,LRLLLRRLLRLRLRLL.ruleLRLLLRRLLRLRLRLL),
  (LRLLLLLLRLLRR.layout,LRLLLLLLRLLRR.ruleLRLLLLLLRLLRR),
  (LRLLLLLRRLLLRR.layout,LRLLLLLRRLLLRR.ruleLRLLLLLRRLLLRR),
  (LRLLLLLRRLRLRLRR.layout,LRLLLLLRRLRLRLRR.ruleLRLLLLLRRLLRLL),
  (LRLLLLLRRLRLRLRR.layout,LRLLLLLRRLRLRLRR.ruleLRLLLLLRRLRLRLRR),
  (LRLLLLLRRLRLRLRR.layout,LRLLLLLRRLRLRLRR.ruleLRLLLLRLLLLLLRR),
  (LRLLLLLRRLRLRLRR.layout,LRLLLLLRRLRLRLRR.ruleLRLLLRRLLRRRLLL),
  (LRLLLLLRRLLRLLL.layout,LRLLLLLRRLLRLLL.ruleLRLLLLLRRLLRLLL),
  (LRLLLLLRRLLRLLL.layout,LRLLLLLRRLLRLLL.ruleLRLLLRRLRRRL),
  (LRLLLLLRRLLRLLL.layout,LRLLLLLRRLLRLLL.ruleLRLLLRRLRRRLLR),
  (LRLLLRRRLRRLLL.layout,LRLLLRRRLRRLLL.ruleLRLLLLLRRRRLLLL),
  (LRLLLRRRLRRLLL.layout,LRLLLRRRLRRLLL.ruleLRLLLRRRLRRLLL),
  (LRLLLLRRLLLRRRR.layout,LRLLLLRRLLLRRRR.ruleLRLLLLRRLLLRRRR),
  (LRLLLRRRLLLRLRR.layout,LRLLLRRRLLLRLRR.ruleLRLLLLRRRRRLRLLL),
  (LRLLLRRRLLLRLRR.layout,LRLLLRRRLLLRLRR.ruleLRLLLRRRLLLRLRR),
  (LRLLLRLLLLRLLLLR.layout,LRLLLRLLLLRLLLLR.ruleLRLLLRLLLLRLLLLR)]

def layouts : List Layout := [
  LRLLLLLLLLLLRLRL.layout,
  LRLLLLLLRRLLLLRL.layout,
  LRLLLRRLLRLRLRLL.layout,
  LRLLLLLLRLLRR.layout,
  LRLLLLLRRLLLRR.layout,
  LRLLLLLRRLRLRLRR.layout,
  LRLLLLLRRLLRLLL.layout,
  LRLLLRRRLRRLLL.layout,
  LRLLLLRRLLLRRRR.layout,
  LRLLLRRRLLLRLRR.layout,
  LRLLLRLLLLRLLLLR.layout]

theorem coverage : panel.length=22 ∧ (panel.map (fun p => p.2.literal.turns)).Nodup ∧ layouts.length=11 := by decide +kernel

theorem verified {l : Layout} {d : ClockSquares.Entry} (h : (l,d)∈panel) : l.Valid ∧ ready l d=true := by
  simp only [panel,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · cases h; exact ⟨LRLLLLLLLLLLRLRL.valid,LRLLLLLLLLLLRLRL.readyLRLLLLLLLLLLRLRL⟩
  · cases h; exact ⟨LRLLLLLLRRLLLLRL.valid,LRLLLLLLRRLLLLRL.readyLRLLLLLLLLLLRRRL⟩
  · cases h; exact ⟨LRLLLLLLRRLLLLRL.valid,LRLLLLLLRRLLLLRL.readyLRLLLLLLRRLLLLRL⟩
  · cases h; exact ⟨LRLLLRRLLRLRLRLL.valid,LRLLLRRLLRLRLRLL.readyLRLLLLLLLLLRLLRR⟩
  · cases h; exact ⟨LRLLLRRLLRLRLRLL.valid,LRLLLRRLLRLRLRLL.readyLRLLLLLLLRLRRRLR⟩
  · cases h; exact ⟨LRLLLRRLLRLRLRLL.valid,LRLLLRRLLRLRLRLL.readyLRLLLRLLLLLLRRLL⟩
  · cases h; exact ⟨LRLLLRRLLRLRLRLL.valid,LRLLLRRLLRLRLRLL.readyLRLLLRRLLRLRLRLL⟩
  · cases h; exact ⟨LRLLLLLLRLLRR.valid,LRLLLLLLRLLRR.readyLRLLLLLLRLLRR⟩
  · cases h; exact ⟨LRLLLLLRRLLLRR.valid,LRLLLLLRRLLLRR.readyLRLLLLLRRLLLRR⟩
  · cases h; exact ⟨LRLLLLLRRLRLRLRR.valid,LRLLLLLRRLRLRLRR.readyLRLLLLLRRLLRLL⟩
  · cases h; exact ⟨LRLLLLLRRLRLRLRR.valid,LRLLLLLRRLRLRLRR.readyLRLLLLLRRLRLRLRR⟩
  · cases h; exact ⟨LRLLLLLRRLRLRLRR.valid,LRLLLLLRRLRLRLRR.readyLRLLLLRLLLLLLRR⟩
  · cases h; exact ⟨LRLLLLLRRLRLRLRR.valid,LRLLLLLRRLRLRLRR.readyLRLLLRRLLRRRLLL⟩
  · cases h; exact ⟨LRLLLLLRRLLRLLL.valid,LRLLLLLRRLLRLLL.readyLRLLLLLRRLLRLLL⟩
  · cases h; exact ⟨LRLLLLLRRLLRLLL.valid,LRLLLLLRRLLRLLL.readyLRLLLRRLRRRL⟩
  · cases h; exact ⟨LRLLLLLRRLLRLLL.valid,LRLLLLLRRLLRLLL.readyLRLLLRRLRRRLLR⟩
  · cases h; exact ⟨LRLLLRRRLRRLLL.valid,LRLLLRRRLRRLLL.readyLRLLLLLRRRRLLLL⟩
  · cases h; exact ⟨LRLLLRRRLRRLLL.valid,LRLLLRRRLRRLLL.readyLRLLLRRRLRRLLL⟩
  · cases h; exact ⟨LRLLLLRRLLLRRRR.valid,LRLLLLRRLLLRRRR.readyLRLLLLRRLLLRRRR⟩
  · cases h; exact ⟨LRLLLRRRLLLRLRR.valid,LRLLLRRRLLLRLRR.readyLRLLLLRRRRRLRLLL⟩
  · cases h; exact ⟨LRLLLRRRLLLRLRR.valid,LRLLLRRRLLLRLRR.readyLRLLLRRRLLLRLRR⟩
  · cases h; exact ⟨LRLLLRLLLLRLLLLR.valid,LRLLLRLLLLRLLLLR.readyLRLLLRLLLLRLLLLR⟩

theorem itinerary {l : Layout} {d : ClockSquares.Entry} (h : (l,d)∈panel) (n k : Nat)
    (hk : k<(l.path n).length) : (⟨(orbit d.literal (d.start+k)).cell,(orbit d.literal (d.start+k)).heading⟩ : Pose)=
      (l.path n)[k].pose :=
  pose_on_path (verified h).1 (verified h).2 (agrees_original _ _) n k hk

theorem square {l : Layout} {d : ClockSquares.Entry} (h : (l,d)∈panel)
    {w : Word} (a : Agrees d.opening w) :
    FourFrontiers (fun t => (orbit w t).cell) ∧ ¬TranslatedTail (fun t => (orbit w t).cell) ∧
    ∀ t z, physicalDepartures w t z≤d.cap := by
  obtain ⟨v,ok⟩ := verified h
  refine ⟨ClockSquares.four_frontiers v ok a,ClockSquares.no_highway v ok a,?_⟩
  intro t z
  rw [physical_count (bounded v ok) w a,←opening_length ok]
  exact Nat.le_trans (model_count_le_peak ..) (bounded v ok t)

theorem blank_start {l : Layout} {d : ClockSquares.Entry} (h : (l,d)∈panel) :
    FourFrontiers (fun t => (orbit d.literal t).cell) ∧ ¬TranslatedTail (fun t => (orbit d.literal t).cell) :=
  ⟨(square h (agrees_original _ _)).1,(square h (agrees_original _ _)).2.1⟩

theorem suffix {l : Layout} {d : ClockSquares.Entry} (h : (l,d)∈panel) (tail : List Rotor) :
    ¬TranslatedTail (fun t => (orbit (extendWord d.opening tail) t).cell) :=
  (square h (agrees_suffix _ _)).2.1

end TurmiteLean.Highways.AtlasClockSquares
