import TurmiteLean.Highways.SquareAtlas.Circuit
import TurmiteLean.Highways.SquareCircuit.PathClass

/-! Blank-start motion, lifetime departure bounds, and recognition for any
certified square circuit. Stored colours use the modulus of the target word. -/
namespace TurmiteLean.Highways.SquareAtlas
open SquareCircuit PrefixCertificate GrowingStrips

theorem self_agrees (p : Word) : Agrees p p := by
  intro j hj; rw [Nat.mod_eq_of_lt hj]

theorem state_law {c : Circuit} (s : Certified c) {w : Word} (agree : Agrees c.opening w) (t : Nat) :
    (orbit w t).cell=(sample c.opening t).cell ∧ (orbit w t).heading=(sample c.opening t).heading ∧
    ∀ z, (orbit w t).symbols z=(sample c.opening t).count z % w.turns.length :=
  visit_bound_transfer c.opening w agree t (global_bound s t) t (Nat.le_refl _)

theorem departure_bound {c : Circuit} (s : Certified c) {w : Word} (agree : Agrees c.opening w) (t : Nat) (z : Cell) :
    physicalDepartures w t z≤c.opening.turns.length := by
  rw [physical_count (global_bound s) w agree]; exact Nat.le_trans (model_count_le_peak ..) (global_bound s t)

theorem checkpoints {c : Circuit} (s : Certified c) {w : Word} (agree : Agrees c.opening w) (n : Nat) :
    (orbit w (c.northTime n)).cell=(c.north.atStage n).cell ∧
    (orbit w (c.southTime n)).cell=(c.south.atStage n).cell := by
  exact ⟨(state_law s agree _).1.trans (congrArg Pose.cell (north_checkpoint s n).1),
    (state_law s agree _).1.trans (congrArg Pose.cell (south_checkpoint s n))⟩

def FourFrontiers (pos : Nat → Cell) : Prop := ∀ (after radius : Nat),
  (∃ t≥after, (pos t).1 < -(radius:Int)) ∧ (∃ t≥after, (radius:Int)<(pos t).1) ∧
  (∃ t≥after, (pos t).2 < -(radius:Int)) ∧ (∃ t≥after, (radius:Int)<(pos t).2)

theorem four_frontiers {c : Circuit} (s : Certified c) {w : Word} (agree : Agrees c.opening w) :
    FourFrontiers (fun t => (orbit w t).cell) := by
  intro after radius
  let n := 1+after+radius+c.north.base.cell.1.natAbs+c.north.base.cell.2.natAbs+
    c.south.base.cell.1.natAbs+c.south.base.cell.2.natAbs
  obtain ⟨hn,hs⟩ := checkpoints s agree n
  have ge := north_ge s.toValid n
  have nt : after≤c.northTime n := by dsimp [n] at *; omega
  have st : after≤c.southTime n := by unfold Circuit.southTime; omega
  have up : (radius:Int)<(orbit w (c.northTime n)).cell.2 := by
    rw [hn]; simp [Anchor.atStage,moved,s.northDy,n]; omega
  have down : (orbit w (c.southTime n)).cell.2 < -(radius:Int) := by
    rw [hs]; simp [Anchor.atStage,moved,s.southDy,n]; omega
  refine ⟨?_,?_,⟨_,st,down⟩,⟨_,nt,up⟩⟩ <;> rcases s.horizontal with ⟨nx,sx⟩|⟨nx,sx⟩
  · refine ⟨_,nt,?_⟩; dsimp only; rw [hn]; simp [Anchor.atStage,moved,nx,n]; omega
  · refine ⟨_,st,?_⟩; dsimp only; rw [hs]; simp [Anchor.atStage,moved,sx,n]; omega
  · refine ⟨_,st,?_⟩; dsimp only; rw [hs]; simp [Anchor.atStage,moved,sx,n]; omega
  · refine ⟨_,nt,?_⟩; dsimp only; rw [hn]; simp [Anchor.atStage,moved,nx,n]; omega

theorem no_highway {c : Circuit} (s : Certified c) {w : Word} (agree : Agrees c.opening w) :
    ¬ TranslatedTail (fun t => (orbit w t).cell) := by
  apply opposite_frontiers_exclude _ .north
  · intro after z
    obtain ⟨t,h,lt⟩ := (four_frontiers s agree after z.natAbs).2.2.1
    dsimp only at lt; exact ⟨t,h,by change (orbit w t).cell.2<z; omega⟩
  · intro after z
    obtain ⟨t,h,lt⟩ := (four_frontiers s agree after z.natAbs).2.2.2
    dsimp only at lt; exact ⟨t,h,by change z<(orbit w t).cell.2; omega⟩

theorem suffix_law {c : Circuit} (s : Certified c) (suffix : List Rotor) (t : Nat) :
    let w := extendWord c.opening suffix
    (orbit w t).cell=(orbit c.opening t).cell ∧ (orbit w t).heading=(orbit c.opening t).heading ∧
    ∀ z, physicalDepartures w t z=physicalDepartures c.opening t z := by
  have a := agrees_suffix c.opening suffix
  have b := self_agrees c.opening
  exact ⟨(state_law s a t).1.trans (state_law s b t).1.symm,
    (state_law s a t).2.1.trans (state_law s b t).2.1.symm,fun z =>
      (physical_count (global_bound s) _ a t z).trans (physical_count (global_bound s) _ b t z).symm⟩

end TurmiteLean.Highways.SquareAtlas
