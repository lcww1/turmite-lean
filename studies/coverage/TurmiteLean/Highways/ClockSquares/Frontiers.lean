import TurmiteLean.Highways.ClockSquares.Orbit

namespace TurmiteLean.Highways.ClockSquares
open SquareAtlas SquareCircuit PrefixCertificate GrowingStrips

theorem physical_checkpoints {l : Layout} (v : l.Valid) {d : Entry} (h : ready l d=true)
    {w : Word} (a : Agrees d.opening w) (n : Nat) :
    let t := d.start+l.elapsed n
    (orbit w t).cell=(l.north.atStage n).cell ∧
    (orbit w (t+l.southOffset+32*n)).cell=(l.south.atStage n).cell := by
  have hit := checkpoints v h n
  have s (t : Nat) := (visit_bound_transfer _ _ a t (bounded v h t) t (Nat.le_refl _)).1
  exact ⟨(s _).trans (congrArg Pose.cell hit.1),(s _).trans (congrArg Pose.cell hit.2.1)⟩

theorem four_frontiers {l : Layout} (v : l.Valid) {d : Entry} (h : ready l d=true)
    {w : Word} (a : Agrees d.opening w) : FourFrontiers (fun t => (orbit w t).cell) := by
  intro after radius
  let n := 1+after+radius+l.north.base.cell.1.natAbs+l.north.base.cell.2.natAbs+
    l.south.base.cell.1.natAbs+l.south.base.cell.2.natAbs
  obtain ⟨_,north,south,pos,_⟩ := v.geometry
  obtain ⟨hn,hs⟩ := physical_checkpoints v h a n
  have ge := Nat.mul_le_mul_right n (show 1≤l.linear by omega)
  simp only [Nat.one_mul] at ge
  have nt : after≤d.start+l.elapsed n := by unfold Layout.elapsed; dsimp [n] at *; omega
  have st : after≤d.start+l.elapsed n+l.southOffset+32*n := by omega
  refine ⟨⟨_,nt,?_⟩,⟨_,st,?_⟩,⟨_,st,?_⟩,⟨_,nt,?_⟩⟩ <;> dsimp only <;>
    first | (rw [hn]; simp [Anchor.atStage,moved,north,n]; omega)
          | (rw [hs]; simp [Anchor.atStage,moved,south,n]; omega)

theorem no_highway {l : Layout} (v : l.Valid) {d : Entry} (h : ready l d=true)
    {w : Word} (a : Agrees d.opening w) : ¬TranslatedTail (fun t => (orbit w t).cell) := by
  apply opposite_frontiers_exclude _ .north
  · intro after z
    obtain ⟨t,ht,lt⟩ := (four_frontiers v h a after z.natAbs).2.2.1
    dsimp only at lt; exact ⟨t,ht,by change (orbit w t).cell.2<z; omega⟩
  · intro after z
    obtain ⟨t,ht,lt⟩ := (four_frontiers v h a after z.natAbs).2.2.2
    dsimp only at lt; exact ⟨t,ht,by change z<(orbit w t).cell.2; omega⟩

end TurmiteLean.Highways.ClockSquares
