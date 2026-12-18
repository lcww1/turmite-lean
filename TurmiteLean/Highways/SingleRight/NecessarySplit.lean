import TurmiteLean.Highways.SingleRight.Block492
import TurmiteLean.Highways.SingleRight.Block494

/-!
# A common final pose can conceal a branch in the transient

Lengths 492 through 496 agree at the recorded right count, position and
heading. But the clock has second difference 656 across 492, 493 and 494.
Use the proved affine-clock law to locate a necessary split of the
winning-corner sequence between lengths 493 and 494.
-/

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine.Interval

theorem split493 : ¬ Common 488 38072320 491 492 := by
  intro eq
  have a := certificate492.1
  have b := certificate494.1
  have c : Common 488 38072320 490 491 := a.common
  let w : Weights := ⟨1,1,by decide⟩
  have r : Range w 490 492 491 := ⟨by decide,by decide,by decide,by unfold Mix w; decide⟩
  have ha : (terminal 490 488 38072320).h = Side.east := a.firstHead
  have hb : (terminal 492 488 38072320).h = Side.east := b.firstHead
  have h := (c.trans eq).final_clock r (ha.trans hb.symm)
  have t₀ : (terminal 490 488 38072320).clock = 18920760599 := a.firstTime
  have t₁ : (terminal 491 488 38072320).clock = 18959219123 := a.lastTime
  have t₂ : (terminal 492 488 38072320).clock = 18997678303 := b.firstTime
  rw [t₀,t₂,t₁] at h
  exact (by unfold Mix; decide : ¬ Mix ⟨1,1,by decide⟩ 18920760599 18997678303 18959219123) h

theorem different_headings :
    ∃ i, i ≤ 38072320 ∧ (trajectory 491 488 i).h ≠ (trajectory 492 488 i).h := by
  apply Classical.byContradiction
  intro same
  apply split493
  intro i le
  have a : Common 488 38072320 490 491 := certificate492.1.common
  have b : Common 488 38072320 492 494 := certificate494.1.common
  exact ⟨(a i le).2.1,(b i le).1,Classical.byContradiction (fun h => same ⟨i,le,h⟩)⟩

theorem no_shared_492_496 : ¬ Common 488 38072320 490 494 :=
  split_persists split493 (by decide) (by decide) (by decide) (by decide)

end TurmiteLean.Highways.SingleRight.Blank
