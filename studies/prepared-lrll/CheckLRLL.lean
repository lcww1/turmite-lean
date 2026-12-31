import Exclusion
import SeedControl

namespace TurmiteLean.Highways.PreparedLRLL

/- The wrong side and blank can survive short pose-only checks. Compare
   the corresponding source grid entry directly. No control is classified. -/
private theorem required_paint (a : State) (h : encode (flipState a) = source 0) :
    FourColourAnt.Color.fromNat (a.symbols (-1,0)) = .c3 :=
  congrArg (fun b => b.grid 1 0) h

theorem reject_side : encode (flipState (painted 1 3)) ≠ source 0 := by
  intro h
  exact (by decide : FourColourAnt.Color.fromNat ((painted 1 3).symbols (-1,0)) ≠ .c3)
    (required_paint _ h)

theorem reject_index : encode (flipState (painted (-1) 2)) ≠ source 0 := by
  intro h
  exact (by decide : FourColourAnt.Color.fromNat ((painted (-1) 2).symbols (-1,0)) ≠ .c3)
    (required_paint _ h)

theorem reject_blank : encode (flipState blank) ≠ source 0 := by
  intro h
  exact (by decide : FourColourAnt.Color.fromNat (blank.symbols (-1,0)) ≠ .c3)
    (required_paint _ h)

/-- RLLL is a rotation of LRLL without the corresponding change of background. -/
theorem reject_phase :
    encode (flipState (step ⟨[.right,.left,.left,.left], by decide⟩ seed)) ≠ source 1 := by
  intro h
  have bad : (-1 : Int) = 1 := congrArg (fun b => b.pose.x) h
  omega

#print axioms FourColourAnt.sound
#print axioms FourColourAnt.all_laps
#print axioms Start05.cert_ok
#print axioms Start05.numbers
#print axioms Start05.proved
#print axioms Start05.unbounded_box
#print axioms Start05.never_periodic_turns
#print axioms literal
#print axioms valid
#print axioms finite_seed
#print axioms reflect_walk
#print axioms physical_mirror
#print axioms encode_step
#print axioms encode_orbit
#print axioms all_times
#print axioms board
#print axioms position
#print axioms read_turn
#print axioms entrances
#print axioms poses
#print axioms next_tick
#print axioms length_eq
#print axioms clock_eq
#print axioms entrance
#print axioms landing
#print axioms half_open
#print axioms inclusive
#print axioms regular
#print axioms crossings
#print axioms excursions
#print axioms no_highway
#print axioms no_fixed_lag
#print axioms reject_side
#print axioms reject_index
#print axioms reject_blank
#print axioms reject_phase
#print axioms seedControl

#check seedControl
#check no_highway
#check no_fixed_lag
#check regular
#check half_open
#check inclusive
#check entrance
#check landing
#check literal
#check board
#check read_turn
#print tick
#print duration
#print site
#print ExactBox
#print Size
end TurmiteLean.Highways.PreparedLRLL
