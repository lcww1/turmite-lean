import TurmiteLean.Highways.SingleRight.IntervalSummary
import TurmiteLean.Highways.SingleRight.Range492.Profile
import TurmiteLean.Highways.SingleRight.Range492.Part000
import TurmiteLean.Highways.SingleRight.Range492.Part001
import TurmiteLean.Highways.SingleRight.Range492.Part002
import TurmiteLean.Highways.SingleRight.Range492.Part003
import TurmiteLean.Highways.SingleRight.Range492.Part004
import TurmiteLean.Highways.SingleRight.Range492.Part005
import TurmiteLean.Highways.SingleRight.Range492.Part006
import TurmiteLean.Highways.SingleRight.Range492.Part007
import TurmiteLean.Highways.SingleRight.Range492.Part008
import TurmiteLean.Highways.SingleRight.Range492.Part009
import TurmiteLean.Highways.SingleRight.Range492.Part010
import TurmiteLean.Highways.SingleRight.Range492.Part011
import TurmiteLean.Highways.SingleRight.Range492.Part012
import TurmiteLean.Highways.SingleRight.Range492.Part013
import TurmiteLean.Highways.SingleRight.Range492.Part014
import TurmiteLean.Highways.SingleRight.Range492.Part015
import TurmiteLean.Highways.SingleRight.Range492.Part016
import TurmiteLean.Highways.SingleRight.Range492.Part017
import TurmiteLean.Highways.SingleRight.Range492.Part018
import TurmiteLean.Highways.SingleRight.Range492.Part019
import TurmiteLean.Highways.SingleRight.Range492.Part020
import TurmiteLean.Highways.SingleRight.Range492.Part021
import TurmiteLean.Highways.SingleRight.Range492.Part022
import TurmiteLean.Highways.SingleRight.Range492.Part023
import TurmiteLean.Highways.SingleRight.Range492.Part024
import TurmiteLean.Highways.SingleRight.Range492.Part025
import TurmiteLean.Highways.SingleRight.Range492.Part026
import TurmiteLean.Highways.SingleRight.Range492.Part027
import TurmiteLean.Highways.SingleRight.Range492.Part028
import TurmiteLean.Highways.SingleRight.Range492.Part029
import TurmiteLean.Highways.SingleRight.Range492.Part030
import TurmiteLean.Highways.SingleRight.Range492.Part031
import TurmiteLean.Highways.SingleRight.Range492.Part032
import TurmiteLean.Highways.SingleRight.Range492.Part033
import TurmiteLean.Highways.SingleRight.Range492.Part034
import TurmiteLean.Highways.SingleRight.Range492.Part035
import TurmiteLean.Highways.SingleRight.Range492.Part036
import TurmiteLean.Highways.SingleRight.Range492.Part037
import TurmiteLean.Highways.SingleRight.Range492.Part038
import TurmiteLean.Highways.SingleRight.Range492.Part039
import TurmiteLean.Highways.SingleRight.Range492.Part040
import TurmiteLean.Highways.SingleRight.Range492.Part041
import TurmiteLean.Highways.SingleRight.Range492.Part042
import TurmiteLean.Highways.SingleRight.Range492.Part043
import TurmiteLean.Highways.SingleRight.Range492.Part044
import TurmiteLean.Highways.SingleRight.Range492.Part045
import TurmiteLean.Highways.SingleRight.Range492.Part046
import TurmiteLean.Highways.SingleRight.Range492.Part047
import TurmiteLean.Highways.SingleRight.Range492.Part048

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_intervals srRange492 srRange492p 49

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine.Interval Range492

private theorem accepted492 {s : Pair} (h : many profile.m (profile.m+profile.width) 38072320 (KernelMachine.Interval.origin 488) = s)
    (ok : profile.accept 488 36 s = true) :
    profile.Summary 488 38072320 ∧
    ∀ j : Nat, j ≤ 1 → Highway (fun i => orbit (word (490+j)) (18920760599+38458524*j+i))
      (56*(490+j+2)-52) (-2,-2) :=
  ⟨profile.summary 488 36 38072320 (by decide) h ok,
    profile.confirm 488 36 38072320 (by decide) good h ok⟩

theorem certificate492 :
    profile.Summary 488 38072320 ∧
    ∀ j : Nat, j ≤ 1 → Highway (fun i => orbit (word (490+j)) (18920760599+38458524*j+i))
      (56*(490+j+2)-52) (-2,-2) :=
  accepted492 srRange492 (by decide +kernel)

theorem block492 (j : Nat) (le : j ≤ 1) :
    Highway (fun i => orbit (word (490+j)) (18920760599+38458524*j+i))
      (56*(490+j+2)-52) (-2,-2) :=
  certificate492.2 j le

theorem range492 (n : Nat) (l : 492 ≤ n) (u : n ≤ 493) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show 492+j-2 = 490+j by omega,show 492+j = 490+j+2 by omega]
  exact ⟨_,_,block492 j (by omega)⟩

end TurmiteLean.Highways.SingleRight.Blank
