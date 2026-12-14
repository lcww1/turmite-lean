import TurmiteLean.Highways.SingleRight.IntervalSummary
import TurmiteLean.Highways.SingleRight.Range494.Profile
import TurmiteLean.Highways.SingleRight.Range494.Part000
import TurmiteLean.Highways.SingleRight.Range494.Part001
import TurmiteLean.Highways.SingleRight.Range494.Part002
import TurmiteLean.Highways.SingleRight.Range494.Part003
import TurmiteLean.Highways.SingleRight.Range494.Part004
import TurmiteLean.Highways.SingleRight.Range494.Part005
import TurmiteLean.Highways.SingleRight.Range494.Part006
import TurmiteLean.Highways.SingleRight.Range494.Part007
import TurmiteLean.Highways.SingleRight.Range494.Part008
import TurmiteLean.Highways.SingleRight.Range494.Part009
import TurmiteLean.Highways.SingleRight.Range494.Part010
import TurmiteLean.Highways.SingleRight.Range494.Part011
import TurmiteLean.Highways.SingleRight.Range494.Part012
import TurmiteLean.Highways.SingleRight.Range494.Part013
import TurmiteLean.Highways.SingleRight.Range494.Part014
import TurmiteLean.Highways.SingleRight.Range494.Part015
import TurmiteLean.Highways.SingleRight.Range494.Part016
import TurmiteLean.Highways.SingleRight.Range494.Part017
import TurmiteLean.Highways.SingleRight.Range494.Part018
import TurmiteLean.Highways.SingleRight.Range494.Part019
import TurmiteLean.Highways.SingleRight.Range494.Part020
import TurmiteLean.Highways.SingleRight.Range494.Part021
import TurmiteLean.Highways.SingleRight.Range494.Part022
import TurmiteLean.Highways.SingleRight.Range494.Part023
import TurmiteLean.Highways.SingleRight.Range494.Part024
import TurmiteLean.Highways.SingleRight.Range494.Part025
import TurmiteLean.Highways.SingleRight.Range494.Part026
import TurmiteLean.Highways.SingleRight.Range494.Part027
import TurmiteLean.Highways.SingleRight.Range494.Part028
import TurmiteLean.Highways.SingleRight.Range494.Part029
import TurmiteLean.Highways.SingleRight.Range494.Part030
import TurmiteLean.Highways.SingleRight.Range494.Part031
import TurmiteLean.Highways.SingleRight.Range494.Part032
import TurmiteLean.Highways.SingleRight.Range494.Part033
import TurmiteLean.Highways.SingleRight.Range494.Part034
import TurmiteLean.Highways.SingleRight.Range494.Part035
import TurmiteLean.Highways.SingleRight.Range494.Part036
import TurmiteLean.Highways.SingleRight.Range494.Part037
import TurmiteLean.Highways.SingleRight.Range494.Part038
import TurmiteLean.Highways.SingleRight.Range494.Part039
import TurmiteLean.Highways.SingleRight.Range494.Part040
import TurmiteLean.Highways.SingleRight.Range494.Part041
import TurmiteLean.Highways.SingleRight.Range494.Part042
import TurmiteLean.Highways.SingleRight.Range494.Part043
import TurmiteLean.Highways.SingleRight.Range494.Part044
import TurmiteLean.Highways.SingleRight.Range494.Part045
import TurmiteLean.Highways.SingleRight.Range494.Part046
import TurmiteLean.Highways.SingleRight.Range494.Part047
import TurmiteLean.Highways.SingleRight.Range494.Part048

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_intervals srRange494 srRange494p 49

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine.Interval Range494

private theorem accepted494 {s : Pair} (h : many profile.m (profile.m+profile.width) 38072320 (KernelMachine.Interval.origin 488) = s)
    (ok : profile.accept 488 36 s = true) :
    profile.Summary 488 38072320 ∧
    ∀ j : Nat, j ≤ 2 → Highway (fun i => orbit (word (492+j)) (18997678303+38458532*j+i))
      (56*(492+j+2)-52) (-2,-2) :=
  ⟨profile.summary 488 36 38072320 (by decide) h ok,
    profile.confirm 488 36 38072320 (by decide) good h ok⟩

theorem certificate494 :
    profile.Summary 488 38072320 ∧
    ∀ j : Nat, j ≤ 2 → Highway (fun i => orbit (word (492+j)) (18997678303+38458532*j+i))
      (56*(492+j+2)-52) (-2,-2) :=
  accepted494 srRange494 (by decide +kernel)

theorem block494 (j : Nat) (le : j ≤ 2) :
    Highway (fun i => orbit (word (492+j)) (18997678303+38458532*j+i))
      (56*(492+j+2)-52) (-2,-2) :=
  certificate494.2 j le

theorem range494 (n : Nat) (l : 494 ≤ n) (u : n ≤ 496) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show 494+j-2 = 492+j by omega,show 494+j = 492+j+2 by omega]
  exact ⟨_,_,block494 j (by omega)⟩

end TurmiteLean.Highways.SingleRight.Blank
