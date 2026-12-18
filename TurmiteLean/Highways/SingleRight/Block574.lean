import TurmiteLean.Highways.SingleRight.IntervalSummary
import TurmiteLean.Highways.SingleRight.Range574.Profile
import TurmiteLean.Highways.SingleRight.Range574.Part000
import TurmiteLean.Highways.SingleRight.Range574.Part001
import TurmiteLean.Highways.SingleRight.Range574.Part002
import TurmiteLean.Highways.SingleRight.Range574.Part003
import TurmiteLean.Highways.SingleRight.Range574.Part004
import TurmiteLean.Highways.SingleRight.Range574.Part005
import TurmiteLean.Highways.SingleRight.Range574.Part006
import TurmiteLean.Highways.SingleRight.Range574.Part007
import TurmiteLean.Highways.SingleRight.Range574.Part008
import TurmiteLean.Highways.SingleRight.Range574.Part009
import TurmiteLean.Highways.SingleRight.Range574.Part010
import TurmiteLean.Highways.SingleRight.Range574.Part011
import TurmiteLean.Highways.SingleRight.Range574.Part012
import TurmiteLean.Highways.SingleRight.Range574.Part013
import TurmiteLean.Highways.SingleRight.Range574.Part014
import TurmiteLean.Highways.SingleRight.Range574.Part015
import TurmiteLean.Highways.SingleRight.Range574.Part016
import TurmiteLean.Highways.SingleRight.Range574.Part017
import TurmiteLean.Highways.SingleRight.Range574.Part018
import TurmiteLean.Highways.SingleRight.Range574.Part019
import TurmiteLean.Highways.SingleRight.Range574.Part020
import TurmiteLean.Highways.SingleRight.Range574.Part021
import TurmiteLean.Highways.SingleRight.Range574.Part022
import TurmiteLean.Highways.SingleRight.Range574.Part023
import TurmiteLean.Highways.SingleRight.Range574.Part024
import TurmiteLean.Highways.SingleRight.Range574.Part025
import TurmiteLean.Highways.SingleRight.Range574.Part026
import TurmiteLean.Highways.SingleRight.Range574.Part027
import TurmiteLean.Highways.SingleRight.Range574.Part028
import TurmiteLean.Highways.SingleRight.Range574.Part029
import TurmiteLean.Highways.SingleRight.Range574.Part030
import TurmiteLean.Highways.SingleRight.Range574.Part031
import TurmiteLean.Highways.SingleRight.Range574.Part032
import TurmiteLean.Highways.SingleRight.Range574.Part033
import TurmiteLean.Highways.SingleRight.Range574.Part034
import TurmiteLean.Highways.SingleRight.Range574.Part035
import TurmiteLean.Highways.SingleRight.Range574.Part036
import TurmiteLean.Highways.SingleRight.Range574.Part037
import TurmiteLean.Highways.SingleRight.Range574.Part038
import TurmiteLean.Highways.SingleRight.Range574.Part039
import TurmiteLean.Highways.SingleRight.Range574.Part040
import TurmiteLean.Highways.SingleRight.Range574.Part041
import TurmiteLean.Highways.SingleRight.Range574.Part042
import TurmiteLean.Highways.SingleRight.Range574.Part043
import TurmiteLean.Highways.SingleRight.Range574.Part044
import TurmiteLean.Highways.SingleRight.Range574.Part045
import TurmiteLean.Highways.SingleRight.Range574.Part046
import TurmiteLean.Highways.SingleRight.Range574.Part047
import TurmiteLean.Highways.SingleRight.Range574.Part048
import TurmiteLean.Highways.SingleRight.Range574.Part049
import TurmiteLean.Highways.SingleRight.Range574.Part050
import TurmiteLean.Highways.SingleRight.Range574.Part051
import TurmiteLean.Highways.SingleRight.Range574.Part052
import TurmiteLean.Highways.SingleRight.Range574.Part053
import TurmiteLean.Highways.SingleRight.Range574.Part054
import TurmiteLean.Highways.SingleRight.Range574.Part055

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_intervals srRange574 srRange574p 56

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine.Interval Range574

private theorem accepted574 {s : Pair} (h : many profile.m (profile.m+profile.width) 43654784 (KernelMachine.Interval.origin 464) = s)
    (ok : profile.accept 464 116 s = true) :
    profile.Summary 464 43654784 ∧
    ∀ j : Nat, j ≤ 6 → Highway (fun i => orbit (word (572+j)) (25291723517+44063976*j+i))
      (56*(572+j+2)-52) (2,2) :=
  ⟨profile.summary 464 116 43654784 (by decide) h ok,
    profile.confirm 464 116 43654784 (by decide) good h ok⟩

theorem certificate574 :
    profile.Summary 464 43654784 ∧
    ∀ j : Nat, j ≤ 6 → Highway (fun i => orbit (word (572+j)) (25291723517+44063976*j+i))
      (56*(572+j+2)-52) (2,2) :=
  accepted574 srRange574 (by decide +kernel)

theorem block574 (j : Nat) (le : j ≤ 6) :
    Highway (fun i => orbit (word (572+j)) (25291723517+44063976*j+i))
      (56*(572+j+2)-52) (2,2) :=
  certificate574.2 j le

theorem range574 (n : Nat) (l : 574 ≤ n) (u : n ≤ 580) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show 574+j-2 = 572+j by omega,show 574+j = 572+j+2 by omega]
  exact ⟨_,_,block574 j (by omega)⟩

end TurmiteLean.Highways.SingleRight.Blank
