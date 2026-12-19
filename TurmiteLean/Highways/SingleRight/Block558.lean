import TurmiteLean.Highways.SingleRight.IntervalSummary
import TurmiteLean.Highways.SingleRight.Range558.Profile
import TurmiteLean.Highways.SingleRight.Range558.Part000
import TurmiteLean.Highways.SingleRight.Range558.Part001
import TurmiteLean.Highways.SingleRight.Range558.Part002
import TurmiteLean.Highways.SingleRight.Range558.Part003
import TurmiteLean.Highways.SingleRight.Range558.Part004
import TurmiteLean.Highways.SingleRight.Range558.Part005
import TurmiteLean.Highways.SingleRight.Range558.Part006
import TurmiteLean.Highways.SingleRight.Range558.Part007
import TurmiteLean.Highways.SingleRight.Range558.Part008
import TurmiteLean.Highways.SingleRight.Range558.Part009
import TurmiteLean.Highways.SingleRight.Range558.Part010
import TurmiteLean.Highways.SingleRight.Range558.Part011
import TurmiteLean.Highways.SingleRight.Range558.Part012
import TurmiteLean.Highways.SingleRight.Range558.Part013
import TurmiteLean.Highways.SingleRight.Range558.Part014
import TurmiteLean.Highways.SingleRight.Range558.Part015
import TurmiteLean.Highways.SingleRight.Range558.Part016
import TurmiteLean.Highways.SingleRight.Range558.Part017
import TurmiteLean.Highways.SingleRight.Range558.Part018
import TurmiteLean.Highways.SingleRight.Range558.Part019
import TurmiteLean.Highways.SingleRight.Range558.Part020
import TurmiteLean.Highways.SingleRight.Range558.Part021
import TurmiteLean.Highways.SingleRight.Range558.Part022
import TurmiteLean.Highways.SingleRight.Range558.Part023
import TurmiteLean.Highways.SingleRight.Range558.Part024
import TurmiteLean.Highways.SingleRight.Range558.Part025
import TurmiteLean.Highways.SingleRight.Range558.Part026
import TurmiteLean.Highways.SingleRight.Range558.Part027
import TurmiteLean.Highways.SingleRight.Range558.Part028
import TurmiteLean.Highways.SingleRight.Range558.Part029
import TurmiteLean.Highways.SingleRight.Range558.Part030
import TurmiteLean.Highways.SingleRight.Range558.Part031
import TurmiteLean.Highways.SingleRight.Range558.Part032
import TurmiteLean.Highways.SingleRight.Range558.Part033
import TurmiteLean.Highways.SingleRight.Range558.Part034
import TurmiteLean.Highways.SingleRight.Range558.Part035
import TurmiteLean.Highways.SingleRight.Range558.Part036
import TurmiteLean.Highways.SingleRight.Range558.Part037
import TurmiteLean.Highways.SingleRight.Range558.Part038
import TurmiteLean.Highways.SingleRight.Range558.Part039
import TurmiteLean.Highways.SingleRight.Range558.Part040
import TurmiteLean.Highways.SingleRight.Range558.Part041
import TurmiteLean.Highways.SingleRight.Range558.Part042
import TurmiteLean.Highways.SingleRight.Range558.Part043
import TurmiteLean.Highways.SingleRight.Range558.Part044
import TurmiteLean.Highways.SingleRight.Range558.Part045
import TurmiteLean.Highways.SingleRight.Range558.Part046
import TurmiteLean.Highways.SingleRight.Range558.Part047
import TurmiteLean.Highways.SingleRight.Range558.Part048
import TurmiteLean.Highways.SingleRight.Range558.Part049
import TurmiteLean.Highways.SingleRight.Range558.Part050
import TurmiteLean.Highways.SingleRight.Range558.Part051
import TurmiteLean.Highways.SingleRight.Range558.Part052
import TurmiteLean.Highways.SingleRight.Range558.Part053
import TurmiteLean.Highways.SingleRight.Range558.Part054
import TurmiteLean.Highways.SingleRight.Range558.Part055
import TurmiteLean.Highways.SingleRight.Range558.Part056
import TurmiteLean.Highways.SingleRight.Range558.Part057
import TurmiteLean.Highways.SingleRight.Range558.Part058
import TurmiteLean.Highways.SingleRight.Range558.Part059
import TurmiteLean.Highways.SingleRight.Range558.Part060
import TurmiteLean.Highways.SingleRight.Range558.Part061
import TurmiteLean.Highways.SingleRight.Range558.Part062
import TurmiteLean.Highways.SingleRight.Range558.Part063
import TurmiteLean.Highways.SingleRight.Range558.Part064
import TurmiteLean.Highways.SingleRight.Range558.Part065
import TurmiteLean.Highways.SingleRight.Range558.Part066
import TurmiteLean.Highways.SingleRight.Range558.Part067

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_intervals srRange558 srRange558p 68

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine.Interval Range558

private theorem accepted558 {s : Pair} (h : many profile.m (profile.m+profile.width) 53220736 (KernelMachine.Interval.origin 528) = s)
    (ok : profile.accept 528 72 s = true) :
    profile.Summary 528 53220736 ∧
    ∀ j : Nat, j ≤ 4 → Highway (fun i => orbit (word (556+j)) (29963094033+53699196*j+i))
      (56*(556+j+2)-52) (2,2) :=
  ⟨profile.summary 528 72 53220736 (by decide) h ok,
    profile.confirm 528 72 53220736 (by decide) good h ok⟩

theorem certificate558 :
    profile.Summary 528 53220736 ∧
    ∀ j : Nat, j ≤ 4 → Highway (fun i => orbit (word (556+j)) (29963094033+53699196*j+i))
      (56*(556+j+2)-52) (2,2) :=
  accepted558 srRange558 (by decide +kernel)

theorem block558 (j : Nat) (le : j ≤ 4) :
    Highway (fun i => orbit (word (556+j)) (29963094033+53699196*j+i))
      (56*(556+j+2)-52) (2,2) :=
  certificate558.2 j le

theorem range558 (n : Nat) (l : 558 ≤ n) (u : n ≤ 562) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show 558+j-2 = 556+j by omega,show 558+j = 556+j+2 by omega]
  exact ⟨_,_,block558 j (by omega)⟩

end TurmiteLean.Highways.SingleRight.Blank
