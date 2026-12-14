import TurmiteLean.Highways.SingleRight.IntervalSummary
import TurmiteLean.Highways.SingleRight.Range533.Profile
import TurmiteLean.Highways.SingleRight.Range533.Part000
import TurmiteLean.Highways.SingleRight.Range533.Part001
import TurmiteLean.Highways.SingleRight.Range533.Part002
import TurmiteLean.Highways.SingleRight.Range533.Part003
import TurmiteLean.Highways.SingleRight.Range533.Part004
import TurmiteLean.Highways.SingleRight.Range533.Part005
import TurmiteLean.Highways.SingleRight.Range533.Part006
import TurmiteLean.Highways.SingleRight.Range533.Part007
import TurmiteLean.Highways.SingleRight.Range533.Part008
import TurmiteLean.Highways.SingleRight.Range533.Part009
import TurmiteLean.Highways.SingleRight.Range533.Part010
import TurmiteLean.Highways.SingleRight.Range533.Part011
import TurmiteLean.Highways.SingleRight.Range533.Part012
import TurmiteLean.Highways.SingleRight.Range533.Part013
import TurmiteLean.Highways.SingleRight.Range533.Part014
import TurmiteLean.Highways.SingleRight.Range533.Part015
import TurmiteLean.Highways.SingleRight.Range533.Part016
import TurmiteLean.Highways.SingleRight.Range533.Part017
import TurmiteLean.Highways.SingleRight.Range533.Part018
import TurmiteLean.Highways.SingleRight.Range533.Part019
import TurmiteLean.Highways.SingleRight.Range533.Part020
import TurmiteLean.Highways.SingleRight.Range533.Part021
import TurmiteLean.Highways.SingleRight.Range533.Part022
import TurmiteLean.Highways.SingleRight.Range533.Part023
import TurmiteLean.Highways.SingleRight.Range533.Part024
import TurmiteLean.Highways.SingleRight.Range533.Part025
import TurmiteLean.Highways.SingleRight.Range533.Part026
import TurmiteLean.Highways.SingleRight.Range533.Part027
import TurmiteLean.Highways.SingleRight.Range533.Part028
import TurmiteLean.Highways.SingleRight.Range533.Part029
import TurmiteLean.Highways.SingleRight.Range533.Part030
import TurmiteLean.Highways.SingleRight.Range533.Part031
import TurmiteLean.Highways.SingleRight.Range533.Part032
import TurmiteLean.Highways.SingleRight.Range533.Part033
import TurmiteLean.Highways.SingleRight.Range533.Part034
import TurmiteLean.Highways.SingleRight.Range533.Part035
import TurmiteLean.Highways.SingleRight.Range533.Part036
import TurmiteLean.Highways.SingleRight.Range533.Part037
import TurmiteLean.Highways.SingleRight.Range533.Part038
import TurmiteLean.Highways.SingleRight.Range533.Part039
import TurmiteLean.Highways.SingleRight.Range533.Part040
import TurmiteLean.Highways.SingleRight.Range533.Part041
import TurmiteLean.Highways.SingleRight.Range533.Part042
import TurmiteLean.Highways.SingleRight.Range533.Part043
import TurmiteLean.Highways.SingleRight.Range533.Part044
import TurmiteLean.Highways.SingleRight.Range533.Part045
import TurmiteLean.Highways.SingleRight.Range533.Part046
import TurmiteLean.Highways.SingleRight.Range533.Part047

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_intervals srRange533 srRange533p 48

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine.Interval Range533

private theorem accepted533 {s : Pair} (h : many profile.m (profile.m+profile.width) 37072768 (KernelMachine.Interval.origin 480) = s)
    (ok : profile.accept 480 160 s = true) :
    profile.Summary 480 37072768 ∧
    ∀ j : Nat, j ≤ 2 → Highway (fun i => orbit (word (531+j)) (19948371846+37428240*j+i))
      (56*(531+j+2)-52) (-2,2) :=
  ⟨profile.summary 480 160 37072768 (by decide) h ok,
    profile.confirm 480 160 37072768 (by decide) good h ok⟩

theorem certificate533 :
    profile.Summary 480 37072768 ∧
    ∀ j : Nat, j ≤ 2 → Highway (fun i => orbit (word (531+j)) (19948371846+37428240*j+i))
      (56*(531+j+2)-52) (-2,2) :=
  accepted533 srRange533 (by decide +kernel)

theorem block533 (j : Nat) (le : j ≤ 2) :
    Highway (fun i => orbit (word (531+j)) (19948371846+37428240*j+i))
      (56*(531+j+2)-52) (-2,2) :=
  certificate533.2 j le

theorem range533 (n : Nat) (l : 533 ≤ n) (u : n ≤ 535) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show 533+j-2 = 531+j by omega,show 533+j = 531+j+2 by omega]
  exact ⟨_,_,block533 j (by omega)⟩

end TurmiteLean.Highways.SingleRight.Blank
