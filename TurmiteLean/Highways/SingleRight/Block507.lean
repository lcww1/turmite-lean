import TurmiteLean.Highways.SingleRight.IntervalSummary
import TurmiteLean.Highways.SingleRight.Range507.Profile
import TurmiteLean.Highways.SingleRight.Range507.Part000
import TurmiteLean.Highways.SingleRight.Range507.Part001
import TurmiteLean.Highways.SingleRight.Range507.Part002
import TurmiteLean.Highways.SingleRight.Range507.Part003
import TurmiteLean.Highways.SingleRight.Range507.Part004
import TurmiteLean.Highways.SingleRight.Range507.Part005
import TurmiteLean.Highways.SingleRight.Range507.Part006
import TurmiteLean.Highways.SingleRight.Range507.Part007
import TurmiteLean.Highways.SingleRight.Range507.Part008
import TurmiteLean.Highways.SingleRight.Range507.Part009
import TurmiteLean.Highways.SingleRight.Range507.Part010
import TurmiteLean.Highways.SingleRight.Range507.Part011
import TurmiteLean.Highways.SingleRight.Range507.Part012
import TurmiteLean.Highways.SingleRight.Range507.Part013
import TurmiteLean.Highways.SingleRight.Range507.Part014
import TurmiteLean.Highways.SingleRight.Range507.Part015
import TurmiteLean.Highways.SingleRight.Range507.Part016
import TurmiteLean.Highways.SingleRight.Range507.Part017
import TurmiteLean.Highways.SingleRight.Range507.Part018
import TurmiteLean.Highways.SingleRight.Range507.Part019
import TurmiteLean.Highways.SingleRight.Range507.Part020
import TurmiteLean.Highways.SingleRight.Range507.Part021
import TurmiteLean.Highways.SingleRight.Range507.Part022
import TurmiteLean.Highways.SingleRight.Range507.Part023
import TurmiteLean.Highways.SingleRight.Range507.Part024
import TurmiteLean.Highways.SingleRight.Range507.Part025
import TurmiteLean.Highways.SingleRight.Range507.Part026
import TurmiteLean.Highways.SingleRight.Range507.Part027
import TurmiteLean.Highways.SingleRight.Range507.Part028
import TurmiteLean.Highways.SingleRight.Range507.Part029
import TurmiteLean.Highways.SingleRight.Range507.Part030
import TurmiteLean.Highways.SingleRight.Range507.Part031
import TurmiteLean.Highways.SingleRight.Range507.Part032
import TurmiteLean.Highways.SingleRight.Range507.Part033
import TurmiteLean.Highways.SingleRight.Range507.Part034
import TurmiteLean.Highways.SingleRight.Range507.Part035
import TurmiteLean.Highways.SingleRight.Range507.Part036
import TurmiteLean.Highways.SingleRight.Range507.Part037
import TurmiteLean.Highways.SingleRight.Range507.Part038
import TurmiteLean.Highways.SingleRight.Range507.Part039
import TurmiteLean.Highways.SingleRight.Range507.Part040
import TurmiteLean.Highways.SingleRight.Range507.Part041
import TurmiteLean.Highways.SingleRight.Range507.Part042
import TurmiteLean.Highways.SingleRight.Range507.Part043
import TurmiteLean.Highways.SingleRight.Range507.Part044
import TurmiteLean.Highways.SingleRight.Range507.Part045
import TurmiteLean.Highways.SingleRight.Range507.Part046
import TurmiteLean.Highways.SingleRight.Range507.Part047
import TurmiteLean.Highways.SingleRight.Range507.Part048
import TurmiteLean.Highways.SingleRight.Range507.Part049
import TurmiteLean.Highways.SingleRight.Range507.Part050
import TurmiteLean.Highways.SingleRight.Range507.Part051
import TurmiteLean.Highways.SingleRight.Range507.Part052
import TurmiteLean.Highways.SingleRight.Range507.Part053
import TurmiteLean.Highways.SingleRight.Range507.Part054
import TurmiteLean.Highways.SingleRight.Range507.Part055
import TurmiteLean.Highways.SingleRight.Range507.Part056
import TurmiteLean.Highways.SingleRight.Range507.Part057
import TurmiteLean.Highways.SingleRight.Range507.Part058
import TurmiteLean.Highways.SingleRight.Range507.Part059

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_intervals srRange507 srRange507p 60

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine.Interval Range507

private theorem accepted507 {s : Pair} (h : many profile.m (profile.m+profile.width) 47047040 (KernelMachine.Interval.origin 528) = s)
    (ok : profile.accept 528 192 s = true) :
    profile.Summary 528 47047040 ∧
    ∀ j : Nat, j ≤ 1 → Highway (fun i => orbit (word (505+j)) (24070128856+47477124*j+i))
      (56*(505+j+2)-52) (2,-2) :=
  ⟨profile.summary 528 192 47047040 (by decide) h ok,
    profile.confirm 528 192 47047040 (by decide) good h ok⟩

theorem certificate507 :
    profile.Summary 528 47047040 ∧
    ∀ j : Nat, j ≤ 1 → Highway (fun i => orbit (word (505+j)) (24070128856+47477124*j+i))
      (56*(505+j+2)-52) (2,-2) :=
  accepted507 srRange507 (by decide +kernel)

theorem block507 (j : Nat) (le : j ≤ 1) :
    Highway (fun i => orbit (word (505+j)) (24070128856+47477124*j+i))
      (56*(505+j+2)-52) (2,-2) :=
  certificate507.2 j le

theorem range507 (n : Nat) (l : 507 ≤ n) (u : n ≤ 508) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show 507+j-2 = 505+j by omega,show 507+j = 505+j+2 by omega]
  exact ⟨_,_,block507 j (by omega)⟩

end TurmiteLean.Highways.SingleRight.Blank
