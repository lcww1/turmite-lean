import TurmiteLean.Highways.SingleRight.IntervalSummary
import TurmiteLean.Highways.SingleRight.Range293.Profile
import TurmiteLean.Highways.SingleRight.Range293.Part000
import TurmiteLean.Highways.SingleRight.Range293.Part001
import TurmiteLean.Highways.SingleRight.Range293.Part002
import TurmiteLean.Highways.SingleRight.Range293.Part003
import TurmiteLean.Highways.SingleRight.Range293.Part004
import TurmiteLean.Highways.SingleRight.Range293.Part005
import TurmiteLean.Highways.SingleRight.Range293.Part006
import TurmiteLean.Highways.SingleRight.Range293.Part007
import TurmiteLean.Highways.SingleRight.Range293.Part008
import TurmiteLean.Highways.SingleRight.Range293.Part009

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_intervals srRange293 srRange293p 10

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine.Interval Range293

private theorem accepted293 {s : Pair} (h : many profile.m (profile.m+profile.width) 7820416 (KernelMachine.Interval.origin 256) = s)
    (ok : profile.accept 256 16 s = true) :
    profile.Summary 256 7820416 ∧
    ∀ j : Nat, j ≤ 1 → Highway (fun i => orbit (word (291+j)) (2328805957+7949168*j+i))
      (56*(291+j+2)-52) (2,2) :=
  ⟨profile.summary 256 16 7820416 (by decide) h ok,
    profile.confirm 256 16 7820416 (by decide) good h ok⟩

theorem certificate293 :
    profile.Summary 256 7820416 ∧
    ∀ j : Nat, j ≤ 1 → Highway (fun i => orbit (word (291+j)) (2328805957+7949168*j+i))
      (56*(291+j+2)-52) (2,2) :=
  accepted293 srRange293 (by decide +kernel)

theorem block293 (j : Nat) (le : j ≤ 1) :
    Highway (fun i => orbit (word (291+j)) (2328805957+7949168*j+i))
      (56*(291+j+2)-52) (2,2) :=
  certificate293.2 j le

theorem range293 (n : Nat) (l : 293 ≤ n) (u : n ≤ 294) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show 293+j-2 = 291+j by omega,show 293+j = 291+j+2 by omega]
  exact ⟨_,_,block293 j (by omega)⟩

end TurmiteLean.Highways.SingleRight.Blank
