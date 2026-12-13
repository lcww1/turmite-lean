import TurmiteLean.Highways.SingleRight.IntervalObserve
import TurmiteLean.Highways.SingleRight.Replay.I250P0
import TurmiteLean.Highways.SingleRight.Replay.I250P1
import TurmiteLean.Highways.SingleRight.Replay.I250P2
import TurmiteLean.Highways.SingleRight.Replay.I250P3
import TurmiteLean.Highways.SingleRight.Replay.I250P4

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine.Interval

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem block250 (j : Nat) (le : j ≤ 22) :
    Highway (fun i => orbit (word (248+j)) (876211556+3505556*j+i))
      (56*(250+j)-52) (2,-2) := by
  have joined := chain (chain srI250part0 srI250part1)
    (chain srI250part2 (chain srI250part3 srI250part4))
  exact Block250.confirm joined (by decide +kernel) j le

theorem interval (n : Nat) (lo : 250 ≤ n) (hi : n ≤ 272) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [show 250+j-2 = 248+j by omega]
  exact ⟨_,_,block250 j (by omega)⟩

end TurmiteLean.Highways.SingleRight.Blank
