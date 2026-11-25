import TurmiteLean.Highways.TourStarts

/-!
Reduced copy of the M5 source file
`/Volumes/TurmiteData/Research/LLRR-growth-strategies-20261121/clock/Clock.lean`,
SHA-256 `dca83194df76a10bb8df90aacd2ef727a69e3c7dd6b6aa62742753e222896506`.

reduced copy: the declarations below are verbatim; omitted declarations are listed in the integration manifest.

Import line: the source imports `DebtGrowth`; this module imports `TurmiteLean.Highways.TourStarts`,
which provides the namespace opened here as `Footprint`. The source's module docstring, its later
`open DebtGrowth (partitionDebt cost excess)` command and the `#print axioms` lines of omitted
theorems are not reproduced.
-/
namespace TurmiteLean.Highways.PrefixClock
open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Footprint
open FourLeftFourRight (word)

noncomputable abbrev Z (n : Nat) := zeroWork 1 n

/-- Every single discovery increment uses at least one step outside its
complete zero-gain tours. -/
theorem discoveries_plus_zero (n : Nat) : Z n+n≤H4 (n+1) := by
  induction n with
  | zero => simp [Z,zeroWork]
  | succ n ih =>
    have a := (bracket (H4 (n+1))).2
    have b := (bracket (H4 (n+1+1))).1
    have rise := rank_rises (n+1) (by omega)
    change zeroWork 1 n+n≤H4 (n+1) at ih
    change zeroWork 1 (n+1)+(n+1)≤H4 (n+1+1)
    rw [zeroWork,Nat.add_comm 1 n,zeroGap]
    omega

end TurmiteLean.Highways.PrefixClock
