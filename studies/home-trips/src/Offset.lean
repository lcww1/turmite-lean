import LateOffset
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Offset
open Ant Window Finset
open scoped Classical

theorem completed {s t : ℕ} (st : s ≤ t) (h : 96 ≤ (trips 3 0 s).card + 0) :
    PaidBand 1 2 3 0 t (fun _ => 0) :=
  forever (p:=1) (q:=2) (d:=0) (bonus:=fun _ => 0) st h

theorem segment {a b t u : ℕ} (lo : a ≤ t) (hi : t ≤ b)
    (src : u ≤ (trips 3 0 a).card + 0)
    (dst : 2 * ownersIn (0+1) b ≤ u) :
    PaidBand 1 2 3 0 t (fun _ => 0) :=
  portion (p:=1) (q:=2) (d:=0) (bonus:=fun _ => 0) lo hi src dst

theorem always (t : ℕ) : PaidBand 1 2 3 0 t (fun _ => 0) := by
  by_cases h5 : 2059 ≤ t
  · exact completed (s:=2059) h5 budget2059
  by_cases h4 : 1628 ≤ t
  · exact segment (a:=1628) (b:=2058) (u:=72) h4 (by omega) budget1628 cap2058
  by_cases h3 : 1151 ≤ t
  · exact segment (a:=1151) (b:=1627) (u:=68) h3 (by omega) budget1151 cap1627
  by_cases h2 : 533 ≤ t
  · exact segment (a:=533) (b:=1150) (u:=36) h2 (by omega) budget533 cap1150
  by_cases h1 : 263 ≤ t
  · exact segment (a:=263) (b:=532) (u:=24) h1 (by omega) budget263 cap532
  exact segment (a:=0) (b:=262) (u:=0) (Nat.zero_le _) (by omega) budget0 cap262
end TurmiteLean.Highways.PhaseOne.Returns.Home.Offset
