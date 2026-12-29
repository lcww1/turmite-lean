import Fast
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Offset
open Ant Window Finset
open scoped Classical

theorem simplified {u a : ℕ}
    (h : u + (Fast.run a).c3 / 2 + 1 ≤ Fast.starts a) :
    u ≤ (trips 3 0 a).card + 0 := by
  apply home_source
  rw [Fast.starts_eq,(Fast.count a).2.1]
  exact h

theorem narrow {u a : ℕ} (h : 2 * Fast.owners 1 a ≤ u) :
    2 * ownersIn (0+1) a ≤ u := by
  rw [Fast.owners_eq]
  exact h

theorem budget0 : 0 ≤ (trips 3 0 0).card + 0 := by
  omega

theorem cap262 : 2 * ownersIn (0+1) 262 ≤ 0 := by
  apply narrow (a:=262)
  decide +kernel

theorem budget263 : 24 ≤ (trips 3 0 263).card + 0 := by
  apply simplified (a:=263)
  decide +kernel

theorem cap532 : 2 * ownersIn (0+1) 532 ≤ 24 := by
  apply narrow (a:=532)
  decide +kernel

theorem budget533 : 36 ≤ (trips 3 0 533).card + 0 := by
  apply simplified (a:=533)
  decide +kernel

theorem cap1150 : 2 * ownersIn (0+1) 1150 ≤ 36 := by
  apply narrow (a:=1150)
  decide +kernel

theorem budget1151 : 68 ≤ (trips 3 0 1151).card + 0 := by
  apply simplified (a:=1151)
  decide +kernel

end TurmiteLean.Highways.PhaseOne.Returns.Home.Offset
