import Saturation
/-! Kernel-checked whole-time bands of the literal blank LLRRL walk.
All dates count completed physical moves. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset
open scoped Classical

theorem slab {p q d a b t : ℕ} {bonus : ℕ → ℕ} (lo : a ≤ t) (hi : t ≤ b)
    (h : q * ((thirds (d+p) b).image outer).card ≤ (trips 3 d a).card + bonus d) :
    PaidBand p q 3 d t bonus := by
  rw [face_count] at h
  have sub : activations 3 (d+p) t ⊆ leaders (d+p) b :=
    fun z m => leaders_mono _ hi (mem_sdiff.mp m).1
  exact (Nat.mul_le_mul_left q (card_le_card sub)).trans (h.trans
    (Nat.add_le_add_right (card_le_card (trips_mono 3 d lo)) _))

theorem inner0 : 1 * ((thirds (0+0) 73).image outer).card ≤ (trips 3 0 0).card + grant 0 := by
  decide +kernel

theorem inner74 : 1 * ((thirds (0+0) 262).image outer).card ≤ (trips 3 0 74).card + grant 0 := by
  decide +kernel

theorem inner263 : 1 * ((thirds (0+0) 462).image outer).card ≤ (trips 3 0 263).card + grant 0 := by
  decide +kernel

theorem inner463 : Limit 0 1 0 ≤ (trips 3 0 463).card + grant 0 := by
  decide +kernel

theorem inner_all (t : ℕ) : PaidBand 0 1 3 0 t grant := by
  by_cases h3 : 463 ≤ t
  · exact forever (p:=0) (q:=1) (d:=0) (bonus:=grant) (s:=463) h3 inner463
  by_cases h2 : 263 ≤ t
  · exact slab (p:=0) (q:=1) (d:=0) (bonus:=grant) (a:=263) (b:=462) h2 (by omega) inner263
  by_cases h1 : 74 ≤ t
  · exact slab (p:=0) (q:=1) (d:=0) (bonus:=grant) (a:=74) (b:=262) h1 (by omega) inner74
  exact slab (p:=0) (q:=1) (d:=0) (bonus:=grant) (a:=0) (b:=73) (Nat.zero_le _) (by omega) inner0

end TurmiteLean.Highways.PhaseOne.Returns.Home
