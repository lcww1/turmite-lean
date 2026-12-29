import TwoFail
/-! At the fifth starting height even choosing between widths one and two
can fail. Three works here with exact equality. -/
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 900000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Fast
open Ant Window Finset
open scoped Classical

theorem fifth_counts :
    (activations 1 4 5340).card = 16 ∧ (trips 1 4 5340).card = 12 ∧
    (activations 2 4 5340).card = 19 ∧ (trips 2 4 5340).card = 17 ∧
    (activations 3 4 5340).card = 19 ∧ (trips 3 4 5340).card = 19 := by
  simp only [real_band,real_trips]
  decide +kernel

theorem fifth_minimum (w : ℕ) (a : 0 < w) (b : w ≤ 3) :
    PaidBand 0 1 w 4 5340 (fun _ => 0) ↔ w = 3 := by
  have h := fifth_counts
  unfold PaidBand
  simp only [Nat.add_zero,Nat.one_mul]
  interval_cases w <;> omega

theorem offset_minimum (w : ℕ) (a : 0 < w) (b : w ≤ 3) :
    PaidBand 1 2 w 1 1634 (fun _ => 0) ↔ w = 3 := by
  have h : (trips 1 1 1634).card + 1 = 2 * (activations 1 2 1634).card ∧
      (trips 2 1 1634).card + 5 = 2 * (activations 2 2 1634).card ∧
      (trips 3 1 1634).card = 2 * (activations 3 2 1634).card + 6 := by
    simp only [real_band,real_trips]
    decide +kernel
  unfold PaidBand
  simp only [Nat.add_zero,show 1+1=2 by rfl]
  interval_cases w <;> omega

end TurmiteLean.Highways.PhaseOne.Returns.Home.Fast
