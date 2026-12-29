import ShortBands
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 150000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Fast
open Ant Window Finset
open scoped Classical

theorem shortfall {t d w p q : ℕ} {bonus : ℕ → ℕ}
    (h : (supplied d t).card + bonus d <
      q * visibleBand w (d+p) t + (supplied (d+w) t).card) :
    ¬ PaidBand p q w d t bonus := by
  have u := split_supply w d t
  rw [supplied_eq,supplied_eq] at u
  unfold PaidBand
  rw [real_band]
  omega

theorem two_exact_fails : ¬ PaidBand 0 1 2 2 1634 grant := by
  apply shortfall (p:=0) (q:=1) (d:=2) (w:=2) (t:=1634) (bonus:=grant)
  decide +kernel

theorem two_shift_fails : ¬ PaidBand 1 2 2 1 1517 (fun _ => 0) := by
  apply shortfall (p:=1) (q:=2) (d:=1) (w:=2) (t:=1517) (bonus:=fun _ => 0)
  decide +kernel

end TurmiteLean.Highways.PhaseOne.Returns.Home.Fast
