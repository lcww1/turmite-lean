import Extra2
import FrontierCases
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
theorem beyond8x0 (t : ℕ) (lim : t ≤ 142867) : ¬ Gap 7 0 t := by
  intro h
  by_cases m18134 : t ≤ 18134
  · exact h.1 (enough (a:=0) (by omega) m18134 at0 at18134 (by decide +kernel))
  by_cases m32145 : t ≤ 32145
  · exact h.1 (enough (a:=18135) (by omega) m32145 at18135 at32145 (by decide +kernel))
  by_cases m46092 : t ≤ 46092
  · exact h.2 (enough (a:=32146) (by omega) m46092 at32146 at46092 (by decide +kernel))
  by_cases m66514 : t ≤ 66514
  · exact h.1 (enough (a:=46093) (by omega) m66514 at46093 at66514 (by decide +kernel))
  exact h.1 (enough (a:=66515) (by omega) lim at66515 at142867 (by decide +kernel))

theorem beyond8x1 (t : ℕ) (lim : t ≤ 142867) : ¬ Gap 7 1 t := by
  intro h
  by_cases m45629 : t ≤ 45629
  · exact h.1 (enough (a:=0) (by omega) m45629 at0 at45629 (by decide +kernel))
  by_cases m78347 : t ≤ 78347
  · exact h.2 (enough (a:=45630) (by omega) m78347 at45630 at78347 (by decide +kernel))
  by_cases m123650 : t ≤ 123650
  · exact h.2 (enough (a:=78348) (by omega) m123650 at78348 at123650 (by decide +kernel))
  exact h.1 (enough (a:=123651) (by omega) lim at123651 at142867 (by decide +kernel))

theorem beyond9x0 (t : ℕ) (lim : t ≤ 142867) : ¬ Gap 8 0 t := by
  intro h
  by_cases m45629 : t ≤ 45629
  · exact h.1 (enough (a:=0) (by omega) m45629 at0 at45629 (by decide +kernel))
  by_cases m56750 : t ≤ 56750
  · exact h.1 (enough (a:=45630) (by omega) m56750 at45630 at56750 (by decide +kernel))
  by_cases m79787 : t ≤ 79787
  · exact h.2 (enough (a:=56751) (by omega) m79787 at56751 at79787 (by decide +kernel))
  by_cases m135616 : t ≤ 135616
  · exact h.1 (enough (a:=79788) (by omega) m135616 at79788 at135616 (by decide +kernel))
  exact h.1 (enough (a:=135617) (by omega) lim at135617 at142867 (by decide +kernel))

theorem beyond9x1 (t : ℕ) (lim : t ≤ 142867) : ¬ Gap 8 1 t := by
  intro h
  by_cases m84095 : t ≤ 84095
  · exact h.1 (enough (a:=0) (by omega) m84095 at0 at84095 (by decide +kernel))
  exact h.2 (enough (a:=84096) (by omega) lim at84096 at142867 (by decide +kernel))

theorem beyond10x0 (t : ℕ) (lim : t ≤ 142867) : ¬ Gap 9 0 t := by
  intro h
  by_cases m84095 : t ≤ 84095
  · exact h.1 (enough (a:=0) (by omega) m84095 at0 at84095 (by decide +kernel))
  by_cases m125908 : t ≤ 125908
  · exact h.1 (enough (a:=84096) (by omega) m125908 at84096 at125908 (by decide +kernel))
  exact h.2 (enough (a:=125909) (by omega) lim at125909 at142867 (by decide +kernel))

theorem beyond10x1 (t : ℕ) (lim : t ≤ 142867) : ¬ Gap 9 1 t := by
  intro h
  exact h.1 (enough (a:=0) (by omega) lim at0 at142867 (by decide +kernel))

theorem face_ceiling (i : ℕ) (l : i ≤ 142867) : row i ≤ 11 := by
  have e : (activations 1 10 142867).card = 0 := by
    rw [demand_eq,at142867]
    decide +kernel
  exact (empty_iff _ _).mp e i l

theorem absent {d p t : ℕ} (a : 10 ≤ d) (lim : t ≤ 142867) : ¬ Gap d p t := by
  have m : (activations 1 (d+p) t).card = 0 := by
    apply (empty_iff _ _).mpr
    intro i h
    have := face_ceiling i (h.trans lim)
    omega
  intro h
  apply h.1
  simp [OK,PaidBand,m]

theorem outside0 (t : ℕ) (lim : t ≤ 142867) (d : ℕ) (hd : 7 ≤ d) : ¬ Gap d 0 t := by
  by_cases a : 10 ≤ d
  · exact absent a lim
  interval_cases d
  · exact beyond8x0 t lim
  · exact beyond9x0 t lim
  · exact beyond10x0 t lim

theorem outside1 (t : ℕ) (lim : t ≤ 142867) (d : ℕ) (hd : 7 ≤ d) : ¬ Gap d 1 t := by
  by_cases a : 10 ≤ d
  · exact absent a lim
  interval_cases d
  · exact beyond8x1 t lim
  · exact beyond9x1 t lim
  · exact beyond10x1 t lim

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
