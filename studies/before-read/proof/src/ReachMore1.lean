import Knot017
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
namespace ReachMore1
theorem checked15x0 (t : ℕ) : ¬ Gap 14 0 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix0 t l 14 (by decide)
  exact ready (a:=12405772) (by omega) at12405772 (by decide +kernel)

theorem checked15x1 (t : ℕ) : ¬ Gap 14 1 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix1 t l 14 (by decide)
  by_cases b16836335 : t ≤ 16836335
  · exact fun g => g.1 (enough (a:=12405772) (by omega) b16836335 at12405772 at16836335 (by decide +kernel))
  exact ready (a:=16836336) (by omega) at16836336 (by decide +kernel)

theorem checked16x0 (t : ℕ) : ¬ Gap 15 0 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix0 t l 15 (by decide)
  by_cases b17107671 : t ≤ 17107671
  · exact fun g => g.1 (enough (a:=12405772) (by omega) b17107671 at12405772 at17107671 (by decide +kernel))
  exact ready (a:=17107672) (by omega) at17107672 (by decide +kernel)

theorem checked16x1 (t : ℕ) (stop : t ≤ 17109000) : ¬ Gap 15 1 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix1 t l 15 (by decide)
  exact fun g => g.2 (enough (a:=12405772) (by omega) stop at12405772 at17109000 (by decide +kernel))

theorem checked17x0 (t : ℕ) (stop : t ≤ 17109000) : ¬ Gap 16 0 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix0 t l 16 (by decide)
  exact fun g => g.1 (enough (a:=12405772) (by omega) stop at12405772 at17109000 (by decide +kernel))

theorem checked17x1 (t : ℕ) (stop : t ≤ 17109000) : ¬ Gap 16 1 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix1 t l 16 (by decide)
  exact fun g => g.2 (enough (a:=12405772) (by omega) stop at12405772 at17109000 (by decide +kernel))

theorem checked18x0 (t : ℕ) (stop : t ≤ 17109000) : ¬ Gap 17 0 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix0 t l 17 (by decide)
  exact fun g => g.1 (enough (a:=12405772) (by omega) stop at12405772 at17109000 (by decide +kernel))

theorem checked18x1 (t : ℕ) (stop : t ≤ 17109000) : ¬ Gap 17 1 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix1 t l 17 (by decide)
  exact fun g => g.1 (enough (a:=12405772) (by omega) stop at12405772 at17109000 (by decide +kernel))

theorem checked19x0 (t : ℕ) (stop : t ≤ 17109000) : ¬ Gap 18 0 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix0 t l 18 (by decide)
  exact fun g => g.1 (enough (a:=12405772) (by omega) stop at12405772 at17109000 (by decide +kernel))

theorem checked19x1 (t : ℕ) (stop : t ≤ 17109000) : ¬ Gap 18 1 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix1 t l 18 (by decide)
  exact fun g => g.1 (enough (a:=12405772) (by omega) stop at12405772 at17109000 (by decide +kernel))

theorem checked20x0 (t : ℕ) (stop : t ≤ 17109000) : ¬ Gap 19 0 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix0 t l 19 (by decide)
  exact fun g => g.1 (enough (a:=12405772) (by omega) stop at12405772 at17109000 (by decide +kernel))

theorem checked20x1 (t : ℕ) (stop : t ≤ 17109000) : ¬ Gap 19 1 t := by
  by_cases l : t ≤ 12405772
  · exact Extent3.prefix1 t l 19 (by decide)
  exact fun g => g.1 (enough (a:=12405772) (by omega) stop at12405772 at17109000 (by decide +kernel))


theorem ceiling (i : ℕ) (l : i ≤ 17109000) : row i ≤ 21 := by
  have e : (activations 1 20 17109000).card = 0 := by
    rw [demand_eq,at17109000]
    decide +kernel
  exact (empty_iff _ _).mp e i l

theorem far {d p t : ℕ} (a : 20 ≤ d) (lim : t ≤ 17109000) : ¬ Gap d p t := by
  have m : (activations 1 (d+p) t).card = 0 := by
    apply (empty_iff _ _).mpr
    intro i h
    have := ceiling i (h.trans lim)
    omega
  intro h
  apply h.1
  simp [OK,PaidBand,m]

theorem safe0ext (t d : ℕ) (lo : 7 ≤ d) (hi : d < 16) : ¬ Gap d 0 t := by
  by_cases b : d < 14
  · exact Extent3.safe0ext t d lo (by omega)
  interval_cases d
  · exact checked15x0 t
  · exact checked16x0 t

theorem prefix0 (t : ℕ) (h : t ≤ 17109000) (d : ℕ) (lo : 7 ≤ d) : ¬ Gap d 0 t := by
  by_cases b : d < 16
  · exact safe0ext t d lo b
  by_cases c : 20 ≤ d
  · exact far c h
  interval_cases d
  · exact checked17x0 t h
  · exact checked18x0 t h
  · exact checked19x0 t h
  · exact checked20x0 t h

def Need0 := ∀ d ≥ 16, ∀ t > 17109000, LastCritical d 0 t →
    (trips 3 d t).card < Limit 0 1 d → Payment 0 d t

theorem reduce0 (m : Need0) : RescueTest 0 := by
  intro d g t _ v x
  by_cases b : d < 16
  · exact (safe0ext t d (by omega) b v.1.1).elim
  by_cases h : t ≤ 17109000
  · exact (prefix0 t h d (by omega) v.1.1).elim
  exact m d (by omega) t (by omega) v x
theorem safe1ext (t d : ℕ) (lo : 7 ≤ d) (hi : d < 15) : ¬ Gap d 1 t := by
  by_cases b : d < 14
  · exact Extent3.safe1ext t d lo (by omega)
  interval_cases d
  · exact checked15x1 t

theorem prefix1 (t : ℕ) (h : t ≤ 17109000) (d : ℕ) (lo : 7 ≤ d) : ¬ Gap d 1 t := by
  by_cases b : d < 15
  · exact safe1ext t d lo b
  by_cases c : 20 ≤ d
  · exact far c h
  interval_cases d
  · exact checked16x1 t h
  · exact checked17x1 t h
  · exact checked18x1 t h
  · exact checked19x1 t h
  · exact checked20x1 t h

def Need1 := ∀ d ≥ 15, ∀ t > 17109000, LastCritical d 1 t →
    (trips 3 d t).card < Limit 1 2 d → Payment 1 d t

theorem reduce1 (m : Need1) : RescueTest 1 := by
  intro d g t _ v x
  by_cases b : d < 15
  · exact (safe1ext t d (by omega) b v.1.1).elim
  by_cases h : t ≤ 17109000
  · exact (prefix1 t h d (by omega) v.1.1).elim
  exact m d (by omega) t (by omega) v x

theorem every_height (t : ℕ) (h : t ≤ 17109000) (d : ℕ) : Allow 2 d t ∧ Enough d t :=
  ⟨atA t (prefix0 t h) d,atB t (prefix1 t h) d⟩

theorem conditionalA (m : Need0) (d t : ℕ) : Allow 2 d t := rescuedA (reduce0 m) d t
theorem conditionalB (m : Need1) (d t : ℕ) : Enough d t := rescuedB (reduce1 m) d t
end ReachMore1
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
