import Cord011
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
namespace Extent1
theorem checked13x0 (t : ℕ) : ¬ Gap 12 0 t := by
  by_cases l : t ≤ 2561920
  · exact initial0 t l 12 (by decide)
  exact ready (a:=2561920) (by omega) at2561920 (by decide +kernel)

theorem checked13x1 (t : ℕ) : ¬ Gap 12 1 t := by
  by_cases l : t ≤ 2561920
  · exact initial1 t l 12 (by decide)
  by_cases b3373090 : t ≤ 3373090
  · exact fun g => g.2 (enough (a:=2561920) (by omega) b3373090 at2561920 at3373090 (by decide +kernel))
  by_cases b5013455 : t ≤ 5013455
  · exact fun g => g.1 (enough (a:=3373091) (by omega) b5013455 at3373091 at5013455 (by decide +kernel))
  exact ready (a:=5013456) (by omega) at5013456 (by decide +kernel)

theorem checked14x0 (t : ℕ) : ¬ Gap 13 0 t := by
  by_cases l : t ≤ 2561920
  · exact initial0 t l 13 (by decide)
  by_cases b3802425 : t ≤ 3802425
  · exact fun g => g.1 (enough (a:=2561920) (by omega) b3802425 at2561920 at3802425 (by decide +kernel))
  exact ready (a:=3802426) (by omega) at3802426 (by decide +kernel)

theorem checked14x1 (t : ℕ) (stop : t ≤ 5013456) : ¬ Gap 13 1 t := by
  by_cases l : t ≤ 2561920
  · exact initial1 t l 13 (by decide)
  by_cases b4924847 : t ≤ 4924847
  · exact fun g => g.2 (enough (a:=2561920) (by omega) b4924847 at2561920 at4924847 (by decide +kernel))
  exact fun g => g.1 (enough (a:=4924848) (by omega) stop at4924848 at5013456 (by decide +kernel))

theorem checked15x0 (t : ℕ) (stop : t ≤ 5013456) : ¬ Gap 14 0 t := by
  by_cases l : t ≤ 2561920
  · exact initial0 t l 14 (by decide)
  by_cases b3369670 : t ≤ 3369670
  · exact fun g => g.1 (enough (a:=2561920) (by omega) b3369670 at2561920 at3369670 (by decide +kernel))
  by_cases b4924865 : t ≤ 4924865
  · exact fun g => g.2 (enough (a:=3369671) (by omega) b4924865 at3369671 at4924865 (by decide +kernel))
  exact fun g => g.1 (enough (a:=4924866) (by omega) stop at4924866 at5013456 (by decide +kernel))

theorem checked15x1 (t : ℕ) (stop : t ≤ 5013456) : ¬ Gap 14 1 t := by
  by_cases l : t ≤ 2561920
  · exact initial1 t l 14 (by decide)
  exact fun g => g.1 (enough (a:=2561920) (by omega) stop at2561920 at5013456 (by decide +kernel))

theorem checked16x0 (t : ℕ) (stop : t ≤ 5013456) : ¬ Gap 15 0 t := by
  by_cases l : t ≤ 2561920
  · exact initial0 t l 15 (by decide)
  by_cases b4924860 : t ≤ 4924860
  · exact fun g => g.1 (enough (a:=2561920) (by omega) b4924860 at2561920 at4924860 (by decide +kernel))
  exact fun g => g.1 (enough (a:=4924861) (by omega) stop at4924861 at5013456 (by decide +kernel))

theorem checked16x1 (t : ℕ) (stop : t ≤ 5013456) : ¬ Gap 15 1 t := by
  by_cases l : t ≤ 2561920
  · exact initial1 t l 15 (by decide)
  exact fun g => g.1 (enough (a:=2561920) (by omega) stop at2561920 at5013456 (by decide +kernel))

theorem checked17x0 (t : ℕ) (stop : t ≤ 5013456) : ¬ Gap 16 0 t := by
  by_cases l : t ≤ 2561920
  · exact initial0 t l 16 (by decide)
  exact fun g => g.1 (enough (a:=2561920) (by omega) stop at2561920 at5013456 (by decide +kernel))

theorem checked17x1 (t : ℕ) (stop : t ≤ 5013456) : ¬ Gap 16 1 t := by
  by_cases l : t ≤ 2561920
  · exact initial1 t l 16 (by decide)
  exact fun g => g.1 (enough (a:=2561920) (by omega) stop at2561920 at5013456 (by decide +kernel))


theorem ceiling (i : ℕ) (l : i ≤ 5013456) : row i ≤ 18 := by
  have e : (activations 1 17 5013456).card = 0 := by
    rw [demand_eq,at5013456]
    decide +kernel
  exact (empty_iff _ _).mp e i l

theorem far {d p t : ℕ} (a : 17 ≤ d) (lim : t ≤ 5013456) : ¬ Gap d p t := by
  have m : (activations 1 (d+p) t).card = 0 := by
    apply (empty_iff _ _).mpr
    intro i h
    have := ceiling i (h.trans lim)
    omega
  intro h
  apply h.1
  simp [OK,PaidBand,m]

theorem safe0ext (t d : ℕ) (lo : 7 ≤ d) (hi : d < 14) : ¬ Gap d 0 t := by
  by_cases b : d < 12
  · exact safe0 t d lo b
  interval_cases d
  · exact checked13x0 t
  · exact checked14x0 t

theorem prefix0 (t : ℕ) (h : t ≤ 5013456) (d : ℕ) (lo : 7 ≤ d) : ¬ Gap d 0 t := by
  by_cases b : d < 14
  · exact safe0ext t d lo b
  by_cases c : 17 ≤ d
  · exact far c h
  interval_cases d
  · exact checked15x0 t h
  · exact checked16x0 t h
  · exact checked17x0 t h

def Need0 := ∀ d ≥ 14, ∀ t > 5013456, LastCritical d 0 t →
    (trips 3 d t).card < Limit 0 1 d → Payment 0 d t

theorem reduce0 (m : Need0) : RescueTest 0 := by
  intro d g t _ v x
  by_cases b : d < 14
  · exact (safe0ext t d (by omega) b v.1.1).elim
  by_cases h : t ≤ 5013456
  · exact (prefix0 t h d (by omega) v.1.1).elim
  exact m d (by omega) t (by omega) v x
theorem safe1ext (t d : ℕ) (lo : 7 ≤ d) (hi : d < 13) : ¬ Gap d 1 t := by
  by_cases b : d < 12
  · exact safe1 t d lo b
  interval_cases d
  · exact checked13x1 t

theorem prefix1 (t : ℕ) (h : t ≤ 5013456) (d : ℕ) (lo : 7 ≤ d) : ¬ Gap d 1 t := by
  by_cases b : d < 13
  · exact safe1ext t d lo b
  by_cases c : 17 ≤ d
  · exact far c h
  interval_cases d
  · exact checked14x1 t h
  · exact checked15x1 t h
  · exact checked16x1 t h
  · exact checked17x1 t h

def Need1 := ∀ d ≥ 13, ∀ t > 5013456, LastCritical d 1 t →
    (trips 3 d t).card < Limit 1 2 d → Payment 1 d t

theorem reduce1 (m : Need1) : RescueTest 1 := by
  intro d g t _ v x
  by_cases b : d < 13
  · exact (safe1ext t d (by omega) b v.1.1).elim
  by_cases h : t ≤ 5013456
  · exact (prefix1 t h d (by omega) v.1.1).elim
  exact m d (by omega) t (by omega) v x

theorem every_height (t : ℕ) (h : t ≤ 5013456) (d : ℕ) : Allow 2 d t ∧ Enough d t :=
  ⟨atA t (prefix0 t h) d,atB t (prefix1 t h) d⟩

theorem conditionalA (m : Need0) (d t : ℕ) : Allow 2 d t := rescuedA (reduce0 m) d t
theorem conditionalB (m : Need1) (d t : ℕ) : Enough d t := rescuedB (reduce1 m) d t
end Extent1
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
