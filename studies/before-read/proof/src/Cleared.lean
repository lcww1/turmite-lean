import FirstShell
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical

namespace FirstShell

def Cleared (d : ℕ) := ∀ t, OpensAt (d+4) t → 4*(d+4+2) ≤ fees d t

theorem certify_open {a d : ℕ} {s : Book} (e : book a = s)
    (x : demand s 1 (d+4) = 0 ∧ 4*(d+4+2) ≤ supply s 1 d) : Cleared d := by
  intro t h
  rw [← e, ← demand_eq, ← supply_eq] at x
  have u : a ≤ t := by
    by_contra! j
    have k := card_le_card (activations_mono 1 (d+4) j.le)
    have := h.1
    omega
  exact x.2.trans (card_le_card (trips_mono 1 d u))

theorem seal6 : Cleared 0 := certify_open at2756 (by decide +kernel)
theorem seal7 : Cleared 1 := certify_open at4710 (by decide +kernel)
theorem seal8 : Cleared 2 := certify_open at9684 (by decide +kernel)
theorem seal9 : Cleared 3 := certify_open at18134 (by decide +kernel)
theorem seal10 : Cleared 4 := certify_open at45151 (by decide +kernel)
theorem seal11 : Cleared 5 := certify_open at83915 (by decide +kernel)
theorem seal12 : Cleared 6 := certify_open at180367 (by decide +kernel)
theorem seal13 : Cleared 7 := certify_open at333070 (by decide +kernel)
theorem seal14 : Cleared 8 := certify_open at605101 (by decide +kernel)
theorem seal15 : Cleared 9 := certify_open at1371248 (by decide +kernel)
theorem seal16 : Cleared 10 := certify_open at2831920 (by decide +kernel)
theorem seal17 : Cleared 11 := certify_open at4924860 (by decide +kernel)
theorem seal18 : Cleared 12 := certify_open at8823912 (by decide +kernel)
theorem cleared18 (i : ℕ) (b : i < 13) : Cleared i := by
  interval_cases i
  · exact seal6
  · exact seal7
  · exact seal8
  · exact seal9
  · exact seal10
  · exact seal11
  · exact seal12
  · exact seal13
  · exact seal14
  · exact seal15
  · exact seal16
  · exact seal17
  · exact seal18

theorem from19 (h : ∀ i ≥ 13, Cleared i) :
    Shifted 4 ∧ Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  apply one_test
  intro d
  by_cases e : d < 13
  · exact cleared18 d e
  exact h d (by omega)
end FirstShell
#print axioms FirstShell.from19
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
