import TurmiteLean.Highways.PlateauSixLap.Row

/-!
# S6 and the eight-lap bound

For the full blank LLRR relation `BlankReturnDataEq u v` at odd returns u < v: separation six is excluded
(`six_lap_exclusion`, the row-zero argument of `Row`), and with `gap_six` and parity the separation is at least
eight (`gap_eight`). A lower bound only; nothing is said here about separation eight.
-/

namespace TurmiteLean.Highways.PlateauSixLap
open TurmiteLean.Parity PlateauFirstContact PlateauSeparation

theorem six_lap_exclusion (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h6 : v = u + 6) : ¬ BlankReturnDataEq u v :=
  fun h => six_lap_false ⟨hu, hv, huv, h6, h⟩

theorem gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) : u + 8 ≤ v := by
  have g := gap_six u v hu hv huv h
  by_cases e : v = u + 6
  · exact absurd h (six_lap_exclusion u v hu hv huv e)
  · omega

end TurmiteLean.Highways.PlateauSixLap
