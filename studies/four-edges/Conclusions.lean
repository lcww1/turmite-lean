import Sound

/-! Conditional consequences of the blank-start executable's exact acceptance test. -/
namespace TurmiteLean.Highways.Islands.Edge.Direct
open Memory

/-- No positive period translates the eventual head path. First returns can be
arbitrarily late, long and wide together and end on a nonzero read. -/
theorem no_highway (ok : test bytes = true) :
    ¬ Highway rule blank ∧ Excursions.DeepRead rule blank :=
  excluded (sound ok).1

/-- Every fixed finite list of cells is eventually left behind. -/
theorem permanent_departure (ok : test bytes = true) (xs : List Cell) :
    ∃ N, ∀ t, N ≤ t → Z t ∉ xs := off_islands (sound ok).1 xs

end TurmiteLean.Highways.Islands.Edge.Direct
