import Corner.Linear
namespace TurmiteLean.EvenDilation.Corner
open TurmiteLean.Highways
set_option maxHeartbeats 2000000


def other : Word := ⟨[.right,.left,.left], by decide⟩

def flagCount (w : Word) : Nat :=
  let idx := List.range (2*w.turns.length)
  (idx.flatMap fun i => idx.flatMap fun j => allFlags.filter fun f =>
    decide (legal (letter w (i/2)) (letter w (j/2)) i j f)).length

theorem candidateCounts : flagCount seed = 57 ∧ flagCount short = 29 ∧ flagCount other = 72 :=
  by decide +kernel

/-- For this longer case only the upper bound is included in the formal result. -/
theorem atMost284 :
    ∃ zs : List Row, zs.Nodup ∧ counts zs = (100,64,56,64,284) ∧
      (∀ z, Appears (dilate other 4 (by decide)) z → z ∈ zs) := by
  refine ⟨support other 2,dedup_ok _,by decide +kernel,?_⟩
  rintro z ⟨t,h⟩
  exact (dedup_mem _ _).mpr (upper other 2 (by decide) t z h)

end TurmiteLean.EvenDilation.Corner

