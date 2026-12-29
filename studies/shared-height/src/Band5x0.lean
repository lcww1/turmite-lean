import Step007
import Intervals
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
theorem span5x0 (t : ℕ) : WindowOK 4 0 t (5336 ≤ t ∧ t ≤ 5539) := by
  by_cases m2756 : t ≤ 2756
  · exact ordinary (a:=0) (by omega) m2756 at0 at2756 (by omega) (by decide +kernel)
  by_cases m4715 : t ≤ 4715
  · exact ordinary (a:=2757) (by omega) m4715 at2757 at4715 (by omega) (by decide +kernel)
  by_cases m5327 : t ≤ 5327
  · exact ordinary (a:=4716) (by omega) m5327 at4716 at5327 (by omega) (by decide +kernel)
  by_cases m5335 : t ≤ 5335
  · exact ordinary (a:=5328) (by omega) m5335 at5328 at5335 (by omega) (by decide +kernel)
  by_cases m5359 : t ≤ 5359
  · exact short (a:=5336) (by omega) m5359 at5336 at5359 (by omega) (by decide +kernel)
  by_cases m5539 : t ≤ 5539
  · exact short (a:=5360) (by omega) m5539 at5360 at5539 (by omega) (by decide +kernel)
  by_cases m5782 : t ≤ 5782
  · exact ordinary (a:=5540) (by omega) m5782 at5540 at5782 (by omega) (by decide +kernel)
  by_cases m5867 : t ≤ 5867
  · exact ordinary (a:=5783) (by omega) m5867 at5783 at5867 (by omega) (by decide +kernel)
  by_cases m8352 : t ≤ 8352
  · exact ordinary (a:=5868) (by omega) m8352 at5868 at8352 (by omega) (by decide +kernel)
  by_cases m10177 : t ≤ 10177
  · exact ordinary (a:=8353) (by omega) m10177 at8353 at10177 (by omega) (by decide +kernel)
  by_cases m14127 : t ≤ 14127
  · exact ordinary (a:=10178) (by omega) m14127 at10178 at14127 (by omega) (by decide +kernel)
  by_cases m15802 : t ≤ 15802
  · exact ordinary (a:=14128) (by omega) m15802 at14128 at15802 (by omega) (by decide +kernel)
  exact finalSpan (a:=15803) (by omega) at15803 (by omega) (by decide +kernel)

theorem case5336 : critical 4 0 5336 ∧
    summary 4 0 5336 = ⟨327, 15, 18, 18, 12, 17, 19⟩ := by
  refine ⟨⟨(span5x0 5336).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=5336) at5335 at5336 (by decide +kernel)
  · rw [inspect_eq at5336]; decide +kernel

theorem case5340 : critical 4 0 5340 ∧
    summary 4 0 5340 = ⟨327, 16, 19, 19, 12, 17, 19⟩ := by
  refine ⟨⟨(span5x0 5340).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=5340) at5339 at5340 (by decide +kernel)
  · rw [inspect_eq at5340]; decide +kernel

theorem events5x0 (t : ℕ) : critical 4 0 t ↔ t = 5336 ∨ t = 5340 := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨x,y⟩ := (span5x0 t).2.1.mp g
    by_cases e0 : t = 5336
    · exact Or.inl e0
    by_cases b0 : t ≤ 5339
    · exact (flat (d:=4) (p:=0) (a:=5336) (by omega) b0 at5336 at5339 (by decide +kernel) h).elim
    by_cases e1 : t = 5340
    · exact Or.inr (e1)
    exact (flat (d:=4) (p:=0) (a:=5340) (by omega) y at5340 at5539 (by decide +kernel) h).elim
  · rintro (rfl|rfl)
    · exact case5336.1
    · exact case5340.1

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
