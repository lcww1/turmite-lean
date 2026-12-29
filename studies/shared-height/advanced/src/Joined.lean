import EdgeCredit
import Twelve
/-! Two independent sufficient tests for all-time growth. Neither hypothesis
assumes a next departure or a bound on the time to the next departure. -/
set_option autoImplicit false
set_option maxHeartbeats 600000000
set_option maxRecDepth 65536
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
variable {d p t : ℕ}

theorem now_full (t d : ℕ) (a : 142867 ≤ t) (b : d < 7) : ¬ Gap d 0 t := by
  interval_cases d <;> exact ready a at142867 (by decide +kernel)

theorem windows12 (a : 3 ≤ d) (b : d < 12) (c : p ≤ 1) :
    Gap d p t ↔ rare d p t := by
  by_cases g : d ≤ 6
  · exact exact_windows a g c t
  have e : ¬ Gap d p t := by
    interval_cases p
    · exact safe0 t d (by omega) b
    · exact safe1 t d (by omega) b
  simp [rare,e,show d ≠ 4 by omega,show d ≠ 6 by omega]

theorem six12 (a : 3 ≤ d) (b : d < 12) (c : p ≤ 1) :
    LastCritical d p t ↔ (d=4 ∧ p=0 ∧ t=5340) ∨
      (d=6 ∧ p=1 ∧ (t=46110 ∨ t=46590 ∨ t=51809 ∨ t=56760 ∨ t=59970)) := by
  constructor
  · intro f
    rcases (windows12 a b c).mp f.1.1 with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact Or.inl ⟨rfl,rfl,(decisiveA t).mp f⟩
    · exact Or.inr ⟨rfl,rfl,(decisiveB t).mp f⟩
  rintro (⟨rfl,rfl,g⟩|⟨rfl,rfl,g⟩)
  · exact (decisiveA t).mpr g
  · exact (decisiveB t).mpr g

def LastTest (p : ℕ) :=
  ∀ d ≥ 12, ∀ t > 2561920, AtRisk p d t → LastIncrease p d t → Helps p d t

theorem compressed_remaining (p : ℕ) : Remaining p ↔ LastTest p :=
  ⟨fun f d b => (compressed p d 2561920).mp (f d b),
   fun f d b => (compressed p d 2561920).mpr (f d b)⟩

theorem latest_gives_both_options (h : LastTest 0 ∨ LastTest 1) :
    Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  apply sufficient
  rcases h with e|e
  · exact Or.inl (reduce_more 0 (by decide) ((compressed_remaining 0).mpr e))
  exact Or.inr (reduce_more 1 (by decide) ((compressed_remaining 1).mpr e))

theorem rescuedA (h : RescueTest 0) (d t : ℕ) : Allow 2 d t := by
  by_cases a : t ≤ 2561920
  · exact (both t a d).1
  apply finishA t _ d
  intro j g
  by_cases b : j < 7
  · exact (now_full t j (by omega) b g).elim
  by_cases m : j < 12
  · exact (safe0 t j (by omega) m g).elim
  exact propagate (by omega) (fun s u => initial0 s u j (by omega)) h g

theorem rescuedB (h : RescueTest 1) (d t : ℕ) : Enough d t := by
  apply finishB t _ d
  intro j b g
  by_cases m : j < 12
  · exact (safe1 t j b m g).elim
  exact propagate (by omega) (fun s u => initial1 s u j b) h g

theorem rescue_suffices (h : RescueTest 0 ∨ RescueTest 1) :
    Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  rcases h with a|b
  · exact ⟨((check_exact 0).mp (rescuedA a 0)).1,
      growth_by_allowance 2 fun d t _ => rescuedA a d t⟩
  exact ⟨((check_shift 0).mp (rescuedB b 0)).1,
      growth_by_heights fun d t _ => rescuedB b d t⟩

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
