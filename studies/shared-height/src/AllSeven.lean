import Band4x0
import Band4x1
import Band5x0
import Band5x1
import Band6x0
import Band6x1
import Band7x0
import Band7x1
import Prefix
/-! An unconditional prefix, all-time classification of widths at k=4..7,
and a two-height sufficient condition at the remaining heights. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
variable {d p t : ℕ}

def rare (d p t : ℕ) :=
  (d=4 ∧ p=0 ∧ 5336 ≤ t ∧ t ≤ 5539) ∨
  (d=6 ∧ p=1 ∧ 46098 ≤ t ∧ t ≤ 62240)

theorem interior (a : 3 ≤ d) (b : d ≤ 6) (c : p ≤ 1) (t : ℕ) :
    WindowOK d p t (rare d p t) := by
  interval_cases d <;> interval_cases p
  · simpa [rare] using span4x0 t
  · simpa [rare] using span4x1 t
  · simpa [rare] using span5x0 t
  · simpa [rare] using span5x1 t
  · simpa [rare] using span6x0 t
  · simpa [rare] using span6x1 t
  · simpa [rare] using span7x0 t
  · simpa [rare] using span7x1 t

theorem exact_windows (a : 3 ≤ d) (b : d ≤ 6) (c : p ≤ 1) (t : ℕ) :
    Gap d p t ↔ rare d p t := (interior a b c t).2.1

theorem frontier_payment (a : 3 ≤ d) (b : d ≤ 6) (c : p ≤ 1) (g : Gap d p t) :
    (∀ i ≤ t, row i ≤ d+p+3) ∧
    (p+1) * (leaders (d+p) t).card - (trips 2 d t).card ≤ fees (d+2) t ∧
    (p+1) * (leaders (d+p) t).card ≤ (reached d t).card := by
  obtain ⟨m,e,u⟩ := interior a b c t
  have h := u (e.mp g)
  exact ⟨(frontier _ _ _).mp h,(frontier_price h g).mp m,all_faces h m⟩

theorem sevenA (b : d < 7) (t : ℕ) : PaidBand 0 1 3 d t grant := by
  by_cases h : d < 3
  · exact settledA h t
  have e : grant d = 0 := by unfold grant; split <;> omega
  unfold PaidBand
  rw [e]
  exact (interior (by omega) (show d ≤ 6 by omega) (show 0 ≤ 1 by decide) t).1

theorem sevenB (b : d < 7) (t : ℕ) : PaidBand 1 2 3 d t (fun _ => 0) := by
  by_cases h : d < 3
  · exact settledB h t
  exact (interior (by omega) (show d ≤ 6 by omega) (show 1 ≤ 1 by decide) t).1

theorem easy_fit (h : ¬ Gap d p t) (bonus : ℕ → ℕ) :
    Fits p (p+1) d t bonus := by
  have u : OK 1 d p t ∨ OK 2 d p t := by
    by_contra m
    exact h (not_or.mp m)
  rcases u with v|v
  · exact ⟨1,by decide,by decide,v.trans (Nat.le_add_right _ _)⟩
  · exact ⟨2,by decide,by decide,v.trans (Nat.le_add_right _ _)⟩

theorem atA (t : ℕ) (h : ∀ d ≥ 7, ¬ Gap d 0 t) (d : ℕ) : Allow 2 d t := by
  have a (i : ℕ) : Fits 0 1 i t grant := by
    by_cases m : i < 7
    · exact ⟨3,by decide,le_rfl,sevenA m t⟩
    exact easy_fit (h i (by omega)) grant
  have k := telescope_fits (reserve:=fun i => if i≤1 then 2 else 0)
    (by intro i w hw;unfold grant;split_ifs <;> omega) a d
  unfold Allow
  simp only [Nat.add_zero,Nat.one_mul] at k
  split_ifs at k <;> omega

theorem atB (t : ℕ) (h : ∀ d ≥ 7, ¬ Gap d 1 t) (d : ℕ) : Enough d t := by
  have a (i : ℕ) : Fits 1 2 i t (fun _ => 0) := by
    by_cases m : i < 7
    · exact ⟨3,by decide,le_rfl,sevenB m t⟩
    exact easy_fit (h i (by omega)) _
  exact telescope_fits (reserve:=fun _ => 0) (by simp) a d

/-- Both conjectures on the actual blank walk, simultaneously for all cuts. -/
theorem initial (t : ℕ) (h : t ≤ 142867) (d : ℕ) : Allow 2 d t ∧ Enough d t :=
  ⟨atA t (outside0 t h) d,atB t (outside1 t h) d⟩

/-- Only moves after the kernel-certified prefix remain. -/
def Later (p : ℕ) : Prop :=
  ∀ d ≥ 7, ∀ t > 142867, AtRisk p d t → Helps p d t

theorem extendA (h : Later 0) (d t : ℕ) : Allow 2 d t := by
  apply atA
  intro j hj
  have u := adequate (d:=j) (p:=0) (t:=t) (by
    intro s _ m
    by_cases a : s ≤ 142867
    · apply (exact_shortage m.1).mp
      exact Classical.byContradiction fun g => outside0 s a j hj
        ⟨mt (first j 0 s).mp (not_le_of_gt m.1),g⟩
    exact h j hj s (by omega) m)
  exact fun m => not_or.mpr m u

theorem extendB (h : Later 1) (d t : ℕ) : Enough d t := by
  apply atB
  intro j hj
  have u := adequate (d:=j) (p:=1) (t:=t) (by
    intro s _ m
    by_cases a : s ≤ 142867
    · apply (exact_shortage m.1).mp
      exact Classical.byContradiction fun g => outside1 s a j hj
        ⟨mt (first j 1 s).mp (not_le_of_gt m.1),g⟩
    exact h j hj s (by omega) m)
  exact fun m => not_or.mpr m u

theorem sufficient (h : Later 0 ∨ Later 1) :
    Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  rcases h with a|b
  · exact ⟨((check_exact 0).mp (extendA a 0)).1,
      growth_by_allowance 2 fun d t _ => extendA a d t⟩
  · exact ⟨((check_shift 0).mp (extendB b 0)).1,
      growth_by_heights fun d t _ => extendB b d t⟩

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
