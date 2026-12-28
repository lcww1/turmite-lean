import Sweep

/-! A failed window forces simultaneous inequalities on every earlier
approach. The time t is not required to be a first landing. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror Filter Asymptotics

theorem paid_by_history {d t u m : ℕ} {p : Ant.P}
    (le : u ≤ t) (far : d + m < Ant.norm p)
    (bill : 20*snapshot d t ≤ (A p m u:ℤ) + 40*((H d t:ℤ) - I d t)) :
    Good d t := by
  have := earlier_crossings le far
  rw [snapshot_eq] at bill
  unfold Good
  omega

/-- A failed cut is constrained in both directions. No monotonicity of
the score or of the set of colour-four sites is used. -/
theorem bad_cut {d t : ℕ} (bad : ¬ Good d t) :
    H d t < 99*fours t ∧
    2*(H d t:ℤ) + 198*((H d t:ℤ) - I d t) < 99*snapshot d t ∧
    ∀ u ≤ t, ∀ p m, d + m < Ant.norm p →
      (A p m u:ℤ) + 40*((H d t:ℤ) - I d t) < 20*snapshot d t := by
  have f := cap d t
  have le := I_le d t
  have g := snapshot_eq d t
  refine ⟨?_,?_,fun u hu p m far => lt_of_not_ge fun h =>
    bad (paid_by_history hu far h)⟩ <;> unfold Good at bad <;> omega

/-- Failure of the upper bound requires blocks of any prescribed finite
width, beyond any threshold and as far inward as specified by k. For
every intermediate running radius, the constraints persist for every
physical time, from first landing up to the next radius increase. -/
theorem persistent_failure
    (no : ¬ ((fun T : ℕ => (R T:ℝ)) =O[atTop] fun T : ℕ => Real.log T))
    (k w b : ℕ) (hk : 0 < k) (hw : 0 < w) :
    ∃ T r j, b < r ∧ r+w ≤ R T ∧ k*(j+w) ≤ r ∧
      ∀ t d, r ≤ R t → R t < r+w → j ≤ d → d < j+w →
        (¬ Good d t) ∧ H d t < 99*fours t ∧
        2*(H d t:ℤ) + 198*((H d t:ℤ) - I d t) < 99*snapshot d t ∧
        ∀ u ≤ t, ∀ p m, d + m < Ant.norm p →
          (A p m u:ℤ) + 40*((H d t:ℤ) - I d t) < 20*snapshot d t := by
  have x : ¬ Windows k w b := fun h => no (upper_windows ⟨k,w,b,hk,hw,h⟩)
  unfold Windows at x
  push Not at x
  obtain ⟨T,r,j,hr,top,low,miss⟩ := x
  refine ⟨T,r,j,hr,top,low,fun t d a c g e => ?_⟩
  have bad : ¬ Good d t := fun v => miss ⟨t,d,a,c,g,e,v⟩
  exact ⟨bad,bad_cut bad⟩

/-- A joint history and board test. It is enough to find one time and
one cut per window. Centre the historical shell on the new landing. -/
def HistoryTest : Prop := ∃ k w b : ℕ, 0 < k ∧ 0 < w ∧
  ∀ T r j : ℕ, b < r → r+w ≤ R T → k*(j+w) ≤ r →
    ∃ t d u m : ℕ, r ≤ R t ∧ R t < r+w ∧ j ≤ d ∧ d < j+w ∧ u ≤ t ∧
    d + m < R t ∧ First t ∧
    20*snapshot d t ≤ (A (landing t) m u:ℤ) + 40*((H d t:ℤ) - I d t)

theorem history_conclusions (h : HistoryTest) :
    ((fun T : ℕ => (R T : ℝ)) =Θ[atTop] fun T : ℕ => Real.log T) ∧
    ¬ Highway LLRRL blank ∧ Excursions.DeepRead LLRRL blank := by
  obtain ⟨k,w,b,hk,hw,f⟩ := h
  apply conclusions
  apply witnessed_iff_upper.mpr
  apply upper_windows
  refine ⟨k,w,b,hk,hw,fun T r j a c e => ?_⟩
  obtain ⟨t,d,u,m,h1,h2,h3,h4,le,far,ht,bill⟩ := f T r j a c e
  exact ⟨t,d,h1,h2,h3,h4,paid_by_history le (by rwa [landing_radius ht]) bill⟩

end TurmiteLean.Highways.PhaseOne
