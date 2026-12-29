import Batches
/-! Exact last increases and a separate equality of three-height supplies.
  Every critical activation belongs to the same home trip as its controlling
  last increase. This last statement is specific to the two proved windows. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
variable {d p t u : ℕ}

theorem fields {a : Tally} (h : summary d p t = a) :
    credits d t = a.m2 ∧ entries 0 t = a.homeId ∧ (trips 3 d t).card = a.m3 := by
  rw [← h]
  exact ⟨rfl,rfl,rfl⟩

def Aligned (d p t : ℕ) :=
  ∃ u ≥ t, exceptional d p u ∧ credits d u = credits d t ∧
    entries 0 u = entries 0 t ∧ (trips 3 d u).card = (trips 3 d t).card

theorem transfers (a : Aligned d p t)
    (h : ∀ u ≥ t, exceptional d p u → OK 3 d p u) : OK 3 d p t := by
  obtain ⟨u,l,f,_,_,c⟩ := a
  unfold OK PaidBand
  rw [← c]
  exact (Nat.mul_le_mul_left _ (card_le_card (activations_mono 3 (d+p) l))).trans (h u l f)

theorem classesA {t : ℕ} (x : critical 4 0 t) :
    (t = 5336 ∧ credits 4 t = 17) ∨
    (t = 5340 ∧ credits 4 t = 17) := by
  have := (events5x0 t).mp x
  rcases this with rfl|rfl
  · left; exact ⟨rfl,(fields case5336.2).1⟩
  · right; exact ⟨rfl,(fields case5340.2).1⟩

theorem lastA (t : ℕ) :
    exceptional 4 0 t ↔ t = 5340 := by
  have front (u : ℕ) (g : Gap 4 0 u) : Frontier 4 0 u :=
    (span5x0 u).2.2 ((span5x0 u).2.1.mp g)
  rw [critical_last front]
  constructor
  · rintro ⟨x,v⟩
    rcases (events5x0 t).mp x with rfl|rfl
    · exact (v 5340 (by decide) case5340.1 ((fields case5340.2).1 |>.trans ((fields case5336.2).1).symm)).elim
    · omega
  intro g
  have x := (events5x0 t).mpr (by omega)
  refine ⟨x,?_⟩
  intro u l b c
  have a := classesA x
  have y := classesA b
  omega

theorem alignedA (x : critical 4 0 t) : Aligned 4 0 t := by
  rcases (events5x0 t).mp x with rfl|rfl
  · refine ⟨5340,by decide,(lastA _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case5340.2).1).trans ((fields case5336.2).1).symm
    · exact ((fields case5340.2).2.1).trans ((fields case5336.2).2.1).symm
    · exact ((fields case5340.2).2.2).trans ((fields case5336.2).2.2).symm
  · refine ⟨5340,by decide,(lastA _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case5340.2).1).trans ((fields case5340.2).1).symm
    · exact ((fields case5340.2).2.1).trans ((fields case5340.2).2.1).symm
    · exact ((fields case5340.2).2.2).trans ((fields case5340.2).2.2).symm
theorem classesB {t : ℕ} (x : critical 6 1 t) :
    (t = 46098 ∧ credits 6 t = 55) ∨
    (t = 46102 ∧ credits 6 t = 55) ∨
    (t = 46106 ∧ credits 6 t = 55) ∨
    (t = 46110 ∧ credits 6 t = 55) ∨
    (t = 46585 ∧ credits 6 t = 56) ∨
    (t = 46590 ∧ credits 6 t = 56) ∨
    (t = 51792 ∧ credits 6 t = 61) ∨
    (t = 51796 ∧ credits 6 t = 61) ∨
    (t = 51805 ∧ credits 6 t = 61) ∨
    (t = 51809 ∧ credits 6 t = 61) ∨
    (t = 56747 ∧ credits 6 t = 70) ∨
    (t = 56751 ∧ credits 6 t = 70) ∨
    (t = 56760 ∧ credits 6 t = 70) ∨
    (t = 59970 ∧ credits 6 t = 77) := by
  have := (events7x1 t).mp x
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · left; exact ⟨rfl,(fields case46098.2).1⟩
  · right; left; exact ⟨rfl,(fields case46102.2).1⟩
  · right; right; left; exact ⟨rfl,(fields case46106.2).1⟩
  · right; right; right; left; exact ⟨rfl,(fields case46110.2).1⟩
  · right; right; right; right; left; exact ⟨rfl,(fields case46585.2).1⟩
  · right; right; right; right; right; left; exact ⟨rfl,(fields case46590.2).1⟩
  · right; right; right; right; right; right; left; exact ⟨rfl,(fields case51792.2).1⟩
  · right; right; right; right; right; right; right; left; exact ⟨rfl,(fields case51796.2).1⟩
  · right; right; right; right; right; right; right; right; left; exact ⟨rfl,(fields case51805.2).1⟩
  · right; right; right; right; right; right; right; right; right; left; exact ⟨rfl,(fields case51809.2).1⟩
  · right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl,(fields case56747.2).1⟩
  · right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl,(fields case56751.2).1⟩
  · right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl,(fields case56760.2).1⟩
  · right; right; right; right; right; right; right; right; right; right; right; right; right; exact ⟨rfl,(fields case59970.2).1⟩

theorem lastB (t : ℕ) :
    exceptional 6 1 t ↔ t = 46110 ∨ t = 46590 ∨ t = 51809 ∨ t = 56760 ∨ t = 59970 := by
  have front (u : ℕ) (g : Gap 6 1 u) : Frontier 6 1 u :=
    (span7x1 u).2.2 ((span7x1 u).2.1.mp g)
  rw [critical_last front]
  constructor
  · rintro ⟨x,v⟩
    rcases (events7x1 t).mp x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (v 46110 (by decide) case46110.1 ((fields case46110.2).1 |>.trans ((fields case46098.2).1).symm)).elim
    · exact (v 46110 (by decide) case46110.1 ((fields case46110.2).1 |>.trans ((fields case46102.2).1).symm)).elim
    · exact (v 46110 (by decide) case46110.1 ((fields case46110.2).1 |>.trans ((fields case46106.2).1).symm)).elim
    · omega
    · exact (v 46590 (by decide) case46590.1 ((fields case46590.2).1 |>.trans ((fields case46585.2).1).symm)).elim
    · omega
    · exact (v 51809 (by decide) case51809.1 ((fields case51809.2).1 |>.trans ((fields case51792.2).1).symm)).elim
    · exact (v 51809 (by decide) case51809.1 ((fields case51809.2).1 |>.trans ((fields case51796.2).1).symm)).elim
    · exact (v 51809 (by decide) case51809.1 ((fields case51809.2).1 |>.trans ((fields case51805.2).1).symm)).elim
    · omega
    · exact (v 56760 (by decide) case56760.1 ((fields case56760.2).1 |>.trans ((fields case56747.2).1).symm)).elim
    · exact (v 56760 (by decide) case56760.1 ((fields case56760.2).1 |>.trans ((fields case56751.2).1).symm)).elim
    · omega
    · omega
  intro g
  have x := (events7x1 t).mpr (by omega)
  refine ⟨x,?_⟩
  intro u l b c
  have a := classesB x
  have y := classesB b
  omega

theorem alignedB (x : critical 6 1 t) : Aligned 6 1 t := by
  rcases (events7x1 t).mp x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨46110,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case46110.2).1).trans ((fields case46098.2).1).symm
    · exact ((fields case46110.2).2.1).trans ((fields case46098.2).2.1).symm
    · exact ((fields case46110.2).2.2).trans ((fields case46098.2).2.2).symm
  · refine ⟨46110,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case46110.2).1).trans ((fields case46102.2).1).symm
    · exact ((fields case46110.2).2.1).trans ((fields case46102.2).2.1).symm
    · exact ((fields case46110.2).2.2).trans ((fields case46102.2).2.2).symm
  · refine ⟨46110,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case46110.2).1).trans ((fields case46106.2).1).symm
    · exact ((fields case46110.2).2.1).trans ((fields case46106.2).2.1).symm
    · exact ((fields case46110.2).2.2).trans ((fields case46106.2).2.2).symm
  · refine ⟨46110,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case46110.2).1).trans ((fields case46110.2).1).symm
    · exact ((fields case46110.2).2.1).trans ((fields case46110.2).2.1).symm
    · exact ((fields case46110.2).2.2).trans ((fields case46110.2).2.2).symm
  · refine ⟨46590,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case46590.2).1).trans ((fields case46585.2).1).symm
    · exact ((fields case46590.2).2.1).trans ((fields case46585.2).2.1).symm
    · exact ((fields case46590.2).2.2).trans ((fields case46585.2).2.2).symm
  · refine ⟨46590,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case46590.2).1).trans ((fields case46590.2).1).symm
    · exact ((fields case46590.2).2.1).trans ((fields case46590.2).2.1).symm
    · exact ((fields case46590.2).2.2).trans ((fields case46590.2).2.2).symm
  · refine ⟨51809,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case51809.2).1).trans ((fields case51792.2).1).symm
    · exact ((fields case51809.2).2.1).trans ((fields case51792.2).2.1).symm
    · exact ((fields case51809.2).2.2).trans ((fields case51792.2).2.2).symm
  · refine ⟨51809,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case51809.2).1).trans ((fields case51796.2).1).symm
    · exact ((fields case51809.2).2.1).trans ((fields case51796.2).2.1).symm
    · exact ((fields case51809.2).2.2).trans ((fields case51796.2).2.2).symm
  · refine ⟨51809,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case51809.2).1).trans ((fields case51805.2).1).symm
    · exact ((fields case51809.2).2.1).trans ((fields case51805.2).2.1).symm
    · exact ((fields case51809.2).2.2).trans ((fields case51805.2).2.2).symm
  · refine ⟨51809,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case51809.2).1).trans ((fields case51809.2).1).symm
    · exact ((fields case51809.2).2.1).trans ((fields case51809.2).2.1).symm
    · exact ((fields case51809.2).2.2).trans ((fields case51809.2).2.2).symm
  · refine ⟨56760,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case56760.2).1).trans ((fields case56747.2).1).symm
    · exact ((fields case56760.2).2.1).trans ((fields case56747.2).2.1).symm
    · exact ((fields case56760.2).2.2).trans ((fields case56747.2).2.2).symm
  · refine ⟨56760,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case56760.2).1).trans ((fields case56751.2).1).symm
    · exact ((fields case56760.2).2.1).trans ((fields case56751.2).2.1).symm
    · exact ((fields case56760.2).2.2).trans ((fields case56751.2).2.2).symm
  · refine ⟨56760,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case56760.2).1).trans ((fields case56760.2).1).symm
    · exact ((fields case56760.2).2.1).trans ((fields case56760.2).2.1).symm
    · exact ((fields case56760.2).2.2).trans ((fields case56760.2).2.2).symm
  · refine ⟨59970,by decide,(lastB _).mpr (by omega),?_,?_,?_⟩
    · exact ((fields case59970.2).1).trans ((fields case59970.2).1).symm
    · exact ((fields case59970.2).2.1).trans ((fields case59970.2).2.1).symm
    · exact ((fields case59970.2).2.2).trans ((fields case59970.2).2.2).symm

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
