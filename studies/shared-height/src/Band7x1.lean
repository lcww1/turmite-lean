import Step049
import Intervals
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
theorem span7x1 (t : ℕ) : WindowOK 6 1 t (46098 ≤ t ∧ t ≤ 62240) := by
  by_cases m18134 : t ≤ 18134
  · exact ordinary (a:=0) (by omega) m18134 at0 at18134 (by omega) (by decide +kernel)
  by_cases m38641 : t ≤ 38641
  · exact ordinary (a:=18135) (by omega) m38641 at18135 at38641 (by omega) (by decide +kernel)
  by_cases m45858 : t ≤ 45858
  · exact ordinary (a:=38642) (by omega) m45858 at38642 at45858 (by omega) (by decide +kernel)
  by_cases m46097 : t ≤ 46097
  · exact ordinary (a:=45859) (by omega) m46097 at45859 at46097 (by omega) (by decide +kernel)
  by_cases m46354 : t ≤ 46354
  · exact short (a:=46098) (by omega) m46354 at46098 at46354 (by omega) (by decide +kernel)
  by_cases m51808 : t ≤ 51808
  · exact short (a:=46355) (by omega) m51808 at46355 at51808 (by omega) (by decide +kernel)
  by_cases m56759 : t ≤ 56759
  · exact short (a:=51809) (by omega) m56759 at51809 at56759 (by omega) (by decide +kernel)
  by_cases m61492 : t ≤ 61492
  · exact short (a:=56760) (by omega) m61492 at56760 at61492 (by omega) (by decide +kernel)
  by_cases m62240 : t ≤ 62240
  · exact short (a:=61493) (by omega) m62240 at61493 at62240 (by omega) (by decide +kernel)
  by_cases m66514 : t ≤ 66514
  · exact ordinary (a:=62241) (by omega) m66514 at62241 at66514 (by omega) (by decide +kernel)
  by_cases m77914 : t ≤ 77914
  · exact ordinary (a:=66515) (by omega) m77914 at66515 at77914 (by omega) (by decide +kernel)
  by_cases m100940 : t ≤ 100940
  · exact ordinary (a:=77915) (by omega) m100940 at77915 at100940 (by omega) (by decide +kernel)
  by_cases m142866 : t ≤ 142866
  · exact ordinary (a:=100941) (by omega) m142866 at100941 at142866 (by omega) (by decide +kernel)
  exact finalSpan (a:=142867) (by omega) at142867 (by omega) (by decide +kernel)

theorem case46098 : critical 6 1 46098 ∧
    summary 6 1 46098 = ⟨2648, 21, 28, 28, 31, 55, 71⟩ := by
  refine ⟨⟨(span7x1 46098).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=46098) at46097 at46098 (by decide +kernel)
  · rw [inspect_eq at46098]; decide +kernel

theorem case46102 : critical 6 1 46102 ∧
    summary 6 1 46102 = ⟨2648, 21, 29, 29, 31, 55, 71⟩ := by
  refine ⟨⟨(span7x1 46102).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=46102) at46101 at46102 (by decide +kernel)
  · rw [inspect_eq at46102]; decide +kernel

theorem case46106 : critical 6 1 46106 ∧
    summary 6 1 46106 = ⟨2648, 21, 30, 30, 31, 55, 71⟩ := by
  refine ⟨⟨(span7x1 46106).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=46106) at46105 at46106 (by decide +kernel)
  · rw [inspect_eq at46106]; decide +kernel

theorem case46110 : critical 6 1 46110 ∧
    summary 6 1 46110 = ⟨2648, 21, 31, 31, 31, 55, 71⟩ := by
  refine ⟨⟨(span7x1 46110).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=46110) at46109 at46110 (by decide +kernel)
  · rw [inspect_eq at46110]; decide +kernel

theorem case46585 : critical 6 1 46585 ∧
    summary 6 1 46585 = ⟨2672, 22, 32, 32, 31, 56, 72⟩ := by
  refine ⟨⟨(span7x1 46585).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=46585) at46584 at46585 (by decide +kernel)
  · rw [inspect_eq at46585]; decide +kernel

theorem case46590 : critical 6 1 46590 ∧
    summary 6 1 46590 = ⟨2672, 23, 33, 33, 31, 56, 72⟩ := by
  refine ⟨⟨(span7x1 46590).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=46590) at46589 at46590 (by decide +kernel)
  · rw [inspect_eq at46590]; decide +kernel

theorem case51792 : critical 6 1 51792 ∧
    summary 6 1 51792 = ⟨2952, 23, 34, 34, 35, 61, 79⟩ := by
  refine ⟨⟨(span7x1 51792).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=51792) at51791 at51792 (by decide +kernel)
  · rw [inspect_eq at51792]; decide +kernel

theorem case51796 : critical 6 1 51796 ∧
    summary 6 1 51796 = ⟨2952, 23, 35, 35, 35, 61, 79⟩ := by
  refine ⟨⟨(span7x1 51796).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=51796) at51795 at51796 (by decide +kernel)
  · rw [inspect_eq at51796]; decide +kernel

theorem case51805 : critical 6 1 51805 ∧
    summary 6 1 51805 = ⟨2952, 23, 36, 36, 35, 61, 79⟩ := by
  refine ⟨⟨(span7x1 51805).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=51805) at51804 at51805 (by decide +kernel)
  · rw [inspect_eq at51805]; decide +kernel

theorem case51809 : critical 6 1 51809 ∧
    summary 6 1 51809 = ⟨2952, 23, 37, 37, 35, 61, 79⟩ := by
  refine ⟨⟨(span7x1 51809).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=51809) at51808 at51809 (by decide +kernel)
  · rw [inspect_eq at51809]; decide +kernel

theorem case56747 : critical 6 1 56747 ∧
    summary 6 1 56747 = ⟨3233, 23, 38, 38, 39, 70, 88⟩ := by
  refine ⟨⟨(span7x1 56747).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=56747) at56746 at56747 (by decide +kernel)
  · rw [inspect_eq at56747]; decide +kernel

theorem case56751 : critical 6 1 56751 ∧
    summary 6 1 56751 = ⟨3233, 23, 39, 39, 39, 70, 88⟩ := by
  refine ⟨⟨(span7x1 56751).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=56751) at56750 at56751 (by decide +kernel)
  · rw [inspect_eq at56751]; decide +kernel

theorem case56760 : critical 6 1 56760 ∧
    summary 6 1 56760 = ⟨3233, 23, 40, 40, 39, 70, 88⟩ := by
  refine ⟨⟨(span7x1 56760).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=56760) at56759 at56760 (by decide +kernel)
  · rw [inspect_eq at56760]; decide +kernel

theorem case59970 : critical 6 1 59970 ∧
    summary 6 1 59970 = ⟨3401, 24, 41, 41, 44, 77, 95⟩ := by
  refine ⟨⟨(span7x1 59970).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:=59970) at59969 at59970 (by decide +kernel)
  · rw [inspect_eq at59970]; decide +kernel

theorem events7x1 (t : ℕ) : critical 6 1 t ↔ t = 46098 ∨ t = 46102 ∨ t = 46106 ∨ t = 46110 ∨ t = 46585 ∨ t = 46590 ∨ t = 51792 ∨ t = 51796 ∨ t = 51805 ∨ t = 51809 ∨ t = 56747 ∨ t = 56751 ∨ t = 56760 ∨ t = 59970 := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨x,y⟩ := (span7x1 t).2.1.mp g
    by_cases e0 : t = 46098
    · exact Or.inl e0
    by_cases b0 : t ≤ 46101
    · exact (flat (d:=6) (p:=1) (a:=46098) (by omega) b0 at46098 at46101 (by decide +kernel) h).elim
    by_cases e1 : t = 46102
    · exact Or.inr (Or.inl e1)
    by_cases b1 : t ≤ 46105
    · exact (flat (d:=6) (p:=1) (a:=46102) (by omega) b1 at46102 at46105 (by decide +kernel) h).elim
    by_cases e2 : t = 46106
    · exact Or.inr (Or.inr (Or.inl e2))
    by_cases b2 : t ≤ 46109
    · exact (flat (d:=6) (p:=1) (a:=46106) (by omega) b2 at46106 at46109 (by decide +kernel) h).elim
    by_cases e3 : t = 46110
    · exact Or.inr (Or.inr (Or.inr (Or.inl e3)))
    by_cases b3 : t ≤ 46584
    · exact (flat (d:=6) (p:=1) (a:=46110) (by omega) b3 at46110 at46584 (by decide +kernel) h).elim
    by_cases e4 : t = 46585
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e4))))
    by_cases b4 : t ≤ 46589
    · exact (flat (d:=6) (p:=1) (a:=46585) (by omega) b4 at46585 at46589 (by decide +kernel) h).elim
    by_cases e5 : t = 46590
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e5)))))
    by_cases b5 : t ≤ 51791
    · exact (flat (d:=6) (p:=1) (a:=46590) (by omega) b5 at46590 at51791 (by decide +kernel) h).elim
    by_cases e6 : t = 51792
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e6))))))
    by_cases b6 : t ≤ 51795
    · exact (flat (d:=6) (p:=1) (a:=51792) (by omega) b6 at51792 at51795 (by decide +kernel) h).elim
    by_cases e7 : t = 51796
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e7)))))))
    by_cases b7 : t ≤ 51804
    · exact (flat (d:=6) (p:=1) (a:=51796) (by omega) b7 at51796 at51804 (by decide +kernel) h).elim
    by_cases e8 : t = 51805
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8))))))))
    by_cases b8 : t ≤ 51808
    · exact (flat (d:=6) (p:=1) (a:=51805) (by omega) b8 at51805 at51808 (by decide +kernel) h).elim
    by_cases e9 : t = 51809
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e9)))))))))
    by_cases b9 : t ≤ 56746
    · exact (flat (d:=6) (p:=1) (a:=51809) (by omega) b9 at51809 at56746 (by decide +kernel) h).elim
    by_cases e10 : t = 56747
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e10))))))))))
    by_cases b10 : t ≤ 56750
    · exact (flat (d:=6) (p:=1) (a:=56747) (by omega) b10 at56747 at56750 (by decide +kernel) h).elim
    by_cases e11 : t = 56751
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e11)))))))))))
    by_cases b11 : t ≤ 56759
    · exact (flat (d:=6) (p:=1) (a:=56751) (by omega) b11 at56751 at56759 (by decide +kernel) h).elim
    by_cases e12 : t = 56760
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e12))))))))))))
    by_cases b12 : t ≤ 59969
    · exact (flat (d:=6) (p:=1) (a:=56760) (by omega) b12 at56760 at59969 (by decide +kernel) h).elim
    by_cases e13 : t = 59970
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e13)))))))))))))
    exact (flat (d:=6) (p:=1) (a:=59970) (by omega) y at59970 at62240 (by decide +kernel) h).elim
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact case46098.1
    · exact case46102.1
    · exact case46106.1
    · exact case46110.1
    · exact case46585.1
    · exact case46590.1
    · exact case51792.1
    · exact case51796.1
    · exact case51805.1
    · exact case51809.1
    · exact case56747.1
    · exact case56751.1
    · exact case56760.1
    · exact case59970.1

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
