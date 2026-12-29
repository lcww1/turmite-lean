import TripStep4
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
theorem close291 : Closes 4770 291 7 := certified at4770 (by decide +kernel)
theorem close303 : Closes 4961 303 7 := certified at4961 (by decide +kernel)
theorem close327 : Closes 5359 327 6 := certified at5359 (by decide +kernel)
theorem close336 : Closes 5539 336 6 := certified at5539 (by decide +kernel)
theorem close1071 : Closes 18169 1071 9 := certified at18169 (by decide +kernel)
theorem close1406 : Closes 24079 1406 9 := certified at24079 (by decide +kernel)
theorem close1500 : Closes 25784 1500 9 := certified at25784 (by decide +kernel)
theorem close1555 : Closes 26869 1555 9 := certified at26869 (by decide +kernel)
theorem close1660 : Closes 28614 1660 9 := certified at28614 (by decide +kernel)
theorem close1673 : Closes 28853 1673 9 := certified at28853 (by decide +kernel)
theorem close1698 : Closes 29358 1698 9 := certified at29358 (by decide +kernel)
theorem close1775 : Closes 30799 1775 9 := certified at30799 (by decide +kernel)
theorem close1852 : Closes 32190 1852 9 := certified at32190 (by decide +kernel)
theorem close2058 : Closes 35836 2058 9 := certified at35836 (by decide +kernel)
theorem close2129 : Closes 37033 2129 9 := certified at37033 (by decide +kernel)
theorem close2229 : Closes 38705 2229 9 := certified at38705 (by decide +kernel)
theorem close2283 : Closes 39683 2283 9 := certified at39683 (by decide +kernel)
theorem close2318 : Closes 40248 2318 9 := certified at40248 (by decide +kernel)
theorem close2573 : Closes 44800 2573 9 := certified at44800 (by decide +kernel)
theorem close2632 : Closes 45891 2632 9 := certified at45891 (by decide +kernel)
theorem close2648 : Closes 46157 2648 10 := certified at46157 (by decide +kernel)
theorem close2672 : Closes 46665 2672 9 := certified at46665 (by decide +kernel)
theorem close2734 : Closes 47868 2734 9 := certified at47868 (by decide +kernel)
theorem close2952 : Closes 51863 2952 10 := certified at51863 (by decide +kernel)
theorem close3233 : Closes 56800 3233 10 := certified at56800 (by decide +kernel)
theorem close3401 : Closes 60019 3401 9 := certified at60019 (by decide +kernel)
theorem close3525 : Closes 62240 3525 7 := certified at62240 (by decide +kernel)

def earlier7 : Finset ℕ := {291, 303}
theorem actual7 : trips 1 6 5340 = earlier7 := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z a
    simp only [earlier7,Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with rfl|rfl
    · exact carries (b:=4770) (by decide +kernel) close291
    · exact carries (b:=4961) (by decide +kernel) close303
  · rw [supply_eq,at5340]
    decide +kernel

theorem least7 (t : ℕ) (a : 5336 ≤ t) (b : t ≤ 5539) :
    Margin 4 0 0 t ∧ (¬ Margin 4 0 1 t ↔ 5340 ≤ t ∧ t ≤ 5359) := by
  have outside : t < 5340 ∨ 5359 < t → Margin 4 0 1 t := by
    intro h
    by_cases y5340 : t < 5340
    · exact holds (a:=5336) (b:=5339) (by omega) (by omega) at5336 at5339 (by decide +kernel)
    by_cases y5540 : t < 5540
    · exact holds (a:=5360) (b:=5539) (by omega) (by omega) at5360 at5539 (by decide +kernel)
    omega
  constructor
  · by_cases h : t < 5340 ∨ 5359 < t
    · have e := outside h
      unfold Margin at *
      omega
    exact holds (a:=5340) (b:=5359) (by omega) (by omega) at5340 at5359 (by decide +kernel)
  constructor
  · intro h
    have := mt outside h
    omega
  · intro h
    exact tight (a:=5340) (b:=5359) h.1 h.2 at5340 at5359 (by decide +kernel)


def earlier9 : Finset ℕ := {1071, 1406, 1500, 1555, 1660, 1673, 1698, 1775, 1852, 2058, 2129, 2229, 2283, 2318, 2573, 2632, 2672, 2734}
theorem actual9 : trips 1 8 51809 = earlier9 := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z a
    simp only [earlier9,Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact carries (b:=18169) (by decide +kernel) close1071
    · exact carries (b:=24079) (by decide +kernel) close1406
    · exact carries (b:=25784) (by decide +kernel) close1500
    · exact carries (b:=26869) (by decide +kernel) close1555
    · exact carries (b:=28614) (by decide +kernel) close1660
    · exact carries (b:=28853) (by decide +kernel) close1673
    · exact carries (b:=29358) (by decide +kernel) close1698
    · exact carries (b:=30799) (by decide +kernel) close1775
    · exact carries (b:=32190) (by decide +kernel) close1852
    · exact carries (b:=35836) (by decide +kernel) close2058
    · exact carries (b:=37033) (by decide +kernel) close2129
    · exact carries (b:=38705) (by decide +kernel) close2229
    · exact carries (b:=39683) (by decide +kernel) close2283
    · exact carries (b:=40248) (by decide +kernel) close2318
    · exact carries (b:=44800) (by decide +kernel) close2573
    · exact carries (b:=45891) (by decide +kernel) close2632
    · exact carries (b:=46665) (by decide +kernel) close2672
    · exact carries (b:=47868) (by decide +kernel) close2734
  · rw [supply_eq,at51809]
    decide +kernel

theorem least9 (t : ℕ) (a : 46098 ≤ t) (b : t ≤ 62240) :
    Margin 6 1 5 t ∧ (¬ Margin 6 1 6 t ↔ 51809 ≤ t ∧ t ≤ 52703) := by
  have outside : t < 51809 ∨ 52703 < t → Margin 6 1 6 t := by
    intro h
    by_cases y46590 : t < 46590
    · exact holds (a:=46098) (b:=46589) (by omega) (by omega) at46098 at46589 (by decide +kernel)
    by_cases y51792 : t < 51792
    · exact holds (a:=46590) (b:=51791) (by omega) (by omega) at46590 at51791 (by decide +kernel)
    by_cases y51809 : t < 51809
    · exact holds (a:=51792) (b:=51808) (by omega) (by omega) at51792 at51808 (by decide +kernel)
    by_cases y56747 : t < 56747
    · exact holds (a:=52704) (b:=56746) (by omega) (by omega) at52704 at56746 (by decide +kernel)
    by_cases y59970 : t < 59970
    · exact holds (a:=56747) (b:=59969) (by omega) (by omega) at56747 at59969 (by decide +kernel)
    by_cases y62241 : t < 62241
    · exact holds (a:=59970) (b:=62240) (by omega) (by omega) at59970 at62240 (by decide +kernel)
    omega
  constructor
  · by_cases h : t < 51809 ∨ 52703 < t
    · have e := outside h
      unfold Margin at *
      omega
    exact holds (a:=51809) (b:=52703) (by omega) (by omega) at51809 at52703 (by decide +kernel)
  constructor
  · intro h
    have := mt outside h
    omega
  · intro h
    exact tight (a:=51809) (b:=52703) h.1 h.2 at51809 at52703 (by decide +kernel)


theorem restoreA :
    summary 4 0 5539 = ⟨336,16,19,19,12,18,20⟩ ∧
    summary 4 0 5540 = ⟨337,16,19,19,12,19,21⟩ := by
  rw [inspect_eq at5539,inspect_eq at5540]
  decide +kernel

theorem restoreB :
    summary 6 1 62240 = ⟨3525,24,41,41,45,81,101⟩ ∧
    summary 6 1 62241 = ⟨3526,24,41,41,46,82,102⟩ := by
  rw [inspect_eq at62240,inspect_eq at62241]
  decide +kernel

theorem age_split :
    entries 0 38672 = 2229 ∧
    ((trips 1 8 51809).filter fun j => 2229 < j).card = 6 ∧
    ((trips 1 8 51809).filter fun j => j ≤ 2229).card = 12 := by
  rw [← number,at38672,actual9]
  decide +kernel

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
