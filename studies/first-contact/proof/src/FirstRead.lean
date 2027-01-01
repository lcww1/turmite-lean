import IntervalsPaid
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

/-! Stronger timing test. Every owner whose first port has been
touched must already be paid, even if neither port ever activates. -/
noncomputable def touched (s t : ℕ) :=
  (((range t).image point).filter (fun z => shell z = s)).image outer

noncomputable def visible (b : Book) (s : ℕ) :=
  (((box s).filter fun z => shell z = s ∧ 1 < Fast.atSite b.s.b z).image outer).card

theorem visible_eq (s t : ℕ) : (touched s t).card = visible (book t) s := by
  rw [visible,state]
  have e (z : P) : Fast.atSite (Fast.run t).b z = pixel t z := by
    unfold pixel;rw [Fast.literal];rfl
  simp only [e]
  apply congrArg Finset.card
  apply Subset.antisymm
  · intro f m
    obtain ⟨z,v,rfl⟩ := mem_image.mp m
    obtain ⟨a,k⟩ := mem_filter.mp v
    obtain ⟨i,l,rfl⟩ := mem_image.mp a
    have t0 : pixel 0 (point i) = 1 := rfl
    have b := mono (point i) (Nat.zero_le i)
    have c := mono (point i) (show i+1 ≤ t from mem_range.mp l)
    rw [tick,ite_eq_left rfl] at c
    exact mem_image.mpr ⟨point i,mem_filter.mpr ⟨(box_iff _ _).mpr k.le,k,by omega⟩,rfl⟩
  intro f m
  obtain ⟨z,v,rfl⟩ := mem_image.mp m
  obtain ⟨_,h,g⟩ := mem_filter.mp v
  obtain ⟨i,l,k,_⟩ := read_site (by decide) g
  have := (read_spec g).1
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),k⟩,h⟩,rfl⟩

def AtTouch (p c : ℕ) :=
  ∀ d t, (touched (d+p+2) (t+1)).card ≤ c * fees d t

theorem early {p c : ℕ} (h : AtTouch p c) : Reserve p c := by
  intro d t m
  have x : (saved (d+p+2) (t+1)).card ≤ (touched (d+p+2) (t+1)).card := by
    rw [due_eq, visible_eq]
    apply card_le_card
    apply image_mono
    intro z l
    obtain ⟨k,b,g⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨k,b,by omega⟩
  rw [saved_step,ite_eq_left m] at x
  exact x.trans (h d t)

theorem concrete108 :
    (touched 3 107).card = 8 ∧ (touched 3 108).card = 9 ∧
    fees 0 107 = 8 ∧ (saved 3 108).card = 0 := by
  unfold fees
  rw [visible_eq,visible_eq,supply_eq,due_eq,
    from_checkpoint at0 107,from_checkpoint at0 108]
  decide +kernel

theorem too_early : ¬ AtTouch 1 1 := by
  intro h
  have x : (touched 3 108).card ≤ 1 * fees 0 107 := h 0 107
  rw [concrete108.2.1,concrete108.2.2.1] at x
  omega
#print axioms too_early
#print axioms early
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
