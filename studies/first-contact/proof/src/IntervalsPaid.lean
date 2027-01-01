import Reserve
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

open Fast (atSite)
noncomputable def due (b : Book) (s : ℕ) :=
  (((box s).filter fun z => shell z = s ∧ 2 < atSite b.s.b z).image outer).card

theorem due_eq (s t : ℕ) : (saved s t).card = due (book t) s := by
  have faithful' : Set.InjOn Frame.f ↑(saved s t) := by
    intro f m g n eq
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    obtain ⟨y,_,rfl⟩ := mem_image.mp n
    exact faithful (aligned _) (aligned _) eq
  rw [←card_image_of_injOn faithful', saved, image_image, due, state]
  have e (z : P) : atSite (Fast.run t).b z = pixel t z := by
    unfold pixel
    rw [Fast.literal]
    rfl
  simp only [e]
  apply congrArg Finset.card
  apply Subset.antisymm
  · intro f m
    obtain ⟨z,v,rfl⟩ := mem_image.mp m
    obtain ⟨_,h,g⟩ := mem_filter.mp v
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨(box_iff _ _).mpr h.le,h,g⟩,rfl⟩
  intro f m
  obtain ⟨z,v,rfl⟩ := mem_image.mp m
  obtain ⟨_,h,g⟩ := mem_filter.mp v
  obtain ⟨i,l,k,_⟩ := read_site (by decide) g
  have := (read_spec g).1
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),k⟩,h,g⟩,rfl⟩

theorem saved_capacity (s t : ℕ) (l : 0 < s) : (saved s t).card ≤ 4*s := by
  rw [due_eq]
  unfold due
  have sub : ((box s).filter (fun z => shell z = s ∧ 2 < atSite (book t).s.b z)).image outer ⊆
      ((range 4) ×ˢ (range s)).image (edgePt s) := by
    intro y m
    obtain ⟨z,j,rfl⟩ := mem_image.mp m
    exact all_sides ((geometry z).2.1.trans (mem_filter.mp j).2.1) (geometry z).1 l
  have a := (card_le_card sub).trans card_image_le
  rw [card_product,card_range,card_range] at a
  exact a

def Covered (d t : ℕ) := (saved (d+3) (t+1)).card ≤ fees d t
theorem between {a b d t : ℕ} {x y : Book} (lo : a ≤ t) (hi : t < b)
    (u : book a = x) (v : book b = y) (ok : due y (d+3) ≤ supply x 1 d) : Covered d t := by
  have m : Monotone (fun j => (saved (d+3) j).card) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [saved_step];omega
  rw [←u,←v,←due_eq,←supply_eq] at ok
  exact (m (show t+1 ≤ b by omega)).trans (ok.trans (card_le_card (trips_mono 1 d lo)))

theorem closed {a d t : ℕ} {x : Book} (lo : a ≤ t) (u : book a = x)
    (ok : 4*(d+3) ≤ supply x 1 d) : Covered d t := by
  rw [←u,←supply_eq] at ok
  exact (saved_capacity _ _ (by omega)).trans (ok.trans (card_le_card (trips_mono 1 d lo)))

theorem reducible_from {k : ℕ} (prefixOK : ∀ d < k, ∀ t, Covered d t)
    (later : ∀ d ≥ k, ∀ t, Claim (d+3) t → (saved (d+3) t).card + 1 ≤ fees d t) : Reserve 1 1 := by
  intro d t event
  rw [one_mul]
  by_cases b : d < k
  · have l := prefixOK d b t
    unfold Covered at l
    rw [saved_step,ite_eq_left event] at l
    exact l
  exact later d (by omega) t event

#print axioms closed
#print axioms between
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
