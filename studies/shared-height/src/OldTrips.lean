import Rescue
/-! The third shell contributes no new demand, but the peak-nine trips are
indispensable. Quantify how many must be at least as old as the trip of
the triggering site's first visit, allowing any assignment of the places. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical

theorem scene {t : ℕ} {s : Book} (e : book t = s) :
    point t = s.s.pos ∧ pixel t (point t) = Fast.atSite s.s.b s.s.pos := by
  unfold point pixel
  rw [Fast.literal,← state,e]
  exact ⟨rfl,rfl⟩

/-- Miller coordinates (10,4) correspond to the atlas site (-10,-4).
Pixel 1 is the untouched site. Pixel 3 is the old value on its third read. -/
theorem first_third :
    point 38672 = (10,4) ∧ pixel 38672 (10,4) = 1 ∧ entries 0 38672 = 2229 ∧
    point 51808 = (10,4) ∧ pixel 51808 (10,4) = 3 ∧ entries 0 51808 = 2952 := by
  have a := scene at38672
  have b := scene at51808
  have x : point 38672 = (10,4) := a.1
  have y : point 51808 = (10,4) := b.1
  rw [x] at a
  rw [y] at b
  rw [a.2,b.2,← number 51808,at51808]
  refine ⟨x,?_,age_split.1,y,?_,?_⟩ <;> decide +kernel

noncomputable def older := (trips 1 8 51809).filter fun j => j ≤ 2229

theorem countsB :
    (leaders 7 51809).card = 37 ∧ (reached 6 51809).card = 81 ∧
    (trips 3 6 51809).card = 79 ∧ older.card = 12 := by
  have f := (span7x1 51809).2.2 (by decide +kernel)
  rw [← (total_demand f).2,← balance,supply_eq,demand_eq,at51809]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,age_split.2.2⟩

theorem countsA :
    (leaders 4 5340).card = 19 ∧ (reached 4 5340).card = 19 ∧
    (trips 2 4 5340).card = 17 ∧ (trips 1 6 5340).card = 2 := by
  have f := (span5x0 5340).2.2 (by decide +kernel)
  rw [← (total_demand f).2,← balance,supply_eq,supply_eq,demand_eq,at5340]
  decide +kernel

theorem earlier_subset : older ⊆ trips 3 6 51809 := by
  intro j h
  obtain ⟨m,a⟩ := mem_sdiff.mp (mem_filter.mp h).1
  exact mem_sdiff.mpr ⟨deeper (show 6 ≤ 8 by decide) m,a⟩

theorem overlap {U V : Finset ℕ} (u : U ⊆ V) (v : older ⊆ V) :
    U.card + 12 ≤ V.card + (U ∩ older).card := by
  have a := card_le_card (union_subset u v)
  have b := card_union_add_card_inter U older
  have := countsB.2.2.2
  omega

theorem seven_old (U : Finset ℕ) (u : U ⊆ trips 3 6 51809)
    (m : 2*(leaders 7 51809).card ≤ U.card) : 7 ≤ (U ∩ older).card := by
  have := overlap u earlier_subset
  obtain ⟨a,_,b,_⟩ := countsB
  omega

theorem five_old (U : Finset ℕ) (u : U ⊆ reached 6 51809)
    (m : 2*(leaders 7 51809).card ≤ U.card) : 5 ≤ (U ∩ older).card := by
  have b : trips 3 6 51809 ⊆ reached 6 51809 := sdiff_subset
  have := overlap u (Subset.trans earlier_subset b)
  obtain ⟨r,s,_⟩ := countsB
  omega

noncomputable def strictlyOlder := (trips 1 8 51809).filter fun j => j < 2229

theorem young : strictlyOlder ⊆ older ∧ strictlyOlder.card = 11 := by
  unfold older strictlyOlder
  rw [actual9]
  decide +kernel

def LeastUse (pool relevant : Finset ℕ) (m : ℕ) :=
  (∀ U ⊆ pool, 2*(leaders 7 51809).card ≤ U.card → m ≤ (U ∩ relevant).card) ∧
  ∃ U ⊆ pool, U.card = 2*(leaders 7 51809).card ∧ (U ∩ relevant).card = m

theorem minimum {pool relevant : Finset ℕ} {m : ℕ} (v : relevant ⊆ pool)
    (lo : 74 ≤ pool.card) (h : pool.card + m = 74 + relevant.card) :
    LeastUse pool relevant m := by
  have a := card_sdiff_add_card_eq_card v
  have b := countsB.1
  constructor
  · intro U u k
    have s : U \ relevant ⊆ pool \ relevant := fun i z =>
      mem_sdiff.mpr ⟨u (mem_sdiff.mp z).1,(mem_sdiff.mp z).2⟩
    have := card_le_card s
    have := card_sdiff_add_card_inter U relevant
    omega
  obtain ⟨U,g,u,k⟩ := exists_subsuperset_card_eq
    (show pool \ relevant ⊆ pool from sdiff_subset) (by omega) lo
  have eq : U \ relevant = pool \ relevant := by
    apply Subset.antisymm
    · intro i z
      exact mem_sdiff.mpr ⟨u (mem_sdiff.mp z).1,(mem_sdiff.mp z).2⟩
    intro i z
    exact mem_sdiff.mpr ⟨g z,(mem_sdiff.mp z).2⟩
  have r := card_sdiff_add_card_inter U relevant
  rw [eq] at r
  exact ⟨U,u,by omega,by omega⟩

/-- These are sharp minima over sets of the required size, without any
per-face matching restriction. Since 2229 is the trip of the first read,
the strict counts certainly predate that read. -/
theorem necessary_memory :
    LeastUse (trips 3 6 51809) older 7 ∧
    LeastUse (reached 6 51809) older 5 ∧
    LeastUse (trips 3 6 51809) strictlyOlder 6 ∧
    LeastUse (reached 6 51809) strictlyOlder 4 := by
  have v := earlier_subset
  have e : older ⊆ reached 6 51809 := Subset.trans v (show trips 3 6 51809 ⊆ reached 6 51809 from sdiff_subset)
  obtain ⟨_,x,y,z⟩ := countsB
  obtain ⟨k,l⟩ := young
  exact ⟨minimum v (by omega) (by omega),minimum e (by omega) (by omega),
    minimum (Subset.trans k v) (by omega) (by omega),
    minimum (Subset.trans k e) (by omega) (by omega)⟩

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
