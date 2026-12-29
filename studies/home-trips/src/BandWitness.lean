import Inner
/-! Sparse witnesses lower bound trip supply. A finite box suffices for
all possible owners in the three shells, including any not yet reached. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset
open scoped Classical

def sample (d t : ℕ) (v : List ℕ) :=
  ((v.toFinset.filter fun i => i ≤ t ∧ d < row i ∧ entries 0 i < entries 0 t).image
      (entries 0)).card

def ownersIn (d t : ℕ) :=
  (((box (d+4)).filter fun z => d+1 < shell z ∧ 3 < pixel t z).image outer).card

theorem sample_le (d t : ℕ) (v : List ℕ) : sample d t v ≤ (reached d t).card := by
  apply card_le_card
  intro h a
  obtain ⟨i,m,rfl⟩ := mem_image.mp a
  obtain ⟨_,k,b⟩ := mem_filter.mp m
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),b⟩,rfl⟩

theorem owners_le (d t : ℕ) : (activations 3 d t).card ≤ ownersIn d t := by
  have u : Set.InjOn outer ↑(activations 3 d t) := by
    intro z h y k e
    exact one_leader 0 t (in_band.mp h).1 (in_band.mp k).1
      (faithful (aligned _) (aligned _) e)
  rw [← card_image_of_injOn u]
  apply card_le_card
  exact image_mono _ fun z h => by
    obtain ⟨m,a,b⟩ := in_band.mp h
    exact mem_filter.mpr ⟨(box_iff z _).mpr (by omega),a,
      (mem_filter.mp (mem_filter.mp m).1).2⟩

theorem bank (d t : ℕ) (v : List ℕ) :
    sample d t v ≤ (trips 3 d t).card + crossesRing (d+3) t / 2 := by
  have a := sample_le d t v
  have b := twice (d+3) t
  have c := split_supply 3 d t
  omega

theorem portion {d p q u a b t : ℕ} {bonus : ℕ → ℕ} (lo : a ≤ t) (hi : t ≤ b)
    (src : u ≤ (trips 3 d a).card + bonus d)
    (dst : q * ownersIn (d+p) b ≤ u) : PaidBand p q 3 d t bonus :=
  (Nat.mul_le_mul_left q ((card_le_card (activations_mono 3 _ hi)).trans
    (owners_le (d+p) b))).trans (dst.trans (src.trans (Nat.add_le_add_right
    (card_le_card (trips_mono 3 d lo)) _)))

theorem source {d u a : ℕ} {bonus : ℕ → ℕ} (v : List ℕ)
    (h : u + crossesRing (d+3) a / 2 ≤ sample d a v + bonus d) :
    u ≤ (trips 3 d a).card + bonus d := by
  have := bank d a v
  omega

theorem own_home {h t : ℕ} (h0 : 0 < h) (k : h ≤ entries 0 t) :
    ∃ i ≤ t, 0 < row i ∧ entries 0 i = h := by
  induction t with
  | zero => have : entries 0 0 = 0 := by decide +kernel
            omega
  | succ t ih =>
    by_cases e : h ≤ entries 0 t
    · obtain ⟨i,a,v,b⟩ := ih e
      exact ⟨i,by omega,v,b⟩
    have w := outward_step 0 t
    split at w
    · next x => exact ⟨t+1,le_rfl,by have := x.2;omega,by omega⟩
    · omega

theorem all_home (t : ℕ) : entries 0 t ≤ (reached 0 t).card + 1 := by
  have sub : Ico 1 (entries 0 t) ⊆ reached 0 t := by
    intro h k
    obtain ⟨x,y⟩ := mem_Ico.mp k
    obtain ⟨i,a,v,e⟩ := own_home x y.le
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),v,by omega⟩,e⟩
  have l := card_le_card sub
  rw [Nat.card_Ico] at l
  omega

theorem home_source {u a : ℕ}
    (h : u + crossesRing 3 a / 2 + 1 ≤ entries 0 a) :
    u ≤ (trips 3 0 a).card + 0 := by
  have := all_home a
  have u0 := split_supply 3 0 a
  rw [Nat.zero_add] at u0
  have := twice 3 a
  omega

end TurmiteLean.Highways.PhaseOne.Returns.Home
