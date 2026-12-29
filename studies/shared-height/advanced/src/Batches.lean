import OldTrips
/-! A last activation at constant two-height supply exists without assuming
another home departure. Its two-height payment suffices for the whole group.
No such inference for three heights is made without a separate supply check. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
variable {d p t u : ℕ}

noncomputable def credits (d t : ℕ) := (trips 2 d t).card
noncomputable def load2 (p d t : ℕ) := (activations 2 (d+p) t).card

def increased (p d t : ℕ) := load2 p d (t-1) < load2 p d t
def LastIncrease (p d t : ℕ) :=
  increased p d t ∧ ∀ u > t, credits d u = credits d t → ¬ increased p d u

theorem same_first (l : t ≤ u) (c : credits d u = credits d t) :
    fees d u = fees d t := by
  unfold credits at c
  rw [add_fees,add_fees] at c
  have x : fees d t ≤ fees d u := card_le_card (trips_mono 1 d l)
  have y : fees (d+1) t ≤ fees (d+1) u := card_le_card (trips_mono 1 (d+1) l)
  omega

theorem same_gap (g : Gap d p t) (l : t ≤ u) (c : credits d u = credits d t) :
    Gap d p u := by
  have x := same_first l c
  constructor
  · apply mt (first _ _ _).mp
    rw [x]
    intro m
    have b : bill p d t ≤ bill p d u :=
      Nat.mul_le_mul_left _ (card_le_card (activations_mono 1 (d+p) l))
    exact g.1 ((first _ _ _).mpr (b.trans m))
  intro m
  apply g.2
  change (p+1) * load2 p d t ≤ credits d t
  rw [← c]
  exact (Nat.mul_le_mul_left _ (card_le_card (activations_mono 2 (d+p) l))).trans m

theorem same_risk (h : AtRisk p d t) (l : t ≤ u) (c : credits d u = credits d t)
    (rise : increased p d u) : AtRisk p d u := by
  refine ⟨?_,rise,?_⟩
  · rw [same_first l c]
    exact h.1.trans_le (Nat.mul_le_mul_left _ (card_le_card (activations_mono 1 (d+p) l)))
  · unfold credits at c
    rw [c]
    exact h.2.2

theorem later_increase (l : t < u) (rise : increased p d u) :
    load2 p d t < load2 p d u :=
  lt_of_le_of_lt (card_le_card (activations_mono 2 (d+p) (show t ≤ u-1 by omega))) rise

/-- Select the last actual increase, even on a putative final infinite trip. -/
theorem last_exists (a : increased p d t) :
    ∃ u ≥ t, credits d u = credits d t ∧ LastIncrease p d u := by
  classical
  let cap := (p+1) * (4*(d+p+2)+4*(d+p+3))
  have bound (v : ℕ) : load2 p d v ≤ cap :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos p)).trans (peak_limit p d v)
  let P := fun n : ℕ => ∃ u ≥ t, credits d u = credits d t ∧ increased p d u ∧ cap - load2 p d u = n
  have ex : ∃ n, P n := ⟨_,t,le_rfl,rfl,a,rfl⟩
  obtain ⟨u,l,c,r,e⟩ := Nat.find_spec ex
  refine ⟨u,l,c,r,?_⟩
  intro v b f w
  have small := Nat.find_min' ex (show P (cap-load2 p d v) from ⟨v,by omega,f.trans c,w,rfl⟩)
  have := later_increase b w
  have := bound v
  omega

theorem last_unique (x : LastIncrease p d t) (y : LastIncrease p d u)
    (c : credits d u = credits d t) : t = u := by
  rcases lt_trichotomy t u with a | a | a
  · exact (x.2 u a c y.1).elim
  · exact a
  · exact (y.2 t a c.symm x.1).elim

theorem compressed (p d start : ℕ) :
    (∀ t > start, AtRisk p d t → Helps p d t) ↔
    (∀ t > start, AtRisk p d t → LastIncrease p d t → Helps p d t) := by
  refine ⟨fun h t l r _ => h t l r,?_⟩
  intro h t l r
  obtain ⟨u,b,c,f⟩ := last_exists (show increased p d t from r.2.1)
  have m := same_risk r b c f.1
  have y := (exact_shortage m.1).mpr (h u (by omega) m f)
  apply (exact_shortage r.1).mp
  change (p+1) * load2 p d t ≤ credits d t
  rw [← c]
  exact (Nat.mul_le_mul_left _ (card_le_card (activations_mono 2 (d+p) b))).trans y

theorem at_front (f : Frontier d p t) : increased p d t ↔ newOwner d p t := by
  have g : Frontier d p (t-1) := (frontier _ _ _).mpr
    (fun i b => (frontier _ _ _).mp f i (by omega))
  unfold increased load2 newOwner
  rw [(total_demand g).1,(total_demand g).2,(total_demand f).1,(total_demand f).2]

def exceptional (d p t : ℕ) := Gap d p t ∧ LastIncrease p d t

theorem critical_last (h : ∀ u, Gap d p u → Frontier d p u) :
    exceptional d p t ↔ critical d p t ∧
      ∀ u > t, critical d p u → credits d u ≠ credits d t := by
  constructor
  · rintro ⟨g,a,b⟩
    refine ⟨⟨g,(at_front (h _ g)).mp a⟩,?_⟩
    intro u l m c
    exact b u l c ((at_front (h _ m.1)).mpr m.2)
  rintro ⟨⟨g,a⟩,b⟩
  refine ⟨g,(at_front (h _ g)).mpr a,?_⟩
  intro u l c z
  have m := same_gap g l.le c
  exact b u l ⟨m,(at_front (h _ m)).mp z⟩ c

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
