import Adjacent

/-! An empty intervening shell really is a frontier. The walk cannot have
already visited a more distant face. This gives an exact accounting at
the exceptional starts without any hypothesis on the exterior. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
variable {d p t i : ℕ}

theorem crossed (l : i ≤ t) (v : d+1 < row i) :
    0 < (activations 1 d t).card := by
  obtain ⟨j,b,r,g⟩ := used_ring (d:=d+1) (i:=i) (by omega)
  have turned := (phase_at (z:=point j) rfl).mp g
  have a : 3 < pixel t (point j) := by
    have e := tick (point j) j
    rw [ite_eq_left rfl] at e
    have := mono (point j) (show j+1 ≤ t by omega)
    omega
  have k : point j ∈ thirds 0 t := by
    change shell (point j) = d+1+1 at r
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩,by omega⟩,a⟩
  have u : owner (point j) ∈ (leaders 0 t).image owner := by
    rw [cover_leaders];exact mem_image_of_mem owner k
  obtain ⟨z,m,o⟩ := mem_image.mp u
  have c : shell z = d+1+1 := by rw [← owner_eq z,o,owner_eq];exact r
  exact card_pos.mpr ⟨z,in_band.mpr ⟨m,by omega,by omega⟩⟩

theorem visited {z : P} (m : z ∈ leaders d t) :
    ∃ i ≤ t, row i = shell z := by
  have k := (mem_filter.mp (mem_filter.mp m).1).2
  obtain ⟨i,a,e,c⟩ := read_site (by decide) k
  have b := (read_spec k).1
  have sw : switch i := by
    unfold switch phase
    change 3 ≤ pixel i (point i) % 5
    rw [e,c]
  have r : ringAt i = shell z := by rw [ringAt,e]
  rcases across sw with h|h
  · exact ⟨i,by omega,h.1.trans r⟩
  · exact ⟨i+1,by omega,h.2.trans r⟩

theorem empty_iff (d t : ℕ) : (activations 1 d t).card = 0 ↔ ∀ i ≤ t, row i ≤ d+1 := by
  constructor
  · intro m i l
    exact le_of_not_gt fun v => by have := crossed l v; omega
  intro h
  by_contra! u
  obtain ⟨z,m⟩ := card_pos.mp (Nat.pos_of_ne_zero u)
  obtain ⟨a,g,_⟩ := in_band.mp m
  obtain ⟨i,b,r⟩ := visited a
  exact g.not_ge (r ▸ h i b)

theorem frontier (d p t : ℕ) :
    Frontier d p t ↔ ∀ i ≤ t, row i ≤ d+p+3 := empty_iff _ _

theorem no_outer (h : Frontier d p t) : leaders (d+p+2) t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z a
  obtain ⟨i,b,r⟩ := visited a
  have f := (lead_cut _).mp a
  have := (frontier _ _ _).mp h i b
  exact f.2.not_ge (by omega)

theorem no_further (h : Frontier d p t) : reached (d+p+3) t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro j a
  obtain ⟨i,m,_⟩ := mem_image.mp a
  obtain ⟨b,r,_⟩ := mem_filter.mp m
  exact r.not_ge ((frontier _ _ _).mp h i (Nat.le_of_lt_succ (mem_range.mp b)))

theorem total_demand (h : Frontier d p t) :
    (activations 2 (d+p) t).card = (leaders (d+p) t).card ∧
    (activations 3 (d+p) t).card = (leaders (d+p) t).card := by
  have e : leaders (d+p+3) t = ∅ := by
    have m := inside (t:=t) (show d+p+2 ≤ d+p+3 by omega)
    rw [no_outer h] at m
    exact Subset.antisymm m (empty_subset _)
  simp [activations,no_outer h,e]

theorem all_faces (h : Frontier d p t) (ok : OK 3 d p t) :
    (p+1) * (leaders (d+p) t).card ≤ (reached d t).card := by
  rw [← (total_demand h).2]
  exact ok.trans (show (trips 3 d t).card ≤ (reached d t).card from card_le_card sdiff_subset)

/-- At a double shortfall on the frontier, all remaining demand is
exactly the shortfall at width two. -/
theorem frontier_price (h : Frontier d p t) (g : Gap d p t) :
    OK 3 d p t ↔
    (p+1) * (leaders (d+p) t).card - (trips 2 d t).card ≤ fees (d+2) t := by
  have j := g.2
  unfold OK PaidBand at j ⊢
  rw [(total_demand h).1] at j
  rw [(total_demand h).2]
  have := split_supply 2 d t
  have := split_supply 3 d t
  have v := split_supply 1 (d+2) t
  rw [show d+2+1=d+3 by rfl] at v
  unfold fees
  simp only [Nat.add_zero] at *
  omega

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
