import Necessary
/-! Exact end-of-excursion test, including the necessary liveness hypothesis.
All statements are about the actual LLRRL trajectory. No bound on trip length. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset Filter
open scoped Classical
variable {s t d : ℕ}

def Last (t : ℕ) : Prop := entries 0 t < entries 0 (t+1)
def Renew : Prop := ∀ s, ∃ u ≥ s, Last u

theorem last_home (h : Last t) : row t = 0 ∧ row (t+1) = 1 := by
  unfold Last at h
  rw [outward_step] at h
  split at h
  · assumption
  · omega

theorem same_supply (d : ℕ) (st : s ≤ t) (e : entries 0 s = entries 0 t) :
    reached d s = reached d t := by
  apply Subset.antisymm (reaches_mono d st)
  intro j m
  obtain ⟨i,a,rfl⟩ := mem_image.mp m
  obtain ⟨_,h,g⟩ := mem_filter.mp a
  rw [← e] at g
  have k := lt_of_not_ge fun p => g.not_ge (rising 0 p)
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),h,g⟩,rfl⟩

theorem last_in (a : entries 0 s < entries 0 t) :
    ∃ u ≥ s, u < t ∧ Last u ∧ entries 0 s = entries 0 u := by
  induction t with
  | zero => have := rising 0 (Nat.zero_le s);omega
  | succ t ih =>
    by_cases h : entries 0 s < entries 0 t
    · obtain ⟨u,b,c,m,v⟩ := ih h
      exact ⟨u,b,by omega,m,v⟩
    have k : s ≤ t := le_of_not_gt fun p => a.not_ge (rising 0 p)
    have := rising 0 k
    exact ⟨t,k,by omega,show entries 0 t < entries 0 (t+1) by omega,by omega⟩

theorem renew_of_often (h : ∃ᶠ t in atTop, Allow 2 d t ∨ Enough d t) : Renew := by
  intro s
  obtain ⟨t,a,r⟩ := (h.and_eventually (unbounded_R.eventually
    (eventually_gt_atTop (d+5+entries 0 s)))).exists
  have := radius_cost a
  have := previous d t
  obtain ⟨u,b,_,m,_⟩ := last_in (t:=t) (s:=s) (by omega)
  exact ⟨u,b,m⟩

theorem last_for (r : Renew) (s : ℕ) : ∃ t ≥ s, Last t ∧ entries 0 s = entries 0 t := by
  obtain ⟨j,b,m⟩ := r s
  obtain ⟨t,a,_,c,k⟩ := last_in ((rising 0 b).trans_lt m)
  exact ⟨t,a,c,k⟩

theorem check_exact (d : ℕ) :
    (∀ t, Allow 2 d t) ↔ Renew ∧ ∀ t, Last t → Allow 2 d t := by
  constructor
  · intro h
    exact ⟨renew_of_often (d:=d) (Eventually.frequently
      (Eventually.of_forall fun t => Or.inl (h t))),fun t _ => h t⟩
  rintro ⟨r,h⟩ s
  obtain ⟨t,a,m,k⟩ := last_for r s
  unfold Allow
  rw [same_supply d a k]
  exact (card_le_card (leaders_mono _ a)).trans (h t m)

theorem check_shift (d : ℕ) :
    (∀ t, Enough d t) ↔ Renew ∧ ∀ t, Last t → Enough d t := by
  constructor
  · intro h
    exact ⟨renew_of_often (d:=d) (Eventually.frequently
      (Eventually.of_forall fun t => Or.inr (h t))),fun t _ => h t⟩
  rintro ⟨r,h⟩ s
  obtain ⟨t,a,m,k⟩ := last_for r s
  unfold Enough
  rw [same_supply d a k]
  exact (Nat.mul_le_mul_left 2 (card_le_card (leaders_mono _ a))).trans (h t m)


theorem later_high (s d : ℕ) : ∃ i ≥ s, d < row i := by
  obtain ⟨t,v⟩ := (unbounded_R.eventually (eventually_gt_atTop (d+2+s))).exists
  have a := reach (d+1) t
  have k : s < H (d+1) t := by omega
  unfold H Window.windowTime at k
  by_contra! m
  have e : (range t).filter (fun i => faceOf (w i) ∈ outside (d+1)) ⊆ range s := by
    intro i g
    have u : d+1 ≤ row i := (mem_filter.mp g).2
    exact mem_range.mpr (lt_of_not_ge fun v => by have := m i v;omega)
  have c := card_le_card e
  rw [card_range] at c
  exact k.not_ge c

theorem renewal_depths : Renew ↔ ∀ s d, ∃ t, ∃ h ∈ reached d t, entries 0 s < h := by
  constructor
  · intro r s d
    obtain ⟨u,a,h⟩ := r s
    obtain ⟨i,b,k⟩ := later_high (u+1) d
    obtain ⟨j,c,f⟩ := r i
    have e := (rising 0 c).trans_lt f
    exact ⟨j+1,entries 0 i,mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr (by omega),k,e⟩,rfl⟩,((rising 0 a).trans_lt h).trans_le (rising 0 b)⟩
  · intro v s
    obtain ⟨t,_,m,k⟩ := v s 0
    obtain ⟨i,a,rfl⟩ := mem_image.mp m
    obtain ⟨u,l,_,h,_⟩ := last_in k
    exact ⟨u,l,h⟩

end TurmiteLean.Highways.PhaseOne.Returns.Home
