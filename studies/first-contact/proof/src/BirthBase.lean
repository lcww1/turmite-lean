import OldTrips
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
noncomputable def shellOne (j t : ℕ) := (activations 1 (j+1) t).card
namespace BeforeOpening

/-! An entirely pre-move description of an activation. The phase-one
pixel is one plus the number of past reads. Hence equality to 3 means
that the very next move will read the site for the third time. -/
def Birth (j t : ℕ) :=
  shell (point t) = j+3 ∧ pixel t (point t) = 3 ∧
    owner (point t) ∉ (thirds 0 t).image owner

variable {j t : ℕ} {z : P}
theorem third_earlier (m : z ∈ thirds 0 (t+1)) (k : 3 < pixel t z) :
    z ∈ thirds 0 t := by
  obtain ⟨i,g,e,_⟩ := read_site (by decide) k
  have l := (read_spec k).1
  have r := (mem_filter.mp (mem_filter.mp m).1).2
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),e⟩,r⟩,k⟩

theorem fresh (m : z ∈ activations 1 (j+1) (t+1))
    (o : z ∉ activations 1 (j+1) t) : z = point t ∧ Birth j t := by
  obtain ⟨c,l,u⟩ := in_band.mp m
  obtain ⟨a,h⟩ := mem_filter.mp c
  have b : pixel t z ≤ 3 := by
    by_contra! k
    exact o (in_band.mpr ⟨mem_filter.mpr ⟨third_earlier a k,
      fun v r => h v (thirds_mono _ (Nat.le_succ t) r)⟩,l,u⟩)
  have p := (mem_filter.mp a).2
  have r := read_spec p
  rw [tick] at p
  have e : z = point t := by split at p <;> omega
  rw [ite_eq_left e] at p
  refine ⟨e,?_⟩
  unfold Birth
  rw [← e]
  refine ⟨by omega,by omega,?_⟩
  intro v
  obtain ⟨w,g,q⟩ := mem_image.mp v
  have a1 := h w (thirds_mono _ (Nat.le_succ t) g) q
  have a2 := (read_spec (mem_filter.mp g).2).1
  have a3 := mono z (a1.trans a2)
  omega

theorem add_one (h : Birth j t) :
    activations 1 (j+1) (t+1) = insert (point t) (activations 1 (j+1) t) ∧
    point t ∉ activations 1 (j+1) t := by
  obtain ⟨l,c,u⟩ := h
  have a : point t ∈ thirds 0 (t+1) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr
      ⟨t,mem_range.mpr (by omega),rfl⟩,by omega⟩,?_⟩
    rw [tick,ite_eq_left rfl,c];omega
  have m : point t ∈ leaders 0 (t+1) := by
    apply mem_filter.mpr
    refine ⟨a,?_⟩
    intro w g e
    by_cases k : w = point t
    · subst w;exact le_rfl
    have b := (mem_filter.mp g).2
    rw [tick,ite_eq_right k,Nat.add_zero] at b
    exact (u (mem_image.mpr ⟨w,third_earlier g b,e⟩)).elim
  refine ⟨?_,fun z => u (mem_image_of_mem _ (mem_filter.mp (in_band.mp z).1).1)⟩
  ext v
  rw [mem_insert]
  constructor
  · intro g
    by_cases b : v ∈ activations 1 (j+1) t
    · exact Or.inr b
    exact Or.inl (fresh g b).1
  rintro (rfl|b)
  · exact in_band.mpr ⟨m,by omega,by omega⟩
  exact activations_mono _ _ (Nat.le_succ t) b

theorem increment (j t : ℕ) :
    shellOne j (t+1) = shellOne j t + if Birth j t then 1 else 0 := by
  unfold shellOne
  split
  next h => rw [(add_one h).1,card_insert_of_notMem (add_one h).2]
  next h =>
    have eq : activations 1 (j+1) (t+1) = activations 1 (j+1) t := by
      apply Subset.antisymm _ (activations_mono _ _ (Nat.le_succ t))
      intro z m
      by_contra b
      exact h (fresh m b).2
    rw [eq]
    rfl

theorem unchanged (h : Birth j t) (i : ℕ) : fees i (t+1) = fees i t := by
  have e : entries 0 t = entries 0 (t+1) := by
    apply le_antisymm (rising 0 (Nat.le_succ t))
    by_contra! m
    have a := (last_home m).1
    have b := incident t
    rw [ringAt,h.1] at b
    omega
  unfold fees trips
  rw [same_supply i (Nat.le_succ t) e,same_supply (i+1) (Nat.le_succ t) e]

#print axioms increment
#print axioms unchanged
end BeforeOpening
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
