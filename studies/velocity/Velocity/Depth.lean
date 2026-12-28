import Velocity.Records

/-! Counting retreat depths by the physical times of downward steps.
An assignment for index i is the first fall below B+i after hitting
B+i+b. Its landing level determines i, and its depth below the running
maximum determines the scale. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Finset

def Deep (x : ℕ → ℤ) (b t : ℕ) :=
  0 < t ∧ x t < x (t-1) ∧ ∃ u ≤ t, x t + b < x u

open scoped Classical in
noncomputable def depths (x : ℕ → ℤ) (T b : ℕ) :=
  (range (T+1)).filter (Deep x b)

variable {x : ℕ → ℤ} {T N b M : ℕ} {B : ℤ} {a : ℕ → ℕ}

theorem mem_depths {t : ℕ} : t ∈ depths x T b ↔ t ≤ T ∧ Deep x b t := by
  simp [depths,Nat.lt_succ_iff]

theorem depths_anti (x : ℕ → ℤ) (T b M : ℕ) :
    depths x T (b+M) ⊆ depths x T b := by
  intro t ht
  obtain ⟨le,p,q,u,hu,h⟩ := mem_depths.mp ht
  exact mem_depths.mpr ⟨le,p,q,u,hu,by omega⟩

theorem depth_budget (up : ∀ t, x (t+1) ≤ x t + 1) (T b : ℕ) :
    2*((depths x T b).card:ℤ) + x T ≤ x 0 + T := by
  classical
  induction T with
  | zero =>
    have zero : depths x 0 b = ∅ := by
      ext i
      simp only [mem_depths,Deep,notMem_empty,iff_false]
      omega
    simp [zero]
  | succ t ih =>
    have ne : t+1 ∉ depths x t b := fun h => by have := (mem_depths.mp h).1; omega
    by_cases down : Deep x b (t+1)
    · have eq : depths x (t+1) b = insert (t+1) (depths x t b) := by
        unfold depths
        rw [range_add_one,filter_insert,ite_eq_left down]
      have y : x (t+1) < x t := down.2.1
      rw [eq,card_insert_of_notMem ne]
      omega
    · have eq : depths x (t+1) b = depths x t b := by
        unfold depths
        rw [range_add_one,filter_insert,ite_eq_right down]
      rw [eq]
      have := up t
      omega

/-- Two matching records would replay unless the tape drops below the
cut. Take the first such retreat, avoiding any multiplicity from loitering. -/
theorem charge (r : Records x B T N a) (step : ∀ t, x t ≤ x (t+1)+1)
    {i j : ℕ} (ij : i < j) (top : j+b ≤ N) (near : j ≤ i+M)
    (fall : ∃ t, a (i+b) ≤ t ∧ t < a (j+b) ∧ x t < B+i) :
    ∃ t ∈ depths x T b \ depths x T (b+M), x t = B+i-1 := by
  let t := Nat.find fall
  have spec : a (i+b) ≤ t ∧ t < a (j+b) ∧ x t < B+i := Nat.find_spec fall
  obtain ⟨enter,early,below⟩ := spec
  have hit := r.hit (i+b) (by omega)
  have after : a (i+b) < t := by
    by_contra! h
    rw [show t = a (i+b) by omega] at below
    omega
  have prev : B+i ≤ x (t-1) := by
    by_contra! h
    exact Nat.find_min fall (m:=t-1) (show t-1 < t by omega) ⟨by omega,by omega,h⟩
  have d := step (t-1)
  rw [show t-1+1 = t by omega] at d
  have level : x t = B+i-1 := by omega
  refine ⟨t,mem_sdiff.mpr ⟨mem_depths.mpr ⟨?_,by omega,by omega,a (i+b),enter,by omega⟩,?_⟩,level⟩
  · have := r.bound (j+b)
    omega
  · intro h
    obtain ⟨_,_,_,u,le,higher⟩ := mem_depths.mp h
    have := r.before (j+b) top u (by omega)
    omega

theorem count_charges (r : Records x B T N a) (step : ∀ t, x t ≤ x (t+1)+1)
    (s : Finset ℕ) (falls : ∀ i ∈ s, ∃ j, i < j ∧ j+b ≤ N ∧ j ≤ i+M ∧
      ∃ t, a (i+b) ≤ t ∧ t < a (j+b) ∧ x t < B+i) :
    s.card + (depths x T (b+M)).card ≤ (depths x T b).card := by
  classical
  have ex : ∀ i ∈ s, ∃ t ∈ depths x T b \ depths x T (b+M), x t = B+i-1 := by
    intro i hi
    obtain ⟨j,ij,top,near,fall⟩ := falls i hi
    exact charge r step ij top near fall
  let pay (i : ℕ) := if h : i ∈ s then Classical.choose (ex i h) else 0
  have spec (i : ℕ) (hi : i ∈ s) :
      pay i ∈ depths x T b \ depths x T (b+M) ∧ x (pay i) = B+i-1 := by
    unfold pay
    rw [dite_eq_left hi]
    exact Classical.choose_spec (ex i hi)
  have le : s.card ≤ (depths x T b \ depths x T (b+M)).card := by
    refine card_le_card_of_injOn pay (fun i hi => (spec i hi).1) ?_
    intro i hi j hj same
    have left := (spec i hi).2
    have right := (spec j hj).2
    rw [same] at left
    omega
  exact (Nat.add_le_add_right le _).trans_eq
    (card_sdiff_add_card_eq_card (depths_anti x T b M))

end TurmiteLean.Highways.Velocity
