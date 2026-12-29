import Fifth
import Flexible

/-! Recover the exact number of earlier home trips above each cut by a
single pass. The current trip is excluded until the following departure. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
open Fast (project)
def hit : List ℕ → ℕ → ℕ
| [], _ => 0
| a::_, 0 => a
| _::as, i+1 => hit as i

def credit : ℕ → List ℕ → List ℕ
| 0, L => L
| n+1, [] => 1 :: credit n []
| n+1, a::as => (a+1) :: credit n as

theorem hit_credit (n : ℕ) (L : List ℕ) (d : ℕ) :
    hit (credit n L) d = hit L d + if d < n then 1 else 0 := by
  induction n generalizing L d with
  | zero => simp [credit]
  | succ n ih =>
    cases L <;> cases d <;> simp [credit,hit,ih]

structure Book where
  s : Fast.State
  peak : ℕ
  prior : List ℕ

def idOf (s : Fast.State) := (s.c0+1)/2
def level (s : Fast.State) := Ant.norm (faceOf (project s))
def stepBook (b : Book) : Book :=
  let f := Fast.advance b.s
  let m := max b.peak (level b.s)
  if idOf b.s < idOf f then ⟨f,0,credit m b.prior⟩
  else ⟨f,m,b.prior⟩

def book : ℕ → Book
| 0 => ⟨Fast.run 0,0,[]⟩
| t+1 => stepBook (book t)

theorem state (t : ℕ) : (book t).s = Fast.run t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [book,stepBook,ih,Fast.run]; split <;> rfl

theorem number (t : ℕ) : idOf (book t).s = entries 0 t := by
  rw [state,Fast.starts_eq];rfl
theorem altitude (t : ℕ) : level (book t).s = row t := by
  rw [state,Fast.height_eq];rfl
theorem next (t : ℕ) : idOf (Fast.advance (book t).s) = entries 0 (t+1) := by
  rw [state,Fast.starts_eq];rfl

/-- A visit on the most recent trip, including the position at time t. -/
def Active (d t : ℕ) :=
  ∃ i ≤ t, d < row i ∧ entries 0 i = entries 0 t

theorem peak_spec (d t : ℕ) :
    d < (book t).peak ↔ ∃ i < t, d < row i ∧ entries 0 i = entries 0 t := by
  induction t with
  | zero => simp [book]
  | succ t ih =>
    simp only [book,stepBook,number,next,altitude]
    split
    · next a =>
      constructor
      · exact fun e => by cases e
      rintro ⟨i,h,_,e⟩
      have := rising 0 (show i ≤ t by omega)
      omega
    · next a =>
      have e : entries 0 t = entries 0 (t+1) := le_antisymm (rising 0 (by omega)) (by omega)
      simp only [lt_max_iff,ih,← e]
      constructor
      · rintro (⟨i,h,l,g⟩|l)
        · exact ⟨i,by omega,l,g⟩
        · exact ⟨t,by omega,l,rfl⟩
      rintro ⟨i,h,l,g⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with u|rfl
      · exact Or.inl ⟨i,u,l,g⟩
      · exact Or.inr l

theorem active_spec (d t : ℕ) :
    d < max (book t).peak (row t) ↔ Active d t := by
  rw [lt_max_iff,peak_spec]
  constructor
  · rintro (⟨i,h,l,g⟩|l)
    · exact ⟨i,h.le,l,g⟩
    · exact ⟨t,le_rfl,l,rfl⟩
  rintro ⟨i,h,l,g⟩
  rcases h.lt_or_eq with u|rfl
  · exact Or.inl ⟨i,u,l,g⟩
  · exact Or.inr l

theorem depart {d t : ℕ} (a : entries 0 t < entries 0 (t+1)) :
    (reached d (t+1)).card = (reached d t).card + if Active d t then 1 else 0 := by
  have prev (j : ℕ) (hj : j ∈ reached d t) : j < entries 0 t := by
    obtain ⟨i,v,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp v).2.2
  have incl : reached d (t+1) ⊆ insert (entries 0 t) (reached d t) := by
    intro j hj
    obtain ⟨i,m,rfl⟩ := mem_image.mp hj
    obtain ⟨r,g,h⟩ := mem_filter.mp m
    have u : i ≤ t := by have := mem_range.mp r;by_contra! e;exact h.not_ge (rising 0 e)
    rcases (rising 0 u).lt_or_eq with x|x
    · exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),g,x⟩,rfl⟩)
    · exact mem_insert.mpr (Or.inl x)
  have iff : entries 0 t ∈ reached d (t+1) ↔ Active d t := by
    constructor
    · intro m
      obtain ⟨i,v,e⟩ := mem_image.mp m
      obtain ⟨r,g,h⟩ := mem_filter.mp v
      exact ⟨i,by by_contra! k;exact h.not_ge (rising 0 k),g,e⟩
    rintro ⟨i,r,g,e⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),g,by omega⟩,e⟩
  split
  · next h =>
    rw [show reached d (t+1) = insert (entries 0 t) (reached d t) from
      Subset.antisymm incl (insert_subset (iff.mpr h) (reaches_mono d (by omega))),
      card_insert_of_notMem (fun e => (prev _ e).false)]
  · next h =>
    have sub : reached d (t+1) ⊆ reached d t := by
      intro j m
      rcases mem_insert.mp (incl m) with rfl|g
      · exact False.elim (h (iff.mp m))
      · exact g
    rw [Subset.antisymm sub (reaches_mono d (by omega)),Nat.add_zero]

theorem balance (d t : ℕ) : hit (book t).prior d = (reached d t).card := by
  induction t with
  | zero => simp [book,hit,reached,Finset.filter_singleton]
  | succ t ih =>
    simp only [book,stepBook,number,next,altitude]
    split
    · next a => simp only [hit_credit,active_spec,ih,depart a]
    · next a =>
      rw [← same_supply d (Nat.le_succ t) (le_antisymm (rising 0 (Nat.le_succ t)) (le_of_not_gt a))]
      exact ih

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
