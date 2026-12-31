import Companion.Sampling

/-! From nonempty intersections to counts of records with a specified
membership pattern or multiplicity. Use any finite ambient list at each k.
A list without duplicates gives ordinary cardinalities. -/
namespace TurmiteLean.CornerCounts

/-- The formula for positive multipliers, with coefficient bounds. -/
def Regular (f : ℕ → ℚ) : Prop :=
  ∃ a b c d : ℤ, ∀ k : ℕ, 0 < k →
    f k = formula ((a:ℚ)/2) ((b:ℚ)/2) ((c:ℚ)/2) d k

theorem Regular.zero : Regular (fun _ => 0) := by
  refine ⟨0,0,0,0,fun k _ => ?_⟩
  simp [formula]

theorem Regular.combine {f g h u : ℕ → ℚ}
    (F : Regular f) (G : Regular g) (H : Regular h) (e : ∀ k, u k = f k + g k - h k) :
    Regular u := by
  obtain ⟨a,b,c,d,F⟩ := F
  obtain ⟨i,j,l,m,G⟩ := G
  obtain ⟨v,w,x,y,H⟩ := H
  refine ⟨a+i-v,b+j-w,c+l-x,d+m-y,fun k hk => ?_⟩
  rw [e k,F k hk,G k hk,H k hk]
  unfold formula
  push_cast
  split_ifs <;> ring

theorem Regular.predict {f : ℕ → ℚ} (F : Regular f) {k : ℕ} (hk : 0 < k) :
    let a := (f 5 - f 1)/4
    let b := f 1 - a
    f k = formula a b (f 2 - 2*a - b) (f 3 - 3*a - b) k := by
  obtain ⟨a,b,c,d,h⟩ := F
  dsimp only
  rw [h k hk,h 1 (by decide),h 2 (by decide),h 3 (by decide),h 5 (by decide)]
  exact (congrFun (four_counts _ _ _ _) k).symm

variable {α ι : Type} (S : ι → ℕ → α → Bool)

/-- A signature contributes at most one copy of a given record before weighting. -/
def cut (X : ℕ → List α) (i : ι) (k : ℕ) := (X k).filter (S i k)
def part (X : ℕ → List α) : List ι → (ℕ → List α)
  | [] => X
  | i :: L => part (cut S X i) L

def size (X : ℕ → List α) (k : ℕ) : ℚ := (X k).length
def Intersections (X : ℕ → List α) : Prop :=
  ∀ i L, Regular (size (part S (cut S X i) L))

def counted (X : ℕ → List α) (L : List ι) (P : List ι → Bool) (k : ℕ) : ℚ :=
  ((X k).filter fun z => P (L.filter fun i => S i k z)).length

theorem split_count (X : ℕ → List α) (i : ι) (L : List ι) (P : List ι → Bool) (k : ℕ) :
    counted S X (i :: L) P k =
    counted S X L P k + counted S (cut S X i) L (fun t => P (i::t)) k -
      counted S (cut S X i) L P k := by
  unfold counted cut
  generalize X k = xs
  induction xs with
  | nil => simp
  | cons z xs ih =>
    cases h : S i k z
    · simp only [List.filter_cons,h,Bool.false_eq_true,ite_false] at *
      split <;> (try simp only [List.length_cons,Nat.cast_add,Nat.cast_one]) <;> linarith
    · simp only [List.filter_cons,h,ite_true] at *
      split_ifs <;> (try simp only [List.length_cons,Nat.cast_add,Nat.cast_one]) <;> linarith

/-- Remove a single test, then correct its value on the intersection. -/
theorem membership_counts (X : ℕ → List α) (L : List ι) (P : List ι → Bool)
    (h : Intersections S X) (base : P [] = true → Regular (size X)) :
    Regular (counted S X L P) := by
  induction L generalizing X P with
  | nil =>
    cases e : P [] with
    | false =>
      have z : counted S X [] P = fun _ => 0 := by funext k; simp [counted,e]
      rw [z]
      exact Regular.zero
    | true =>
      have z : counted S X [] P = size X := by funext k; simp [counted,size,e]
      rw [z]
      exact base e
  | cons i L ih =>
    have restricted : Intersections S (cut S X i) := fun j J => h i (j :: J)
    have small : Regular (size (cut S X i)) := h i []
    exact (ih X P h base).combine
      (ih (cut S X i) (fun t => P (i::t)) restricted (fun _ => small))
      (ih (cut S X i) P restricted (fun _ => small)) (split_count S X i L P)

theorem distinct_records (X : ℕ → List α) (L : List ι) (h : Intersections S X) :
    Regular (counted S X L (fun t => !t.isEmpty)) :=
  membership_counts S X L _ h (by simp)

theorem multiplicity (X : ℕ → List α) (L : List ι) (weight : ι → ℕ)
    {m : ℕ} (pos : 0 < m) (h : Intersections S X) :
    Regular (counted S X L (fun t => (t.map weight).sum == m)) :=
  membership_counts S X L _ h (by simp [Ne.symm (Nat.ne_of_gt pos)])

namespace Parallel

/-- Sample indices on a long diagonal shared with its first or second unit half. -/
def half (second : Bool) (k : ℕ) : List ℕ :=
  (List.range k).filter fun m => if second then decide (k ≤ 2*m) else decide (2*m < k)

theorem sample (second : Bool) (k m : ℕ) :
    m ∈ half second k ↔ m < k ∧ ∃ r : ℕ, r < k ∧ 2*m = (if second then k else 0) + r := by
  cases second <;> simp [half]
  intro h0
  constructor
  · intro h
    exact ⟨2*m-k,by omega,by omega⟩
  · rintro ⟨r,h,e⟩
    omega

theorem lengths (k : ℕ) :
    (half false k).length = (k+1)/2 ∧ (half true k).length = k/2 := by
  let a := (k+1)/2
  let b := k/2
  let A := List.range a
  let B := (List.range b).map (fun x => a+x)
  have eq : List.range k = A ++ B := by
    rw [show k = a+b by unfold a b; omega]
    exact List.range_add
  have left (z : ℕ) (h : z ∈ A) : 2*z < k := by
    have hz := List.mem_range.mp h
    unfold a at hz
    omega
  have right (z : ℕ) (h : z ∈ B) : k ≤ 2*z := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    unfold a
    omega
  have h1 : half false k = A := by
    simp only [half,eq,List.filter_append,Bool.false_eq_true,ite_false]
    rw [List.filter_eq_self.mpr (fun z hz => decide_eq_true (left z hz)),
      List.filter_eq_nil_iff.mpr (fun z hz => by simp [Nat.not_lt.mpr (right z hz)]),
      List.append_nil]
  have h2 : half true k = B := by
    simp only [half,eq,List.filter_append,ite_true]
    rw [List.filter_eq_nil_iff.mpr (fun z hz => by simp [Nat.not_le.mpr (left z hz)]),
      List.filter_eq_self.mpr (fun z hz => decide_eq_true (right z hz)),List.nil_append]
  simp [h1,h2,A,B,a,b]

theorem counts (second : Bool) : Regular (size (half second)) := by
  cases second
  · refine ⟨1,1,-1,0,fun k _ => ?_⟩
    simp only [size,(lengths k).1,formula]
    by_cases h : 2 ∣ k
    · rw [ite_eq_left h]
      have e : 2*((k+1)/2) = k := by omega
      have g : 2*((((k+1)/2 : ℕ)):ℚ) = k := by exact_mod_cast e
      simp only [Int.cast_one,Int.cast_zero,Int.cast_neg,ite_self]
      linarith
    · rw [ite_eq_right h]
      have e : 2*((k+1)/2) = k+1 := by omega
      have g : 2*((((k+1)/2 : ℕ)):ℚ) = (k:ℚ)+1 := by exact_mod_cast e
      simp only [Int.cast_one,Int.cast_zero,ite_self]
      linarith
  · refine ⟨1,-1,1,0,fun k _ => ?_⟩
    simp only [size,(lengths k).2,formula]
    by_cases h : 2 ∣ k
    · rw [ite_eq_left h]
      have e : 2*(k/2) = k := by omega
      have g : 2*(((k/2 : ℕ)):ℚ) = k := by exact_mod_cast e
      simp only [Int.cast_one,Int.cast_zero,Int.cast_neg,ite_self]
      linarith
    · rw [ite_eq_right h]
      have e : 2*(k/2)+1 = k := by omega
      have g : 2*(((k/2 : ℕ)):ℚ)+1 = k := by exact_mod_cast e
      simp only [Int.cast_one,Int.cast_zero,Int.cast_neg,ite_self]
      linarith

end Parallel

end TurmiteLean.CornerCounts
