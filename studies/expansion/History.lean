import Pumping
import Rates

namespace StripMotion
open StripGeometry

/-- List of distinct physical positions through the last landing. -/
def history (w : Word) : Nat → List Cell
  | 0 => [location w 0]
  | t+1 => let l := history w t
           let z := location w (t+1)
           if z ∈ l then l else z :: l

def area (w : Word) (t : Nat) := (history w t).length
def dist (z : Cell) := max z.1.natAbs z.2.natAbs
def radius (w : Word) : Nat → Nat
  | 0 => dist (location w 0)
  | t+1 => max (radius w t) (dist (location w (t+1)))

variable {w : Word} {t i : Nat} {z : Cell}

theorem distinct (w : Word) (t : Nat) : (history w t).Nodup := by
  induction t with
  | zero => simp [history]
  | succ t ih =>
    simp only [history]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem visited : z ∈ history w t ↔ ∃ i, i ≤ t ∧ location w i = z := by
  induction t with
  | zero => simp [history,eq_comm]
  | succ t ih =>
    have h : z ∈ history w (t+1) ↔ z ∈ history w t ∨ z = location w (t+1) := by
      simp only [history]
      split
      · simp only [iff_self_or]
        rintro rfl
        assumption
      · simp [or_comm]
    rw [h, ih]
    constructor
    · rintro (⟨j,hj,e⟩|rfl)
      · exact ⟨j,by omega,e⟩
      · exact ⟨t+1,by omega,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases e : j = t+1
      · right; rw [e]
      · exact Or.inl ⟨j,by omega,rfl⟩

theorem radius_bound {b : Nat} :
    radius w t ≤ b ↔ ∀ i, i ≤ t → dist (location w i) ≤ b := by
  induction t with
  | zero => simp [radius]
  | succ t ih =>
    rw [radius, Nat.max_le, ih]
    constructor
    · rintro ⟨g,h⟩ i hi
      by_cases e : i = t+1
      · rw [e]; exact h
      · exact g i (by omega)
    · intro g
      exact ⟨fun i h => g i (by omega),g _ (by omega)⟩

def rawAt (w : Word) (t : Nat) := run (raw w.cyclic) blank t

theorem physical (w : Word) (t : Nat) : location w t = (rawAt w t).head.loc := by
  have proj : w.project blank = blank := by simp [blank,Word.project]
  unfold location rawAt
  rw [← proj, ← Word.run_project]
  rfl

/-- Raw counters record departures. The terminal cell at time t
need not have been read yet. Modular paint is never used as history. -/
theorem departed : 0 < (rawAt w t).tape z ↔ ∃ i, i < t ∧ location w i = z := by
  induction t with
  | zero => simp [rawAt,run,blank]
  | succ t ih =>
    have e : rawAt w (t+1) = step (raw w.cyclic) (rawAt w t) := by
      unfold rawAt
      rw [run_add]
      rfl
    rw [e]
    simp only [step,raw,write,← physical]
    split
    · rename_i h
      exact iff_of_true (by omega) ⟨t,by omega,h.symm⟩
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨i,hi,he⟩; exact ⟨i,by omega,he⟩
      · rintro ⟨i,hi,rfl⟩
        have ne : i ≠ t := by intro eq; exact h (congrArg _ eq)
        exact ⟨i,by omega,rfl⟩

theorem grows (h : 0 < (rawAt w i).tape z) (le : i ≤ t) :
    0 < (rawAt w t).tape z := by
  obtain ⟨j,hj,e⟩ := departed.mp h
  exact departed.mpr ⟨j,by omega,e⟩

def box (s : Nat) : List Cell :=
  (List.range (2*s)).flatMap fun (i : Nat) =>
    (List.range (2*s)).map fun (j : Nat) => ((i:Int)-s,(j:Int)-s)

theorem box_distinct (s : Nat) : (box s).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro x y h
    simp only [ne_eq,Prod.mk.injEq]
    omega
  · apply List.Pairwise.imp _ List.nodup_range
    intro x y h u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    simp only [ne_eq,Prod.mk.injEq]
    omega

theorem box_length (s : Nat) : (box s).length = 2*s*(2*s) := by
  have f (l : List Nat) : (l.flatMap fun (i : Nat) =>
      (List.range (2*s)).map fun (j : Nat) => ((i:Int)-s,(j:Int)-s)).length = l.length*(2*s) := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,
        List.length_map,List.length_range,ih]; rw [Nat.succ_mul l.length,Nat.add_comm]
  unfold box; rw [f,List.length_range]

theorem in_box {s : Nat} : z ∈ box s ↔
    -(s:Int) ≤ z.1 ∧ z.1 < s ∧ -(s:Int) ≤ z.2 ∧ z.2 < s := by
  constructor
  · intro h
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    simp only [List.mem_range] at hi hj
    dsimp; omega
  · intro h
    exact List.mem_flatMap.mpr ⟨(z.1+s).toNat,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨(z.2+s).toNat,List.mem_range.mpr (by omega),
      Prod.ext (by dsimp; omega) (by dsimp; omega)⟩⟩

end StripMotion
