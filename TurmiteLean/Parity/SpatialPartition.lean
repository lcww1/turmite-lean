import TurmiteLean.Parity.SpatialCancellation

/-! Verify the last-cut recurrence used for adaptive spatial partitions.
Indices are offsets from an arbitrary first eligible slot. Empty positions
still count towards the permitted interval length. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges

/-- A partition of [0,j) into consecutive intervals, with its total cost. -/
inductive PartitionCost (w : Nat) (cost : Nat → Nat → Nat) : Nat → Nat → Prop
  | empty : PartitionCost w cost 0 0
  | snoc {i j p} (previous : PartitionCost w cost i p) (lt : i < j) (fits : j-i ≤ w) :
      PartitionCost w cost j (p + cost i j)

/-- At each positive endpoint the value is one candidate and no candidate
is cheaper. Only the entries up to the requested endpoint are required. -/
structure LastCut (w n : Nat) (cost : Nat → Nat → Nat) (D : Nat → Nat) : Prop where
  zero : D 0 = 0
  chosen : ∀ j, 0 < j → j ≤ n → ∃ i, i < j ∧ j-i ≤ w ∧ D j = D i + cost i j
  least : ∀ i j, i < j → j ≤ n → j-i ≤ w → D j ≤ D i + cost i j

theorem LastCut.optimal {w n : Nat} {cost : Nat → Nat → Nat} {D : Nat → Nat}
    (h : LastCut w n cost D) :
    PartitionCost w cost n (D n) ∧ ∀ p, PartitionCost w cost n p → D n ≤ p := by
  have witness (j : Nat) (hj : j ≤ n) : PartitionCost w cost j (D j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases hz : j = 0
      · rw [hz,h.zero]; exact .empty
      obtain ⟨i,lt,fit,eq⟩ := h.chosen j (by omega) hj
      rw [eq]
      exact .snoc (ih i lt (by omega)) lt fit
  have lower {j p : Nat} (path : PartitionCost w cost j p) (hj : j ≤ n) : D j ≤ p := by
    induction path with
    | empty => exact Nat.le_of_eq h.zero
    | snoc _ lt fit ih =>
      exact Nat.le_trans (h.least _ _ lt hj fit) (Nat.add_le_add_right (ih (by omega)) _)
  exact ⟨witness n (Nat.le_refl _),fun _ path => lower path (Nat.le_refl _)⟩

def slotPrefix (S : List Cell) (base : Int) (j : Nat) : List Cell :=
  S.filter fun c => decide (slot c < base+(j : Int))

def slotInterval (S : List Cell) (base : Int) (i j : Nat) : List Cell :=
  (slotPrefix S base j).filter fun c => !(decide (slot c < base+(i : Int)))

def intervalCost (start : SymbolField) (S : List Cell) (k : LineKey)
    (t : List Event) (base : Int) (i j : Nat) : Nat :=
  completionWidth start (slotInterval S base i j) k t

private theorem cut (S : List Cell) (base : Int) (i j : Nat) (lt : i < j) :
    (slotPrefix S base i ++ slotInterval S base i j).Perm (slotPrefix S base j) := by
  have h := List.filter_append_perm (fun c => decide (slot c < base+(i : Int))) (slotPrefix S base j)
  have eq : (slotPrefix S base j).filter (fun c => decide (slot c < base+(i : Int))) =
      slotPrefix S base i := by
    unfold slotPrefix
    rw [List.filter_filter]
    congr 1
    funext x
    simp
    omega
  rw [eq] at h
  exact h

/-- Recover a concrete grouping of sites of exactly the computed cost.
Empty slots are allowed, including at the boundaries. -/
theorem LastCut.groups (start : SymbolField) (S : List Cell) (k : LineKey)
    (t : List Event) (base : Int) (w n : Nat) (D : Nat → Nat)
    (extent : ∀ c ∈ S, base ≤ slot c ∧ slot c < base+(n : Int))
    (h : LastCut w n (intervalCost start S k t base) D) :
    ∃ gs : List (List Cell), gs.flatten.Perm S ∧ (∀ G ∈ gs, Fits w G) ∧
      (gs.map fun G => completionWidth start G k t).sum = D n := by
  have recover {j p : Nat} (path : PartitionCost w (intervalCost start S k t base) j p) :
      ∃ gs : List (List Cell), gs.flatten.Perm (slotPrefix S base j) ∧
        (∀ G ∈ gs, Fits w G) ∧
        (gs.map fun G => completionWidth start G k t).sum = p := by
    induction path with
    | empty =>
      have eq : slotPrefix S base 0 = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro c hc
        obtain ⟨mem,lt⟩ := List.mem_filter.mp hc
        have := (extent c mem).1
        simp at lt
        omega
      rw [eq]
      exact ⟨[],.refl _,by simp,rfl⟩
    | @snoc i j p _ lt fit ih =>
      obtain ⟨gs,perm,prior,price⟩ := ih
      let G := slotInterval S base i j
      refine ⟨gs++[G],?_,?_,?_⟩
      · simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
        exact (perm.append_right G).trans (cut S base i j lt)
      · intro A mem
        rcases List.mem_append.mp mem with old|last
        · exact prior A old
        · rw [List.mem_singleton.mp last]
          refine ⟨base+(i : Int),?_⟩
          intro c hc
          simp [G,slotInterval,slotPrefix] at hc
          omega
      · simp [List.sum_append,price,G,intervalCost]
  have full : slotPrefix S base n = S := by
    exact List.filter_eq_self.mpr fun c hc => decide_eq_true (extent c hc).2
  simpa only [full] using recover h.optimal.1

/-- For the true prefix ranges, a solution of the local recurrence bounds
the whole line. S can be restricted to just the active sites on this line. -/
theorem width_le_lastCut (start : SymbolField) (S : List Cell) (k : LineKey)
    (t : List Event) (base : Int) (w n : Nat) (D : Nat → Nat)
    (extent : ∀ c ∈ S, base ≤ slot c ∧ slot c < base+(n : Int))
    (h : LastCut w n (intervalCost start S k t base) D) :
    completionWidth start S k t ≤ D n := by
  obtain ⟨gs,perm,_,price⟩ := LastCut.groups start S k t base w n D extent h
  exact Nat.le_trans (width_le_groups start S k t gs perm) (Nat.le_of_eq price)

/-- Sum the independent last-cut tests, using a common spatial bounding
interval. Cells on other lines have zero weight on k. -/
theorem completionRange_le_lastCuts (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (t : List Event) (base : Int) (w n : Nat)
    (D : LineKey → Nat → Nat) (extent : ∀ c ∈ S, base ≤ slot c ∧ slot c < base+(n : Int))
    (h : ∀ k ∈ ks, LastCut w n (intervalCost start S k t base) (D k)) :
    completionRange start S ks t ≤ (ks.map fun k => D k n).sum := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    exact Nat.add_le_add
      (width_le_lastCut start S k t base w n (D k) extent (h k (by simp)))
      (ih fun j hj => h j (by simp [hj]))

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges
