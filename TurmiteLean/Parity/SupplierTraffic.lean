import TurmiteLean.Parity.SupplierPorts

/-! A count at x above the number of occupied lap pieces forces
traffic on each side of x, up to one clock of endpoint slack. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread

def occupiedAt (x : Cell) (b : List Event) := decide (exits x b ≠ [])

private def shifted (σ : SymbolField) (x : Cell) (d : Side) (t : Nat) :=
  let z := neighbour x d
  if entryB (oddColour x) d then departureCount σ 0 (t-1) z + min t 1
  else departureCount σ 0 (t+1) z

private theorem mono (σ : SymbolField) (x : Cell) (d : Side) (t : Nat) :
    shifted σ x d t ≤ shifted σ x d (t+1) := by
  have incr (u : Nat) : departureCount σ 0 u (neighbour x d) ≤
      departureCount σ 0 (u+1) (neighbour x d) := by
    rw [departureCount_add]; omega
  simp only [shifted,Nat.add_sub_cancel]
  split
  · cases t
    · simp
    · rename_i k
      have := incr k
      simp
      omega
  · exact incr _

private theorem rising (σ : SymbolField) (x : Cell) (d : Side) (t : Nat)
    (atX : (W σ t).cell = x)
    (side : if entryB (oddColour x) d then (W σ t).heading.opposite = d
            else exitSide (W σ t) = d) :
    shifted σ x d t < shifted σ x d (t+1) := by
  simp only [shifted,Nat.add_sub_cancel]
  split <;> rename_i h
  · rw [ite_eq_left h] at side
    cases t with
    | zero => simp
    | succ t =>
      have visit : (W σ (0+t)).cell = neighbour x d := by rw [Nat.zero_add,W_pred_cell,atX,side]
      rw [departureCount_succ_of_eq σ 0 t _ visit,Nat.add_sub_cancel]
      omega
  · rw [ite_eq_right h] at side
    have visit : (W σ (0+(t+1))).cell = neighbour x d := by rw [Nat.zero_add,W_succ_cell,atX,side]
    rw [departureCount_succ_of_eq σ 0 _ _ visit]
    omega

private theorem small_shift (σ : SymbolField) (x : Cell) (d : Side) (t : Nat) :
    departureCount σ 0 t (neighbour x d) ≤ shifted σ x d t ∧
    shifted σ x d t ≤ departureCount σ 0 t (neighbour x d) + 1 := by
  have step (k : Nat) : departureCount σ 0 k (neighbour x d) ≤ departureCount σ 0 (k+1) (neighbour x d) ∧
      departureCount σ 0 (k+1) (neighbour x d) ≤ departureCount σ 0 k (neighbour x d) + 1 := by
    simp only [departureCount,countP_range_succ]; split <;> omega
  unfold shifted
  dsimp only
  split
  · cases t with
    | zero => simp
    | succ t => have := step t; simp; omega
  · exact step t

theorem piece_count (σ : SymbolField) (hb : BlockAligned σ) (s n i : Nat)
    (sub : Within σ hb s n i) (x : Cell) : departureCount σ s n x ≤ 2 := by
  obtain ⟨lo,hi⟩ := sub
  rw [returnTime_succ] at hi
  have piece : LapPiece σ hb (trace σ s n) := by
    refine ⟨i,s-returnTime σ hb.finiteRotorSupport i,n,by omega,?_⟩
    rw [Nat.add_sub_of_le lo]
  have h := distinct_signs x _ (lap_piece_nodup σ hb _ piece) (physical_key σ s n)
  have sublist : (exits x (trace σ s n)).map directionSign ⊆ [1,-1] := by
    intro z hz
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hz
    cases d <;> decide
  simpa only [List.length_map,trace_count,List.length_cons,List.length_nil] using h.length_le_of_subset sublist

private theorem on_piece (σ : SymbolField) (hb : BlockAligned σ) (s n i : Nat)
    (sub : Within σ hb s n i) (x : Cell) (d : Side) :
    departureCount σ s n x + shifted σ x d s ≤
      (if occupiedAt x (trace σ s n) then 1 else 0) + shifted σ x d (s+n) := by
  have monotone (j k : Nat) (le : j ≤ k) : shifted σ x d j ≤ shifted σ x d k := by
    induction k with
    | zero => rw [show j=0 by omega]; exact Nat.le_refl _
    | succ k ih =>
      by_cases h : j = k+1
      · rw [h]; exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (mono _ _ _ _)
  have ord := monotone s (s+n) (by omega)
  by_cases empty : exits x (trace σ s n) = []
  · have eq := trace_count σ s n x
    simp [occupiedAt,empty] at eq ⊢
    omega
  rw [ite_eq_left (show occupiedAt x (trace σ s n) = true from decide_eq_true empty)]
  by_cases low : departureCount σ s n x ≤ 1
  · omega
  have cap := piece_count σ hb s n i sub x
  obtain ⟨t,lt,first,left⟩ := exists_departure_with_count σ s x n 0 (by omega)
  obtain ⟨u,lu,second,right⟩ := exists_departure_with_count σ s x n 1 (by omega)
  have ne : s+t ≠ s+u := by
    intro eq
    have : t = u := by omega
    subst u
    omega
  obtain ⟨a,b⟩ := sub
  obtain ⟨v,hit,h⟩ := ports (show OnLap σ hb i (s+t) from ⟨by omega,by omega⟩)
    (show OnLap σ hb i (s+u) from ⟨by omega,by omega⟩) ne first second d
  have atX : (W σ v).cell = x := by rcases hit with rfl|rfl; exact first; exact second
  have := rising σ x d v atX h
  have := monotone s v (by omega)
  have := monotone (v+1) (s+n) (by omega)
  omega

/-- A fixed side loses only the first clock for an entry or the last
clock for an exit, even if the interval crosses many return times. -/
theorem neighbour_count (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (x z : Cell) (adj : Adjacent x z) :
    departureCount σ a n x ≤ (lapPartition σ hb a n).countP (occupiedAt x) +
      departureCount σ a n z + 1 := by
  obtain ⟨d,rfl⟩ := adj
  have sum (s m : Nat) : departureCount σ s m x + shifted σ x d s ≤
      (lapPartition σ hb s m).countP (occupiedAt x) + shifted σ x d (s+m) := by
    induction m using Nat.strongRecOn generalizing s with
    | ind m ih =>
      rw [lapPartition]
      by_cases zero : m = 0
      · simp [zero,departureCount_zero]
      let i := (clock_in_lap σ hb s).choose
      let q := nextCut σ hb s m
      have cut : returnTime σ hb.finiteRotorSupport i ≤ s ∧
          s < returnTime σ hb.finiteRotorSupport (i+1) := (clock_in_lap σ hb s).choose_spec
      have sz : 0 < q ∧ q ≤ m ∧ s+q ≤ returnTime σ hb.finiteRotorSupport (i+1) := by
        unfold q nextCut i at *
        omega
      have step := on_piece σ hb s q i ⟨cut.1,sz.2.2⟩ x d
      have tail := ih (m-q) (by omega) (s+q)
      rw [show s+q+(m-q) = s+m by omega] at tail
      have count := departureCount_add σ s q (m-q) x
      rw [Nat.add_sub_of_le sz.2.1] at count
      simp only [zero,dite_false,List.countP_cons]
      unfold q at *
      omega
  have left := (small_shift σ x d a).1
  have right := (small_shift σ x d (a+n)).2
  have total := departureCount_add σ 0 a n (neighbour x d)
  rw [Nat.zero_add] at total
  have := sum a n
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread
