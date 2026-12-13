import TurmiteLean.Parity.RecordGain

/-! Two positive record steps need disjoint sources if they occur
on consecutive lap pieces. More generally a repeated outward match
requires a separate intervening outward departure at the same cell. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record

open Excursion

private theorem leftover_mem (xs : List Side) (v : Int) (hit : leftover xs = some v) :
    v ∈ xs.map directionSign := by
  match xs with
  | [] => simp [leftover] at hit
  | [a] => simpa [leftover,eq_comm] using hit
  | a::b::xs =>
    rw [leftover] at hit
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (leftover_mem xs v hit))

/-- Removing the first exit completes the pending pair. An additional
matching pending sign would require another exit of that sign. -/
private theorem consumes (xs ys : List Side) (v : Int)
    (last : leftover xs = some v) (first : ys.head?.map directionSign = some v)
    (nd : (ys.map directionSign).Nodup) :
    leftover (xs++ys) ≠ some v := by
  match xs with
  | [] => simp [leftover] at last
  | [a] =>
    cases ys with
    | nil => simp at first
    | cons b ys =>
      simp at first
      simp only [List.cons_append,List.nil_append,leftover]
      intro hit
      exact (List.nodup_cons.mp nd).1 (first ▸ leftover_mem ys v hit)
  | a::b::xs =>
    simp only [leftover,List.cons_append] at last ⊢
    exact consumes xs ys v last first nd

private theorem new_sign (xs ys : List Side) (v : Int) (old : leftover xs ≠ some v)
    (hit : leftover (xs++ys) = some v) : v ∈ ys.map directionSign := by
  match xs with
  | [] => exact leftover_mem ys v (by simpa using hit)
  | [a] =>
    cases ys with
    | nil => exact False.elim (old (by simpa using hit))
    | cons b ys =>
      simp only [List.cons_append,List.nil_append,leftover] at hit
      exact List.mem_cons_of_mem _ (leftover_mem ys v hit)
  | a::b::xs =>
    simp only [leftover,List.cons_append] at old hit
    exact new_sign xs ys v old hit

theorem intervening (s : Symbol) (v : Int) (xs ys zs : List Side)
    (nd : (ys.map directionSign).Nodup)
    (one : meets v (pending s xs) ys = 1)
    (again : pending s ((xs++ys)++zs) = some v) :
    v ∈ zs.map directionSign := by
  have both : pending s xs = some v ∧ ys.head?.map directionSign = some v := by
    unfold meets at one
    split at one <;> first | assumption | omega
  unfold pending at both again
  split at both <;> rename_i phase
  · simp only [phase,ite_true] at again
    exact new_sign _ _ _ (consumes xs ys v both.1 both.2 nd) again
  · simp only [phase,ite_false] at again
    cases xs with
    | nil => simp [leftover] at both
    | cons d xs =>
      simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at both again
      exact new_sign _ _ _ (consumes xs ys v both.1 both.2 nd) again

def matchAt (start : SymbolField) (k : LineKey) (p b : List Event) (c : Cell) : Nat :=
  meets (outsideSign k) (pending (start c) (exits c p)) (exits c b)

/-- A match at c in b and another in t require an outward exit from
c in the intervening piece m. The first piece need only be a lap
fragment. No restriction on the length of the middle word. -/
theorem repeat_requires_exit (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (k : LineKey) (p b m t : List Event) (c : Cell) (piece : LapPiece σ hb b)
    (one : matchAt start k p b c = 1)
    (two : matchAt start k (p++b++m) t c = 1) :
    outsideSign k ∈ (exits c m).map directionSign := by
  have ok := lap_piece_nodup σ hb b piece
  obtain ⟨_,_,_,_,eq⟩ := piece
  have phys : ∀ e ∈ b, siteLine e.1 = axisKey e := by rw [eq]; exact physical_key σ _ _
  apply intervening (start c) _ (exits c p) (exits c b) _ (distinct_signs c b ok phys) one
  unfold matchAt meets at two
  split at two
  · rename_i h
    simpa [exits] using h.1
  · omega


theorem adjacent_sources (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (k : LineKey) (p b t : List Event) (c : Cell) (piece : LapPiece σ hb b) :
    matchAt start k p b c + matchAt start k (p++b) t c ≤ 1 := by
  have atMost (q v : List Event) : matchAt start k q v c ≤ 1 := by
    unfold matchAt meets
    split <;> omega
  have a := atMost p b
  have d := atMost (p++b) t
  by_cases one : matchAt start k p b c = 1
  · by_cases two : matchAt start k (p++b) t c = 1
    · have h := repeat_requires_exit σ hb start k p b [] t c piece one (by simpa using two)
      simp [exits] at h
    · omega
  · omega

theorem adjacent_count (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (k : LineKey) (p b t : List Event) (piece : LapPiece σ hb b) :
    firstMatches (outsideSign k) start S k p b +
      firstMatches (outsideSign k) start S k (p++b) t ≤ capacity S k := by
  unfold firstMatches capacity
  induction S.filter (fun c => siteLine c == k) with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have h := adjacent_sources σ hb start k p b t c piece
    unfold matchAt at h
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- On successive records, the first piece has cleared all deficit.
Even before paying the two inward counts, the available outward
sites cannot exceed the line population. -/
theorem consecutive_records (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (k : LineKey) (p b t : List Event) (debt : Nat)
    (piece : LapPiece σ hb b) :
    let x := entry start S k p b debt
    let y := entry start S k (p++b) t x.next
    0 < x.gain → 0 < y.gain →
    y.deficit = 0 ∧ x.gain + y.gain + debt + x.back + y.back ≤ capacity S k := by
  intro x y first second
  have a := x.paid first
  have bnd := y.paid second
  have h : x.out + y.out ≤ capacity S k := adjacent_count σ hb start S k p b t piece
  have z : y.deficit = x.next := rfl
  have d : x.deficit = debt := rfl
  omega

/-- Any two successive pieces, including ones with no record, have
at most one outward match per site. The bound sums over all lines. -/
theorem adjacent_total (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (ks : List LineKey) (nd : ks.Nodup) (p b t : List Event)
    (piece : LapPiece σ hb b) (debt : LineKey → Nat) :
    (ks.map fun k =>
      let x := entry start S k p b (debt k)
      let y := entry start S k (p++b) t x.next
      x.gain + y.gain).sum ≤ S.length := by
  apply Nat.le_trans _ (capacity_total S ks nd)
  clear nd
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have := adjacent_count σ hb start S k p b t piece
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    unfold Contest.gain
    simp only [entry]
    omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record
