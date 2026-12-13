import TurmiteLean.Parity.PeakCancellation
import TurmiteLean.Parity.OutwardLimit

/-! A bound from completed pairs per lap piece. The line clock and the
pairing phase continue through every cut. Only the local cancellation
restarts. At depth one we just count the initial outward completion
(if present) and adjacent outward completions in each nonzero word. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak

private theorem join (f : List Event → Int) (p u v : List Event) :
    (extrema f p (u++v)).2 = max (extrema f p u).2 (extrema f (p++u) v).2 := by
  induction u generalizing p with
  | nil =>
    have h := (prefix_extrema_bounds f p [] v).2
    simp only [List.append_nil,List.nil_append,extrema] at *
    omega
  | cons e es ih =>
    simp only [List.cons_append,extrema,ih,List.append_assoc,List.nil_append]
    omega

def boundaries (f : List Event → Int) (p : List Event) : List (List Event) → Int
  | [] => f p
  | b::bs => max (f p) (boundaries f (p++b) bs)

def envelope (d : Nat) (f : List Event → Int) (p : List Event) : List (List Event) → Int
  | [] => f p
  | b::bs => max (f p + (credit d (signs f p b) : Int)) (envelope d f (p++b) bs)

theorem envelope_spec (start : SymbolField) (S : List Cell) (nd : S.Nodup) (k : LineKey)
    (d : Nat) (p : List Event) (bs : List (List Event)) :
    let f := score start S k
    boundaries f p bs ≤ (extrema f p bs.flatten).2 ∧
    (extrema f p bs.flatten).2 ≤ envelope d f p bs ∧
    envelope (d+1) f p bs ≤ envelope d f p bs := by
  intro f
  induction bs generalizing p with
  | nil => simp [extrema,boundaries,envelope]
  | cons b bs ih =>
    have rest := ih (p++b)
    have eq : (extrema f p b).2 = f p + rise (signs f p b) :=
      (signs_spec start S nd k p b).2
    have lo := rise_nonneg (signs f p b)
    have hi := rise_le d (signs f p b)
    have step := credit_step d (signs f p b)
    rw [List.flatten_cons,join,eq,boundaries,envelope,envelope]
    omega

private theorem signs_short (f : List Event → Int) (p b : List Event) :
    (signs f p b).length ≤ b.length := by
  induction b generalizing p with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have := ih (p++[e])
    rw [signs,List.length_cons]
    split <;> first | omega | (rw [List.length_cons]; omega)

theorem envelope_exact (start : SymbolField) (S : List Cell) (nd : S.Nodup) (k : LineKey)
    (d : Nat) (p : List Event) (bs : List (List Event)) (many : ∀ b ∈ bs, b.length ≤ d) :
    envelope d (score start S k) p bs = (extrema (score start S k) p bs.flatten).2 := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    rw [envelope,List.flatten_cons,join,ih _ (fun c hc => many _ (List.mem_cons_of_mem b hc))]
    have cap := Nat.le_trans (signs_short (score start S k) p b) (many b (by simp))
    rw [exact_credit _ d cap,(signs_spec start S nd k p b).2]

def upper (d : Nat) (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :=
  (ks.map fun k => (envelope d (score start S k) [] bs - tolerance S k).toNat).sum

def lower (start : SymbolField) (S : List Cell) (ks : List LineKey) (bs : List (List Event)) :=
  (ks.map fun k => (boundaries (score start S k) [] bs - tolerance S k).toNat).sum

/-- The maximum is taken separately on each line *before* summing.
Common maximizing times are not required. -/
theorem aggregate (d : Nat) (start : SymbolField) (S : List Cell) (nd : S.Nodup)
    (ks : List LineKey) (bs : List (List Event)) :
    lower start S ks bs ≤ total start S ks bs.flatten ∧
    total start S ks bs.flatten ≤ upper d start S ks bs ∧
    upper (d+1) start S ks bs ≤ upper d start S ks bs := by
  induction ks with
  | nil => simp [lower,total,upper]
  | cons k ks ih =>
    have h := envelope_spec start S nd k d [] bs
    simp only [lower,total,cost,high,upper,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem lap_bound (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) (ks : List LineKey)
    (d : Nat) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    lower start S ks bs ≤ total start S ks t ∧
    total start S ks t ≤ upper d start S ks bs ∧
    upper (d+1) start S ks bs ≤ upper d start S ks bs := by
  intro t S start bs
  have h := aggregate d start S (distinct_keys _) ks bs
  rw [show bs.flatten = t from (partition_spec σ hb a n).1] at h
  exact h

/-- Completing the square. This separates the within-lap estimate
from recoveries after inward overflow. -/
theorem square (p j r s : Nat) (le : p ≤ j)
    (small : j*j + 9*(r*r) ≤ 36*s) :
    (p+r)*(p+r) ≤ 40*s := by
  have h : 9*((j+r)*(j+r)) ≤ 10*(j*j + 9*(r*r)) := by
    have nonneg : 0 ≤ ((j : Int)-9*r)*((j : Int)-9*r) := by
      let z := (j : Int)-9*r
      rcases Int.le_total 0 z with h|h
      · exact Int.mul_nonneg h h
      · have hn : 0 ≤ -z := by omega
        rw [show z*z = -z * -z by grind]
        exact Int.mul_nonneg hn hn
    have id : 9*(((j : Int)+r)*(j+r)) + ((j : Int)-9*r)*(j-9*r) =
        10*(j*j + 9*(r*r : Int)) := by grind
    have same : ((↑(j+r) : Int)) = (j : Int)+r := Int.natCast_add _ _
    have witness : ((↑(j+r) : Int)) * ↑(j+r) = ((j : Int)+r)*(j+r) := by rw [same]
    omega
  have h' := Nat.mul_le_mul (Nat.add_le_add_right le r) (Nat.add_le_add_right le r)
  omega

theorem square_of_laps (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (d : Nat) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let J := upper d start S ks (lapPartition σ hb a n)
    let R := reversals start S ks t
    let O := outside start S ks t
    let s := (Excursion.pool 32 t).length
    J*J + 9*(R*R) ≤ 36*s → O*O ≤ 40*s := by
  intro t S start J R O s small
  unfold O
  rw [split_total]
  exact square _ J R s (lap_bound σ hb a n ks d).2.1 small


/-- Combine the lap estimate with the previous large-area or long-gap
theorem. The opening clock a is the fresh departure just before the gap. -/
theorem eventual_of_laps (d : Nat) :
    ∃ M, ∀ a n, Fresh blank a →
      (M < Excursion.openingArea blank a ∨ Excursion.durationLimit (64*64*40) < n) →
      let t := trace blank (a+1) n
      let S := touched t
      let start := (W blank (a+1)).symbols
      let ks := otherLines (footprintLines (touched (trace blank 0 (a+1))))
      let J := upper d start S ks (lapPartition blank blank_blockAligned (a+1) n)
      let R := reversals start S ks t
      J*J + 9*(R*R) ≤ 36*(Excursion.pool 32 t).length →
        64*outside start S ks t ≤ S.length := by
  obtain ⟨M,h⟩ := Excursion.eventual_64 40 32
  refine ⟨M,?_⟩
  intro a n fresh late t S start ks J R small
  exact h a n fresh late (square_of_laps blank blank_blockAligned (a+1) n ks d small)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak
