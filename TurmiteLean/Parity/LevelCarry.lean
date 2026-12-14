import TurmiteLean.Parity.LevelSources

/-! Carried matches are openings already pending at the beginning
of the pause. No intervening departure can have occurred at the site.
This uses the actual pairing prefix, even for an opening orphan. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level

open Excursion

def carriedAt (start : SymbolField) (k : LineKey) (p mid t : List Event) (c : Cell) :=
  if exits c mid = [] then matchAt start k p t c else 0

def carried (start : SymbolField) (S : List Cell) (k : LineKey) (p mid t : List Event) :=
  ((S.filter fun c => siteLine c == k).map (carriedAt start k p mid t)).sum

def opened (start : SymbolField) (S : List Cell) (k : LineKey) (p mid t : List Event) :=
  ((S.filter fun c => siteLine c == k).map fun c =>
    if exits c mid = [] then 0 else matchAt start k (p++mid) t c).sum

theorem opening_split (start : SymbolField) (S : List Cell) (k : LineKey)
    (p mid t : List Event) :
    carried start S k p mid t + opened start S k p mid t =
      firstMatches (outsideSign k) start S k (p++mid) t := by
  unfold carried opened firstMatches
  induction S.filter (fun c => siteLine c == k) with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,carriedAt,matchAt] at ih ⊢
    by_cases empty : exits c mid = []
    · have same : exits c (p++mid) = exits c p := by simp [exits] at empty ⊢; exact empty
      simp only [empty,ite_true,same]
      omega
    · simp only [empty,ite_false]
      omega

/-- Carried matches and suppliers of the previous piece are disjoint
even if other sites had arbitrarily many departures in the pause. -/
theorem carry_capacity (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (k : LineKey) (p b mid t : List Event) (piece : LapPiece σ hb b) :
    firstMatches (outsideSign k) start S k p b + carried start S k (p++b) mid t ≤
      capacity S k := by
  apply Nat.le_trans _ (adjacent_count σ hb start S k p b t piece)
  apply Nat.add_le_add_left
  unfold carried firstMatches
  induction S.filter (fun c => siteLine c == k) with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,carriedAt,matchAt] at ih ⊢
    split <;> omega

/-- Select g of the p outward matches after paying q inward matches.
If c were carried, both ends of this interval are attainable as counts.
The two endpoints differ only by the freedom in assigning opposition. -/
theorem allocations (c n q i : Nat) :
    (∃ j, i ≤ c ∧ j ≤ n ∧ i+j = c+n-q) ↔
      c-q ≤ i ∧ i ≤ min c (c+n-q) := by
  constructor
  · rintro ⟨j,h⟩
    omega
  · intro h
    exact ⟨c+n-q-i,by omega⟩

/-- Charge at most the unused previous capacity plus the part of
the new openings that survives opposition even when paid first. -/
theorem carry_budget (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (k : LineKey) (p b mid t : List Event) (piece : LapPiece σ hb b) :
    let earlier := firstMatches (outsideSign k) start S k p b
    let c := carried start S k (p++b) mid t
    let n := opened start S k (p++b) mid t
    let y := entry start S k (p++b++mid) t 0
    c - y.back ≤ charge y ∧
    charge y = min c (charge y) + (n - y.back) ∧
    earlier + charge y ≤ capacity S k + (n - y.back) := by
  intro earlier c n y
  have a : earlier + c ≤ capacity S k := carry_capacity σ hb start S k p b mid t piece
  have h : c + n = y.out := opening_split start S k (p++b) mid t
  have d : y.deficit = 0 := rfl
  simp only [charge,d,ite_true,rise]
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level
