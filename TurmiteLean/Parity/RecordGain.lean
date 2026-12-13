import TurmiteLean.Parity.ReturnMatching

/-! A record is measured at the end of one lap piece. First clear its
inward completions and the deficit to the previous high (or tolerance,
if larger). Only the strictly positive remainder is a record. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record

open Excursion

structure Contest where
  out : Nat
  back : Nat
  deficit : Nat
  deriving DecidableEq, Repr

def Contest.gain (x : Contest) := x.out - (x.back+x.deficit)

def Contest.next (x : Contest) := x.back+x.deficit-x.out

theorem Contest.positive (x : Contest) :
    0 < x.gain ↔ x.back+x.deficit < x.out := by unfold gain; omega

theorem Contest.paid (x : Contest) (h : 0 < x.gain) :
    x.gain + x.back + x.deficit = x.out ∧ x.next = 0 := by
  unfold gain next at *
  omega

/-- Both signs must be evaluated on the same sites with the pairing
phase inherited from the start of the gap. -/
def entry (start : SymbolField) (S : List Cell) (k : LineKey) (p b : List Event) (debt : Nat) :
    Contest :=
  let v := outsideSign k
  ⟨firstMatches v start S k p b,firstMatches (-v) start S k p b,debt⟩

/-- Run the record test using only the first exits and the incoming
deficit. It needs no table of historical maxima. -/
def contests (start : SymbolField) (S : List Cell) (k : LineKey) (p : List Event) (debt : Nat) :
    List (List Event) → List Contest
  | [] => []
  | b::bs =>
    let x := entry start S k p b debt
    x :: contests start S k (p++b) x.next bs

def line (start : SymbolField) (S : List Cell) (k : LineKey) (bs : List (List Event)) :=
  contests start S k [] (tolerance S k) bs

def all (start : SymbolField) (S : List Cell) (ks : List LineKey) (bs : List (List Event)) :=
  ks.flatMap fun k => line start S k bs

def records (xs : List Contest) := xs.filter fun x => decide (0 < x.gain)

def amount (xs : List Contest) := (xs.map Contest.gain).sum

theorem advance (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField) (S : List Cell)
    (k : LineKey) (p b : List Event) (piece : LapPiece σ hb b)
    (high : Int) (debt : Nat) (atEntry : score start S k p + debt = high) :
    let y := score start S k (p++b)
    let x := entry start S k p b debt
    high + x.gain = max high y ∧ y + x.next = max high y ∧
    (0 < x.gain ↔ high < y) := by
  have diff := lap_drift σ hb start S k p b piece
  simp only [Contest.gain,Contest.next,entry] at *
  omega

/-- The sum of the record increments is exactly the boundary maximum
above the incoming hurdle, for any number of full or partial laps. -/
theorem telescope (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField) (S : List Cell)
    (k : LineKey) (p : List Event) (bs : List (List Event))
    (pieces : ∀ b ∈ bs, LapPiece σ hb b)
    (high : Int) (debt : Nat) (atEntry : score start S k p + debt = high) :
    high + (amount (contests start S k p debt bs) : Int) =
      max high (boundaries (score start S k) p bs) := by
  induction bs generalizing p high debt with
  | nil => simp [amount,contests,boundaries]; omega
  | cons b bs ih =>
    let x := entry start S k p b debt
    have now := advance σ hb start S k p b (pieces _ (by simp)) high debt atEntry
    have rest := ih (p++b) (fun v h => pieces v (List.mem_cons_of_mem b h)) _ x.next now.2.1
    have next : score start S k (p++b) ≤ boundaries (score start S k) (p++b) bs :=
      (maximum _ _ _).2 _ (by cases bs <;> simp [levels])
    simp only [contests,amount,List.map_cons,List.sum_cons,boundaries,x] at rest ⊢
    omega

theorem amount_records (xs : List Contest) : amount (records xs) = amount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : 0 < x.gain
    · simp [amount,records,h] at ih ⊢; omega
    · have z : x.gain = 0 := by omega
      simpa [amount,records,z] using ih

/-- Aggregate over all affected lines. Different lines can set records
at different boundaries or at the same boundary. -/
theorem contribution (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (ks : List LineKey) (bs : List (List Event))
    (pieces : ∀ b ∈ bs, LapPiece σ hb b) :
    amount (records (all start S ks bs)) = lower start S ks bs := by
  rw [amount_records]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h := telescope σ hb start S k [] bs pieces (tolerance S k) (tolerance S k)
      (by simp [score_nil])
    simp only [all,line,amount,List.flatMap_cons,List.map_append,List.sum_append,
      lower,List.map_cons,List.sum_cons] at h ih ⊢
    omega

def outwardTotal (xs : List Contest) := (xs.map Contest.out).sum
def inwardTotal (xs : List Contest) := (xs.map Contest.back).sum
def deficitTotal (xs : List Contest) := (xs.map Contest.deficit).sum

theorem paid (xs : List Contest) :
    let rs := records xs
    amount rs + inwardTotal rs + deficitTotal rs = outwardTotal rs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases live : 0 < x.gain
    · have h := x.paid live
      simp [records,amount,outwardTotal,inwardTotal,deficitTotal,live] at ih ⊢
      omega
    · simpa [records,live] using ih

theorem physical_balance (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) :
    let S := touched (trace σ a n)
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    let rs := records (all start S ks bs)
    lower start S ks bs + inwardTotal rs + deficitTotal rs = outwardTotal rs := by
  intro S start bs rs
  rw [← contribution σ hb start S ks bs (partition_spec σ hb a n).2]
  exact paid _

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record
