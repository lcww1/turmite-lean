import TurmiteLean.Parity.ReturnSquare

/-! Audit the accounting. Starting with no reserve at score zero,
positive lap drift splits exactly into earlier losses that it can use,
unmatched units absorbed by tolerance, and the remaining line cost. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias

def gains (z : Int) : List Int → Nat
  | [] => 0
  | y::ys => (y-z).toNat + gains y ys

/-- Use at most the retained inward units present *before* this lap. -/
def used (c : Nat) (x : Account) (z : Int) : List Int → Nat
  | [] => 0
  | y::ys => min (y-z).toNat (x.reserve z).toNat + used c (x.read c y) y ys

theorem conservation (c : Nat) (x : Account) (z : Int) (xs : List Int)
    (ok : 0 ≤ x.reserve z) :
    x.unpaid + gains z xs = used c x z xs + (run c x xs).unpaid := by
  induction xs generalizing x z with
  | nil => simp [run,gains,used]
  | cons y ys ih =>
    have step := x.step c z y
    have h := ih (x.read c y) y (by omega)
    rw [gains,used,run]
    omega

def stream (start : SymbolField) (S : List Cell) (k : LineKey) (bs : List (List Event)) :=
  levels (score start S k) [] bs

def positive (start : SymbolField) (S : List Cell) (ks : List LineKey) (bs : List (List Event)) :=
  (ks.map fun k => gains 0 (stream start S k bs)).sum

def matched (caps : LineKey → Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) :=
  (ks.map fun k => used (caps k) empty 0 (stream start S k bs)).sum

def absorbed (caps : LineKey → Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) :=
  (ks.map fun k => min (tolerance S k) (unpaid (caps k) (stream start S k bs))).sum

theorem account (caps : LineKey → Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) :
    positive start S ks bs = matched caps start S ks bs + absorbed caps start S ks bs +
      bill caps start S ks bs := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h := conservation (caps k) empty 0 (stream start S k bs) (by decide)
    simp only [positive,matched,absorbed,bill,one,unpaid,stream,List.map_cons,List.sum_cons]
      at ih h ⊢
    have e : empty.unpaid = 0 := rfl
    omega

/-- No size condition on the capacities is needed for this upper bound.
Each additional match or absorption removes one unit. -/
theorem aggregate_bound (caps : LineKey → Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) :
    lower start S ks bs + matched caps start S ks bs + absorbed caps start S ks bs ≤
      positive start S ks bs := by
  have := estimate caps start S ks bs
  rw [account caps]
  omega

/-- One unit per distinct line site suffices for exact accounting
provided every two-sided dip fits that line's population. -/
theorem site_identity (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event))
    (shape : ∀ k ∈ ks, Shallow (capacity S k) (0::stream start S k bs)) :
    lower start S ks bs + matched (capacity S) start S ks bs +
      absorbed (capacity S) start S ks bs = positive start S ks bs := by
  have eq := estimate_exact (capacity S) start S ks bs shape
  rw [account (capacity S)]
  omega

/-- Even perfectly shallow abstract samples can drift arbitrarily far.
This example makes no claim about realizability on the LLRR orbit. -/
theorem monotone_example (h c : Nat) :
    let xs := (List.range (h+1)).map (fun (i : Nat) => (i : Int))
    Shallow 0 (0::xs) ∧ unpaid c xs = h := by
  intro xs
  let p := (List.range h).map (fun (i : Nat) => (i : Int))
  have eq : xs = p ++ [(h : Int)] := by simp [xs,p,List.range_succ]
  have ordered : (0::p).Pairwise (fun a b : Int => a ≤ b) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro z hz
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
      omega
    · apply List.pairwise_map.mpr
      exact List.pairwise_lt_range.imp (fun {_ _} h => by omega)
  have drop (n : Nat) : Drops n (0::p) := ordered.imp (fun {_ _} h => by omega)
  have pre : ∀ z ∈ p, z ≤ (h : Int) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    have := List.mem_range.mp hv
    omega
  have fit (n : Nat) := (exact_iff n h p [] pre (by simp)).mpr ⟨drop n,by simp [Climbs]⟩
  rw [eq]
  exact ⟨(valleys 0 h p [] pre (by simp)).mp (fit 0),fit c⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias
