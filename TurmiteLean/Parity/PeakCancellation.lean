import TurmiteLean.Parity.OutwardPeak

/-! Keep only nonzero completions in the order in which they occur on
one line. True means outward. Deleting a consecutive inward and outward
completion preserves both the final sum and the highest prefix. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak

def value (d : Bool) : Int := if d then 1 else -1

def rise : List Bool → Int
  | [] => 0
  | d::ds => max 0 (value d + rise ds)

theorem rise_nonneg (ds : List Bool) : 0 ≤ rise ds := by
  cases ds <;> simp [rise] <;> omega

/-- One simultaneous round. A new adjacency waits for the next round. -/
def cancel : List Bool → List Bool
  | [] => []
  | false::true::xs => cancel xs
  | b::xs => b::cancel xs

theorem cancel_spec (ds : List Bool) :
    rise (cancel ds) = rise ds ∧
    ((cancel ds).map value).sum = (ds.map value).sum ∧
    (cancel ds).count true ≤ ds.count true ∧
    (cancel ds).length ≤ ds.length := by
  match ds with
  | [] => simp [cancel]
  | [false] => simp [cancel]
  | true::xs =>
    obtain ⟨peak,sum,n,len⟩ := cancel_spec xs
    simp [cancel,rise,peak,sum,n,len]
  | false::false::xs =>
    obtain ⟨peak,sum,n,len⟩ := cancel_spec (false::xs)
    rw [cancel] <;> try simp
    simp [rise,value] at *
    omega
  | false::true::xs =>
    have := cancel_spec xs
    have := rise_nonneg xs
    rw [cancel]
    simp [rise,value] at *
    omega

def rounds : Nat → List Bool → List Bool
  | 0,ds => ds
  | n+1,ds => cancel (rounds n ds)

def credit (n : Nat) (ds : List Bool) := (rounds n ds).count true

theorem credit_step (n : Nat) (ds : List Bool) : credit (n+1) ds ≤ credit n ds :=
  (cancel_spec (rounds n ds)).2.2.1

theorem rise_le (n : Nat) (ds : List Bool) : rise ds ≤ (credit n ds : Int) := by
  have same : rise (rounds n ds) = rise ds := by
    induction n with
    | zero => rfl
    | succ n ih => exact (cancel_spec _).1.trans ih
  rw [← same]
  unfold credit
  generalize rounds n ds = xs
  induction xs with
  | nil => simp [rise]
  | cons d xs ih => cases d <;> simp [rise,value] <;> omega

/-- At depth one, the only possible gains are the initial plus and
the pluses immediately preceded by a plus. No times or running maxima
are needed to compute this number. -/
def continuations : Bool → List Bool → Nat
  | _,[] => 0
  | prev,d::ds => (if prev && d then 1 else 0) + continuations d ds

theorem one_round (ds : List Bool) : credit 1 ds = continuations true ds := by
  match ds with
  | [] => rfl
  | [false] => rfl
  | false::false::xs =>
    have h := one_round (false::xs)
    simpa [credit,rounds,cancel,continuations] using h
  | false::true::xs =>
    simpa [credit,rounds,cancel,continuations] using one_round xs
  | true::xs =>
    have h := one_round xs
    unfold credit at *
    simp only [rounds,cancel,continuations,List.count_cons] at *
    simp [h,Nat.add_comm]


private theorem stable (ds : List Bool) (same : ds.length ≤ (cancel ds).length) :
    rise ds = (ds.count true : Int) ∧ (ds.head? = some false → ds.count true = 0) := by
  match ds with
  | [] => simp [rise]
  | [false] => simp [rise,value]; omega
  | true::xs =>
    have h := stable xs (by simpa [cancel] using same)
    simp [rise,value,h.1]
    omega
  | false::false::xs =>
    have h := stable (false::xs) (by simpa [cancel] using same)
    have no := h.2 rfl
    simp at no
    simp [rise,value,no] at *
    omega
  | false::true::xs =>
    have len := (cancel_spec xs).2.2.2
    simp [cancel] at same
    omega

private theorem rounds_succ (ds : List Bool) (n : Nat) :
    rounds (n+1) ds = rounds n (cancel ds) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rounds,ih,← rounds]

/-- Enough rounds make the upper bound exact, even when all inward
steps precede all outward steps. -/
theorem exact_credit (ds : List Bool) (n : Nat) (many : ds.length ≤ n) :
    (credit n ds : Int) = rise ds := by
  induction n generalizing ds with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp many)
    subst ds; rfl
  | succ n ih =>
    by_cases short : (cancel ds).length < ds.length
    · unfold credit
      rw [rounds_succ,← (cancel_spec ds).1]
      exact ih _ (by omega)
    · have same := (stable ds (by omega)).1
      have lower := rise_le (n+1) ds
      have up (j : Nat) : credit j ds ≤ ds.count true := by
        induction j with
        | zero => exact Nat.le_refl _
        | succ j h => exact Nat.le_trans (credit_step j ds) h
      have := up (n+1)
      omega


open Excursion in
theorem unit_change (start : SymbolField) (S : List Cell) (nd : S.Nodup)
    (k : LineKey) (p : List Event) (e : Event) :
    (score start S k (p++[e]) - score start S k p).natAbs ≤ 1 := by
  have a := tally_mono 1 start S k p e
  have b := tally_mono (-1) start S k p e
  have x := tally_step 1 start S nd k p e
  have y := tally_step (-1) start S nd k p e
  cases pol : toward k <;> simp [score,tally_score,orient,pol] <;>
    split at x <;> split at y <;> omega

def signs (f : List Event → Int) (p : List Event) : List Event → List Bool
  | [] => []
  | e::es =>
    let t := p++[e]
    let rest := signs f t es
    if f t = f p then rest else decide (f p < f t) :: rest

/-- Both the signed increment and the internal high point can be
reconstructed from nonzero completions only. -/
theorem signs_spec (start : SymbolField) (S : List Cell) (nd : S.Nodup) (k : LineKey)
    (p block : List Event) :
    let f := score start S k
    let ds := signs f p block
    f (p++block) = f p + (ds.map value).sum ∧
    (extrema f p block).2 = f p + rise ds := by
  intro f
  induction block generalizing p with
  | nil => simp [signs,rise,extrema]
  | cons e es ih =>
    have change : (f (p++[e]) - f p).natAbs ≤ 1 := unit_change start S nd k p e
    obtain ⟨finish,h⟩ := ih (p++[e])
    rw [List.append_assoc,List.singleton_append] at finish
    have pos := rise_nonneg (signs f (p++[e]) es)
    by_cases eq : f (p++[e]) = f p
    · simp only [signs,eq,ite_true,extrema]
      omega
    by_cases inc : f p < f (p++[e]) <;>
      simp [signs,eq,inc,value,extrema,rise] <;> omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak
