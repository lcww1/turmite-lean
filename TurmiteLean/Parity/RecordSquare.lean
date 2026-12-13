import TurmiteLean.Parity.RecordSites

/-! Separate records made from the threshold from jumps that have to
clear a positive deficit. The third component bounds within-lap peaks
and recoveries. All square estimates here are implications. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record

def onLevel (xs : List Contest) :=
  amount (xs.filter fun x => x.deficit == 0)

def fromBelow (xs : List Contest) :=
  amount (xs.filter fun x => x.deficit != 0)

theorem split (xs : List Contest) :
    amount xs = onLevel xs + fromBelow xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.deficit = 0 <;>
      simp [onLevel,fromBelow,amount,h] at ih ⊢ <;> omega

/-- From a positive deficit, a record requires at least two more
outward matches than inward. The gain is the part above the deficit. -/
theorem below_cost (xs : List Contest) :
    let bs := (records xs).filter fun x => x.deficit != 0
    fromBelow (records xs) + bs.length + inwardTotal bs ≤ outwardTotal bs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases r : 0 < x.gain
    · have h := x.paid r
      by_cases d : x.deficit = 0 <;>
        simp [records,amount,fromBelow,inwardTotal,outwardTotal,r,d] at ih ⊢ <;> omega
    · simpa [records,r] using ih

/-- Weighted second moment. The only loss is the imbalance between
the two kinds of gain. -/
theorem weighted (a b : Nat) :
    2*((a+b)*(a+b)) ≤ 3*(a*a + 2*(b*b)) := by
  let z := (a : Int)-2*b
  have pos : 0 ≤ z*z := by
    rcases Int.le_total 0 z with h|h
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -z := by omega
      rw [show z*z = -z * -z by grind]
      exact Int.mul_nonneg hn hn
  have id : 2*((↑(a+b) : Int)*↑(a+b)) + z*z =
      3*((a : Int)*a + 2*(b*b : Int)) := by unfold z; grind
  omega

theorem boundary_square (xs : List Contest) (s : Nat)
    (ready : 3*(onLevel xs * onLevel xs) ≤ 40*s)
    (jump : 3*(fromBelow xs * fromBelow xs) ≤ 10*s) :
    amount xs * amount xs ≤ 30*s := by
  have := weighted (onLevel xs) (fromBelow xs)
  rw [split xs]
  omega

/-- The previous single-round bound J and recovery cost V give a
nonnegative allowance J+V-L in addition to boundary records L. -/
def extra (start : SymbolField) (S : List Cell) (ks : List LineKey) (bs : List (List Event)) :=
  upper 1 start S ks bs + reversals start S ks bs.flatten - lower start S ks bs

theorem components (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) (ks : List LineKey) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    let rs := records (all start S ks bs)
    let A := onLevel rs
    let B := fromBelow rs
    let E := extra start S ks bs
    let O := outside start S ks t
    A+B = lower start S ks bs ∧ O ≤ A+B+E ∧
    E = (upper 1 start S ks bs - total start S ks t) + (O - lower start S ks bs) := by
  intro t S start bs rs A B E O
  obtain ⟨lo,hi,_⟩ := lap_bound σ hb a n ks 1
  change lower start S ks bs ≤ total start S ks t at lo
  change total start S ks t ≤ upper 1 start S ks bs at hi
  have eq : A+B = lower start S ks bs :=
    (split rs).symm.trans (contribution σ hb start S ks bs (partition_spec σ hb a n).2)
  have h : O = total start S ks t + reversals start S ks t := split_total _ _ _ _
  have rest : E = upper 1 start S ks bs + reversals start S ks t - lower start S ks bs := by
    unfold E extra
    rw [show bs.flatten = t from (partition_spec σ hb a n).1]
  exact ⟨eq,by omega,by omega⟩

theorem square (o a b e s : Nat) (cap : o ≤ a+b+e)
    (joint : a*a + 2*(b*b) + 6*(e*e) ≤ 24*s) :
    o*o ≤ 40*s := by
  have := weighted a b
  have upper := Peak.square (a+b) (a+b) e s (Nat.le_refl _) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul cap cap) upper

theorem square_of_records (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    let rs := records (all start S ks bs)
    let A := onLevel rs
    let B := fromBelow rs
    let E := extra start S ks bs
    let s := (Excursion.pool 32 t).length
    let O := outside start S ks t
    A*A + 2*(B*B) + 6*(E*E) ≤ 24*s → O*O ≤ 40*s := by
  intro t S start bs rs A B E s O joint
  exact square O A B E s (components σ hb a n ks).2.1 joint

theorem eventual_of_records :
    ∃ M, ∀ a n, Fresh blank a →
      (M < Excursion.openingArea blank a ∨ Excursion.durationLimit (64*64*40) < n) →
      let t := trace blank (a+1) n
      let S := touched t
      let start := (W blank (a+1)).symbols
      let bs := lapPartition blank blank_blockAligned (a+1) n
      let ks := otherLines (footprintLines (touched (trace blank 0 (a+1))))
      let rs := records (all start S ks bs)
      let A := onLevel rs
      let B := fromBelow rs
      let E := extra start S ks bs
      A*A + 2*(B*B) + 6*(E*E) ≤ 24*(Excursion.pool 32 t).length →
        64*outside start S ks t ≤ S.length := by
  obtain ⟨M,bound⟩ := Excursion.eventual_64 40 32
  refine ⟨M,?_⟩
  intro a n fresh late t S start bs ks rs A B E joint
  exact bound a n fresh late
    (square_of_records blank blank_blockAligned (a+1) n ks joint)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record
