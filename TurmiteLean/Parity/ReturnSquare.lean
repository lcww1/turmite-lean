import TurmiteLean.Parity.ReturnBias

/-! Split the square target into a bound on the cost carried between
returns and a smaller allowance for within-lap peaks and recoveries.
Neither of the two numerical estimates is assumed as a law of motion. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias

/-- An explicit reserve of one full band width per line. -/
def budget (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :=
  bill (fun k => 2*tolerance S k) start S ks bs

/-- Additional room allowed by the single cancellation round and
the recovery formula. The subtraction is exact by components. -/
def remainder (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :=
  upper 1 start S ks bs + reversals start S ks bs.flatten - budget start S ks bs

theorem components (start : SymbolField) (S : List Cell) (nd : S.Nodup)
    (ks : List LineKey) (bs : List (List Event)) :
    let L := lower start S ks bs
    let B := budget start S ks bs
    let D := remainder start S ks bs
    let O := outside start S ks bs.flatten
    L ≤ B ∧ B ≤ O ∧ O ≤ B + D ∧
      B + D = upper 1 start S ks bs + reversals start S ks bs.flatten := by
  intro L B D O
  have lo : L ≤ B := estimate _ _ _ _ _
  have hi : B ≤ O := bill_le_overflow _ _ _ _ _ (fun k _ => Nat.le_refl _)
  have j := (Peak.aggregate 1 start S nd ks bs).2.1
  have eq : O = total start S ks bs.flatten + reversals start S ks bs.flatten :=
    split_total start S ks bs.flatten
  have defD : D = upper 1 start S ks bs + reversals start S ks bs.flatten - B := rfl
  omega

/-- 6(b²+5d²) − 5(b+d)² = (b−5d)². -/
theorem square_estimate (o b d s : Nat) (sum : o ≤ b+d)
    (carry : b*b ≤ 30*s) (other : 3*(d*d) ≤ 2*s) : o*o ≤ 40*s := by
  have sq : 5*((b+d)*(b+d)) ≤ 6*(b*b + 5*(d*d)) := by
    let z := (b : Int)-5*d
    have pos : 0 ≤ z*z := by
      rcases Int.le_total 0 z with h|h
      · exact Int.mul_nonneg h h
      · have neg : 0 ≤ -z := by omega
        rw [show z*z = -z * -z by grind]
        exact Int.mul_nonneg neg neg
    have id : 5*((↑(b+d) : Int)*↑(b+d)) + z*z =
        6*((b : Int)*b + 5*(d*d : Int)) := by unfold z; grind
    omega
  have := Nat.mul_le_mul sum sum
  omega

theorem square_of_returns (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    let B := budget start S ks bs
    let D := remainder start S ks bs
    let s := (Excursion.pool 32 t).length
    let O := outside start S ks t
    B*B ≤ 30*s → 3*(D*D) ≤ 2*s → O*O ≤ 40*s := by
  intro t S start bs B D s O carry other
  have h := (components start S (distinct_keys _) ks bs).2.2.1
  rw [show bs.flatten = t from (partition_spec σ hb a n).1] at h
  exact square_estimate O B D s h carry other

theorem eventual_of_returns :
    ∃ M, ∀ a n, Fresh blank a →
      (M < Excursion.openingArea blank a ∨ Excursion.durationLimit (64*64*40) < n) →
      let t := trace blank (a+1) n
      let S := touched t
      let start := (W blank (a+1)).symbols
      let bs := lapPartition blank blank_blockAligned (a+1) n
      let ks := otherLines (footprintLines (touched (trace blank 0 (a+1))))
      let B := budget start S ks bs
      let D := remainder start S ks bs
      let s := (Excursion.pool 32 t).length
      B*B ≤ 30*s → 3*(D*D) ≤ 2*s → 64*outside start S ks t ≤ S.length := by
  obtain ⟨M,bound⟩ := Excursion.eventual_64 40 32
  refine ⟨M,?_⟩
  intro a n fresh late t S start bs ks B D s carry other
  exact bound a n fresh late
    (square_of_returns blank blank_blockAligned (a+1) n ks carry other)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias
