import TurmiteLean.Highways.PlateauTenLap.RowWeights

/-!
# Two excluded configurations of the marked columns at separation ten

Marked columns are those of `PlateauEightLap.EightMarked`: column 0, or an even column with eight visits on [u, v). For
odd returns u < v = u + 10 of the blank history with `BlankReturnDataEq u v`:

* `ten_lap_no_opposite_marks`: there are no marked columns i < 0 < j.
* `ten_lap_nonzero_mark`: some marked column is different from 0.
* `ten_lap_one_sided_extremes`: hence, if a and b are marked and bound all marked columns, exactly one of them is 0.

The strip estimate behind the first statement holds for every window u ≤ v of the blank history:

* `strip_north_weight_bound`: let a ≤ 0 ≤ b be even, let row zero have on each lap of [u, v) exactly two south
  crossings, at 0 and at an odd column of [a - 1, b + 1], and let every lap that uses the west side of (a - 1, 0) or the
  east side of (b + 1, 0) also use the north side of that cell. Then the north weights at a and b add up to at most v - u
  plus the north weights at a - 1 and b + 1.

A weight `edgeWeight u v p` counts the laps of [u, v) whose curve contains the half-edge p, each lap once.

**Scope.** The three statements at separation ten are necessary conditions on a pair of returns with equal data. Whether
such a pair exists is not addressed, and the remaining one-sided configurations are not excluded, so neither is
separation ten. Nothing is said about which columns strictly between the extremes are marked. No stage is evaluated.

**Route.** If a lap uses north at both a and b and neither outer side, `finite_strip_north_xor` on the columns
a - 1, …, b + 1 gives a north use at exactly one end; if it uses an outer side, the hypothesis gives one. With marks on
both sides of 0 the two extremes have north weight 8 and the two ends together at most 2 + 2 + 1, so the estimate would
give 16 ≤ 15. If 0 were the only marked column, the odd south crossing would be at -1 or 1 on each of the ten laps, while
the south weights there are at most 4 each.
-/

namespace TurmiteLean.Highways.PlateauTenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap

/-! ## Sums of lap inequalities -/

/-- A lap inequality A + B ≤ 1 + L + R summed over the first n laps. -/
private theorem indSum_strip_le (u : Nat) (A B L R : LatticeHalfEdge) (n : Nat)
    (hk : ∀ k, k < n → ind u k A + ind u k B ≤ 1 + ind u k L + ind u k R) :
    indSum u A n + indSum u B n ≤ n + indSum u L n + indSum u R n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h₁ := ih fun k h => hk k (by omega)
    have h₂ := hk n (by omega)
    simp only [indSum]
    omega

/-- If each of the first n laps uses P or Q, the two sums add up to at least n. -/
private theorem le_indSum_add (u : Nat) (P Q : LatticeHalfEdge) (n : Nat)
    (hk : ∀ k, k < n → 1 ≤ ind u k P + ind u k Q) : n ≤ indSum u P n + indSum u Q n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h₁ := ih fun k h => hk k (by omega)
    have h₂ := hk n (by omega)
    simp only [indSum]
    omega

/-! ## The strip estimate -/

/-- **The strip estimate.** Let a ≤ 0 ≤ b be even. On each lap of [u, v) let the south crossings of row zero be exactly 0
and one odd column of [a - 1, b + 1], end points allowed, and let a use of the west side of (a - 1, 0) or of the east side
of (b + 1, 0) be accompanied by a use of the north side of the same cell on the same lap. Then the north weights at a and
b exceed those at a - 1 and b + 1 by at most the number of laps. No equality of return data is assumed. -/
theorem strip_north_weight_bound (u v : Nat) (huv : u ≤ v)
    (a b : Int) (ea : a % 2 = 0) (eb : b % 2 = 0) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hlaps : ∀ k : Nat, k < v - u →
      ∃ j : Int, j % 2 = 1 ∧ a-1 ≤ j ∧ j ≤ b+1 ∧
        ∀ i : Int, OnGamma (lapIter (u+k) Parity.blank) (axisHalfEdge i) ↔ i = 0 ∨ i = j)
    (hL : ∀ t : Nat, u ≤ t → t < v →
      OnGamma (lapIter t Parity.blank) ⟨(a-1,0),Side.west⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(a-1,0),Side.north⟩)
    (hR : ∀ t : Nat, u ≤ t → t < v →
      OnGamma (lapIter t Parity.blank) ⟨(b+1,0),Side.east⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(b+1,0),Side.north⟩) :
    edgeWeight u v ⟨(a,0),Side.north⟩ + edgeWeight u v ⟨(b,0),Side.north⟩ ≤
      (v - u) + edgeWeight u v ⟨(a-1,0),Side.north⟩ + edgeWeight u v ⟨(b+1,0),Side.north⟩ := by
  simp only [edgeWeight_eq u v huv]
  refine indSum_strip_le u _ _ _ _ (v - u) fun k hk => ?_
  have hA := ind_le_one u k ⟨(a,0),Side.north⟩
  have hB := ind_le_one u k ⟨(b,0),Side.north⟩
  by_cases na : OnGamma (lapIter (u+k) Parity.blank) ⟨(a,0),Side.north⟩
  · by_cases nb : OnGamma (lapIter (u+k) Parity.blank) ⟨(b,0),Side.north⟩
    · -- Both inner north sides are used: one of the two end north sides is used as well.
      have hend : OnGamma (lapIter (u+k) Parity.blank) ⟨(a-1,0),Side.north⟩ ∨
          OnGamma (lapIter (u+k) Parity.blank) ⟨(b+1,0),Side.north⟩ := by
        by_cases w : OnGamma (lapIter (u+k) Parity.blank) ⟨(a-1,0),Side.west⟩
        · exact Or.inl (hL (u+k) (by omega) (by omega) w)
        · by_cases e : OnGamma (lapIter (u+k) Parity.blank) ⟨(b+1,0),Side.east⟩
          · exact Or.inr (hR (u+k) (by omega) (by omega) e)
          · obtain ⟨j, hj, hj1, hj2, hiff⟩ := hlaps k hk
            exact (finite_strip_north_xor (tiling (lapIter (u+k) Parity.blank)) axisEdge 0 (a-1) (b+1) 0 j
              (by omega) (by omega) ⟨hj1, hj2⟩ (by omega) (fun i _ _ => hiff i) w e
              (by rw [Int.sub_add_cancel]; exact na) (by rw [Int.add_sub_cancel]; exact nb)).imp (·.1) (·.2)
      rcases hend with hl | hr
      · have := (ind_one_iff u k _).mpr hl
        omega
      · have := (ind_one_iff u k _).mpr hr
        omega
    · have := (ind_zero_iff u k _).mpr nb
      omega
  · have := (ind_zero_iff u k _).mpr na
    omega

/-! ## Marks on both sides of the origin -/

/-- **No marks of opposite sign.** At separation ten there are no marked columns i < 0 < j. -/
theorem ten_lap_no_opposite_marks (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v) :
    ¬ ∃ i j : Int, EightMarked u v i ∧ EightMarked u v j ∧ i < 0 ∧ 0 < j := by
  rintro ⟨i, j, hi, hj, hi0, hj0⟩
  obtain ⟨a, b, ma, mb, hall, ea, eb, ha, hb, endL, endR, hsum, _, laps⟩ := ten_lap_extremes u v hu hv huv h10 h
  -- The actual extremes also lie on different sides of 0.
  have ha0 : a < 0 := by have := (hall i hi).1; omega
  have hb0 : 0 < b := by have := (hall j hj).2; omega
  obtain ⟨_, nA, ⟨_, _, tA, _, wA⟩ | ⟨hn, _⟩⟩ := ten_lap_even_weights u v hu hv huv h10 h a ea (by omega)
  · obtain ⟨_, nB, ⟨_, _, tB, eB, _⟩ | ⟨hn, _⟩⟩ := ten_lap_even_weights u v hu hv huv h10 h b eb (by omega)
    · obtain ⟨_, bL, sL⟩ := ten_end_bounds u v (a-1) Side.west endL
      obtain ⟨_, bR, sR⟩ := ten_end_bounds u v (b+1) Side.east endR
      -- The inward weights of the ends are the horizontal weights of the extremes.
      have inL : edgeWeight u v ⟨(a-1,0),Side.east⟩ = 4 := by
        rw [edgeWeight_east_west, Int.sub_add_cancel]; exact wA
      have inR : edgeWeight u v ⟨(b+1,0),Side.west⟩ = 4 := by
        rw [← edgeWeight_east_west]; exact eB
      have hbL := bL inL
      have hbR := bR inR
      have hstrip := strip_north_weight_bound u v (Nat.le_of_lt huv) a b ea eb ha hb
        (fun k hk => laps k (by omega)) sL sR
      omega
    · exact hn mb
  · exact hn ma

/-! ## Only the origin marked -/

/-- **A nonzero mark.** At separation ten some marked column is different from 0. -/
theorem ten_lap_nonzero_mark (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v) :
    ∃ i : Int, EightMarked u v i ∧ i ≠ 0 := by
  obtain ⟨a, b, ma, mb, _, _, _, _, _, endL, endR, _, _, laps⟩ := ten_lap_extremes u v hu hv huv h10 h
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · exfalso
      have sL := (ten_end_bounds u v (a-1) Side.west endL).1
      have sR := (ten_end_bounds u v (b+1) Side.east endR).1
      rw [edgeWeight_eq u v (Nat.le_of_lt huv)] at sL sR
      -- The odd south crossing of each lap is at a - 1 = -1 or at b + 1 = 1.
      have hten := le_indSum_add u ⟨(a-1,0),Side.south⟩ ⟨(b+1,0),Side.south⟩ (v - u) fun k hk => by
        obtain ⟨j, hj, hj1, hj2, hiff⟩ := laps k (by omega)
        have hon : ind u k ⟨(j,0),Side.south⟩ = 1 := (ind_one_iff u k _).mpr ((hiff j).mpr (Or.inr rfl))
        have hends : j = a-1 ∨ j = b+1 := by omega
        rcases hends with e | e <;> rw [e] at hon <;> omega
      omega
    · exact ⟨b, mb, hb0⟩
  · exact ⟨a, ma, ha0⟩

/-! ## The one-sided reduction -/

/-- **One-sided extremes.** At separation ten, if a and b are marked and every marked column lies in [a, b], then either
a < 0 = b or a = 0 < b. -/
theorem ten_lap_one_sided_extremes (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v)
    (a b : Int) (ha : EightMarked u v a) (hb : EightMarked u v b)
    (hall : ∀ i : Int, EightMarked u v i → a ≤ i ∧ i ≤ b) :
    (a < 0 ∧ b = 0) ∨ (a = 0 ∧ 0 < b) := by
  have h0 := hall 0 (Or.inl rfl)
  obtain ⟨i, hi, hne⟩ := ten_lap_nonzero_mark u v hu hv huv h10 h
  have hib := hall i hi
  have hopp : ¬ (a < 0 ∧ 0 < b) := fun g =>
    ten_lap_no_opposite_marks u v hu hv huv h10 h ⟨a, b, ha, hb, g.1, g.2⟩
  omega

end TurmiteLean.Highways.PlateauTenLap
