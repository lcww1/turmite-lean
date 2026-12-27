import TurmiteLean.Highways.PlateauTenLap.OmissionsAndLoops
import TurmiteLean.Highways.PlateauRowZero.BetaDelta

/-!
# Row-zero weights at separation ten and the two ends of the marked interval

For odd returns u < v = u + 10 of the blank history with `BlankReturnDataEq u v`:

* `ten_lap_even_weights`: a nonzero even column has south weight 0 and north weight equal to its visit total. It is
  marked (`EightMarked`: column 0, or an even column with eight visits), off the mask and with horizontal weights 4 and
  4, or it is unmarked with at most one visit, exactly one when it is on the mask.
* `ten_lap_origin_weights`: the columns -1, 0 and 1 are off the mask. The origin has south weight 10, horizontal weights
  4 or 8, and E + W = 10 + N.
* `ten_lap_odd_weights`: an odd column has even south weight. Off the mask both horizontal weights are divisible by four;
  on it there is one visit, through north, or there are five visits and the least single-pass offset is 3.
* `ten_lap_extremes`: the marked columns have a least member a ≤ 0 and a greatest member b ≥ 0. Both a - 1 and b + 1
  satisfy `TenEnd`, and their outward weights add up to at most 1. Every odd column further out has at most one visit and
  no south use. On each of the ten laps the odd south crossing lies in [a - 1, b + 1], for the same a and b.
* `ten_end_bounds`: consequences of `TenEnd` alone.

`TenEnd u v i outward` describes an end column: inward weight 4 or 8 and either no outward use, with the inward weight
split equally between north and south, or a five-visit mask cell supported outward that follows the β or the δ schedule.

**Two separations.** The separation of the returns is v - u = 10. The gap v - (u + ρ), with ρ the least single-pass
offset, is at most 7 because ρ ≥ 3; this puts the pair in the range v ≤ u + ρ + 8 of the row-zero results. No public
statement assumes a value of ρ.

**Scope.** Necessary conditions on a pair of returns with equal data. Nothing is said about whether such a pair, a marked
column other than 0, or a masked end occurs; a = 0 and b = 0 are not excluded, and neither is separation ten. No stage is
evaluated.

**Route.** Weights are sums of ten lap indicators. The even columns use the exact west count, the odd ones the
divisibility of the horizontal weights and the reduction of the odd mask cells. At an end without outward use every visit
is single, so the symbol runs through consecutive residues and four or eight visits meet the symbols 2 and 3 on exactly
half of them (`high_count`). At a masked end the north uses are counted from the schedule.
-/

namespace TurmiteLean.Highways.PlateauTenLap
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap PlateauRowZero PlateauEightLap

/-- An end column (i, 0) with its outward horizontal side. The inward weight is 4 or 8. Either the cell is off the mask,
the outward side is unused and north and south each have half the inward weight; or it is a five-visit mask cell with
inward weight 4 and outward weight 1, supported outward, following the β schedule (N = 3, S = 2) or the δ schedule
(N = 1, S = 4). -/
def TenEnd (u v : Nat) (i : Int) (outward : Side) : Prop :=
  (edgeWeight u v ⟨(i,0),outward.opposite⟩ = 4 ∨
   edgeWeight u v ⟨(i,0),outward.opposite⟩ = 8) ∧
  ((¬ returnMask u v (i,0) ∧
    edgeWeight u v ⟨(i,0),outward⟩ = 0 ∧
    2 * edgeWeight u v ⟨(i,0),Side.north⟩ = edgeWeight u v ⟨(i,0),outward.opposite⟩ ∧
    2 * edgeWeight u v ⟨(i,0),Side.south⟩ = edgeWeight u v ⟨(i,0),outward.opposite⟩) ∨
   (returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5 ∧
    edgeWeight u v ⟨(i,0),outward.opposite⟩ = 4 ∧ edgeWeight u v ⟨(i,0),outward⟩ = 1 ∧
    labelDifference u v ⟨(i,0),outward⟩ = 1 ∧ labelDifference u v ⟨(i,0),outward.opposite⟩ = 0 ∧
    ((BetaSchedule u v i outward ∧ edgeWeight u v ⟨(i,0),Side.north⟩ = 3 ∧
      edgeWeight u v ⟨(i,0),Side.south⟩ = 2) ∨
     (DeltaSchedule u v i outward ∧ edgeWeight u v ⟨(i,0),Side.north⟩ = 1 ∧
      edgeWeight u v ⟨(i,0),Side.south⟩ = 4))))

/-! ## Ten-lap weights as sums of indicators -/

private theorem weight_eq (u : Nat) (p : LatticeHalfEdge) : edgeWeight u (u+10) p = indSum u p 10 := by
  rw [edgeWeight_eq u (u+10) (by omega), Nat.add_sub_cancel_left]

private theorem weight_le (u : Nat) (p : LatticeHalfEdge) : edgeWeight u (u+10) p ≤ 10 := by
  rw [weight_eq]; exact PlateauRowZero.indSum_le u p 10

private theorem weight_ns_ew (u : Nat) (x : Cell) :
    edgeWeight u (u+10) ⟨x,Side.north⟩ + edgeWeight u (u+10) ⟨x,Side.south⟩ =
      edgeWeight u (u+10) ⟨x,Side.east⟩ + edgeWeight u (u+10) ⟨x,Side.west⟩ := by
  simp only [weight_eq]; exact indSum_ns_ew u x 10

private theorem weight_shared (u v : Nat) (i : Int) :
    edgeWeight u v ⟨(i-1,0),Side.east⟩ = edgeWeight u v ⟨(i,0),Side.west⟩ := by
  rw [edgeWeight_east_west, Int.sub_add_cancel]

/-- The ten terms of a weight. -/
private theorem weight_terms (u : Nat) (p : LatticeHalfEdge) :
    edgeWeight u (u+10) p = ind u 0 p + ind u 1 p + ind u 2 p + ind u 3 p + ind u 4 p + ind u 5 p + ind u 6 p +
      ind u 7 p + ind u 8 p + ind u 9 p := by
  rw [weight_eq]
  simp only [indSum, Nat.zero_add]

private theorem ind_le_indSum (u : Nat) (p : LatticeHalfEdge) (n k : Nat) (hk : k < n) : ind u k p ≤ indSum u p n := by
  by_cases h : indSum u p n = 0
  · rw [indSum_zero_terms u p n h k hk]; exact Nat.zero_le _
  · have := ind_le_one u k p
    omega

/-- The least single-pass offset ρ satisfies 3 ≤ ρ, so the gap v - (u + ρ) is at most seven. -/
private theorem contact_offset (u : Nat) (hu : u % 2 = 1) (h : BlankReturnDataEq u (u+10)) :
    ∃ ρ, FirstSinglePass u (u+10) ρ ∧ 3 ≤ ρ := by
  obtain ⟨ρ, hρ, _⟩ := firstSinglePass_exists u (u+10) hu (by omega) (by omega) h
  exact ⟨ρ, hρ, firstSinglePass_three_le u (u+10) ρ hu (by omega) h hρ⟩

/-! ## Even columns -/

/-- **Even columns.** Over ten laps a nonzero even column has south weight 0 and north weight equal to its visit total.
Either it is marked, off the mask, with eight visits and horizontal weights 4 and 4; or it is unmarked, with one visit on
the mask and none off it. -/
theorem ten_lap_even_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    edgeWeight u v ⟨(i,0),Side.south⟩ = 0 ∧
    edgeWeight u v ⟨(i,0),Side.north⟩ = visitTotal u v (i,0) ∧
    ((EightMarked u v i ∧ ¬ returnMask u v (i,0) ∧ visitTotal u v (i,0) = 8 ∧
      edgeWeight u v ⟨(i,0),Side.east⟩ = 4 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ = 4) ∨
     (¬ EightMarked u v i ∧
      ((returnMask u v (i,0) ∧ visitTotal u v (i,0) = 1) ∨
       (¬ returnMask u v (i,0) ∧ visitTotal u v (i,0) = 0)) ∧
      edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 1 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 1)) := by
  subst h10
  have hvt := visitTotal_eq_east_add_west (Nat.le_of_lt huv) (i,0)
  have hns := weight_ns_ew u (i,0)
  have hS : edgeWeight u (u+10) ⟨(i,0),Side.south⟩ = 0 := by
    rw [weight_eq]; exact indSum_zero u _ 10 fun k _ => even_south_zero u k i hi hne
  have hN := weight_le u ⟨(i,0),Side.north⟩
  have unmarked : visitTotal u (u+10) (i,0) ≠ 8 → ¬ EightMarked u (u+10) i := fun e hm => hm.elim hne fun g => e g.2
  refine ⟨hS, by omega, ?_⟩
  by_cases hx : returnMask u (u+10) (i,0)
  · obtain ⟨ρ, hρ, h3⟩ := contact_offset u hu h
    have h1 := (even_mask_rigidity_eight u (u+10) hu hv huv h ρ hρ (by omega) i hx hi).1
    exact Or.inr ⟨unmarked (by omega), Or.inl ⟨hx, h1⟩, by omega, by omega⟩
  · have hd := off_mask_eight_dvd u (u+10) hu hv huv h i hi hne hx
    by_cases h0 : visitTotal u (u+10) (i,0) = 0
    · exact Or.inr ⟨unmarked (by omega), Or.inr ⟨hx, h0⟩, by omega, by omega⟩
    · have h8 : visitTotal u (u+10) (i,0) = 8 := by omega
      have n1 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(i,0),Side.north⟩
      have w1 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(i,0),Side.west⟩
      have wu := west_count_exact u i hi hne
      have wv := west_count_exact (u+10) i hi hne
      have hW : edgeWeight u (u+10) ⟨(i,0),Side.west⟩ = 4 := by
        split at wu <;> split at wv <;> omega
      exact Or.inl ⟨Or.inr ⟨hi, h8⟩, hx, h8, by omega, hW⟩

/-! ## The origin -/

/-- **The origin.** The columns -1, 0 and 1 are off the mask; the origin uses its south side on all ten laps, and each of
its horizontal sides on four or eight of them. -/
theorem ten_lap_origin_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v) :
    ¬ returnMask u v (0,0) ∧ ¬ returnMask u v (-1,0) ∧ ¬ returnMask u v (1,0) ∧
    edgeWeight u v ⟨(0,0),Side.south⟩ = 10 ∧
    (edgeWeight u v ⟨(0,0),Side.east⟩ = 4 ∨ edgeWeight u v ⟨(0,0),Side.east⟩ = 8) ∧
    (edgeWeight u v ⟨(0,0),Side.west⟩ = 4 ∨ edgeWeight u v ⟨(0,0),Side.west⟩ = 8) ∧
    edgeWeight u v ⟨(0,0),Side.east⟩ + edgeWeight u v ⟨(0,0),Side.west⟩ =
      10 + edgeWeight u v ⟨(0,0),Side.north⟩ := by
  subst h10
  have m0 : ¬ returnMask u (u+10) (0,0) := fun hx => (mask_ne u (u+10) hu hv h 0 hx).1 rfl
  have m1 : ¬ returnMask u (u+10) (-1,0) := fun hx => (mask_ne u (u+10) hu hv h (-1) hx).2.2 rfl
  have m2 : ¬ returnMask u (u+10) (1,0) := fun hx => (mask_ne u (u+10) hu hv h 1 hx).2.1 rfl
  have hS : edgeWeight u (u+10) ⟨(0,0),Side.south⟩ = 10 := by
    rw [weight_terms]; simp only [origin_south_one]
  have hE : edgeWeight u (u+10) ⟨(0,0),Side.east⟩ ≠ 0 := by
    intro hz
    rw [weight_eq] at hz
    exact not_mask_origin_side u Side.east Side.west (Or.inr rfl) (fun k => ind_ew u k (0,0))
      fun k hk => indSum_zero_terms u _ 10 hz k (by omega)
  have hW : edgeWeight u (u+10) ⟨(0,0),Side.west⟩ ≠ 0 := by
    intro hz
    rw [weight_eq] at hz
    exact not_mask_origin_side u Side.west Side.east (Or.inl rfl)
      (fun k => by have := ind_ew u k (0,0); omega) fun k hk => indSum_zero_terms u _ 10 hz k (by omega)
  have hd := off_mask_four_dvd u (u+10) hu hv huv h 0 m0
  have hns := weight_ns_ew u (0,0)
  have := weight_le u ⟨(0,0),Side.east⟩
  have := weight_le u ⟨(0,0),Side.west⟩
  exact ⟨m0, m1, m2, hS, by omega, by omega, by omega⟩

/-! ## Odd columns -/

/-- **Odd columns.** The south weight is even. Off the mask both horizontal weights are divisible by four. On the mask
there is one visit, through north, or there are five, and then the least single-pass offset is 3. -/
theorem ten_lap_odd_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 1) :
    2 ∣ edgeWeight u v ⟨(i,0),Side.south⟩ ∧
    ((¬ returnMask u v (i,0) ∧ 4 ∣ edgeWeight u v ⟨(i,0),Side.east⟩ ∧
      4 ∣ edgeWeight u v ⟨(i,0),Side.west⟩) ∨
     (returnMask u v (i,0) ∧
      ((visitTotal u v (i,0) = 1 ∧ edgeWeight u v ⟨(i,0),Side.south⟩ = 0 ∧
        edgeWeight u v ⟨(i,0),Side.north⟩ = 1) ∨
       (visitTotal u v (i,0) = 5 ∧ FirstSinglePass u v 3)))) := by
  subst h10
  have hS := edgeWeight_even u (u+10) huv _ (delta_south u (u+10) hu hv h i)
  refine ⟨by omega, ?_⟩
  by_cases hx : returnMask u (u+10) (i,0)
  · obtain ⟨ρ, hρ, h3⟩ := contact_offset u hu h
    refine Or.inr ⟨hx, ?_⟩
    rcases (odd_mask_reduction_eight u (u+10) hu hv huv h ρ hρ (by omega) i hx hi).1.2 with h1 | h5
    · have hvt := visitTotal_eq_east_add_west (Nat.le_of_lt huv) (i,0)
      have hns := weight_ns_ew u (i,0)
      exact Or.inl ⟨h1, by omega, by omega⟩
    · have g7 := five_visit_gap_ge_seven_core u (u+10) hu hv huv h ρ hρ i ⟨hx, h5⟩
      obtain rfl : ρ = 3 := by omega
      exact Or.inr ⟨h5, hρ⟩
  · exact Or.inl ⟨hx, off_mask_four_dvd u (u+10) hu hv huv h i hx⟩

/-! ## Tiles and runs of single visits at an odd column -/

private theorem rotor_low (a : Symbol) (h : a.val < 2) : rotorOf a = .left := by
  unfold rotorOf; simp [h]

private theorem rotor_high (a : Symbol) (h : 2 ≤ a.val) : rotorOf a = .right := by
  unfold rotorOf; simp [Nat.not_lt.mpr h]

/-- At an odd column north follows west and south follows east at the symbols 0 and 1; at 2 and 3 north follows east and
south follows west. The symbol is the visit total modulo four. -/
private theorem odd_tile (u k : Nat) (i : Int) (hi : i % 2 = 1) :
    (blankVisitTotal (u+k) (i,0) % 4 < 2 →
      ind u k ⟨(i,0),Side.north⟩ = ind u k ⟨(i,0),Side.west⟩ ∧
      ind u k ⟨(i,0),Side.south⟩ = ind u k ⟨(i,0),Side.east⟩) ∧
    (2 ≤ blankVisitTotal (u+k) (i,0) % 4 →
      ind u k ⟨(i,0),Side.north⟩ = ind u k ⟨(i,0),Side.east⟩ ∧
      ind u k ⟨(i,0),Side.south⟩ = ind u k ⟨(i,0),Side.west⟩) := by
  have hc : oddColour (i,0) = true := by unfold oddColour; simp [hi]
  have e := gammaIndicator_mate (lapIter (u+k) Parity.blank) (i,0) Side.east
  have w := gammaIndicator_mate (lapIter (u+k) Parity.blank) (i,0) Side.west
  rw [← blank_symbol_val_eq_visitTotal_mod_four (u+k) (i,0)]
  constructor
  · intro hl
    rw [tiling_apply, hc, rotor_low _ hl] at e w
    exact ⟨w, e⟩
  · intro hh
    rw [tiling_apply, hc, rotor_high _ hh] at e w
    exact ⟨e, w⟩

/-- The number of integers in [0, n) congruent to 2 or 3 modulo four. -/
private def highBelow (n : Nat) : Nat := 2 * (n / 4) + (n % 4 - 2)

/-- Let every visit to x be single and use p, and let q be used exactly at the visits whose pre-visit symbol is 2 or 3.
Then the weight of q counts the high symbols in the run of consecutive symbols traversed. Laps without a visit are
allowed. -/
private theorem high_count (u : Nat) (x : Cell) (p q : LatticeHalfEdge) (m : Nat)
    (hvis : ∀ k, k < m → vis u k x = ind u k p)
    (hlow : ∀ k, k < m → blankVisitTotal (u+k) x % 4 < 2 → ind u k q = 0)
    (hhigh : ∀ k, k < m → 2 ≤ blankVisitTotal (u+k) x % 4 → ind u k q = ind u k p) :
    ∀ n, n ≤ m → blankVisitTotal (u+n) x = blankVisitTotal u x + indSum u p n ∧
      indSum u q n + highBelow (blankVisitTotal u x) = highBelow (blankVisitTotal (u+n) x) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨rfl, Nat.zero_add _⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hs : blankVisitTotal (u+(n+1)) x = blankVisitTotal (u+n) x + vis u n x :=
      Parity.blankVisitTotal_succ (u+n) x
    have hv := hvis n (by omega)
    have hl := hlow n (by omega)
    have hh := hhigh n (by omega)
    have h3 := ind_le_one u n p
    have ep : indSum u p (n+1) = indSum u p n + ind u n p := rfl
    have eq : indSum u q (n+1) = indSum u q n + ind u n q := rfl
    refine ⟨by omega, ?_⟩
    rw [hs, hv, eq]
    unfold highBelow at h2 ⊢
    by_cases hc : blankVisitTotal (u+n) x % 4 < 2
    · have := hl hc
      omega
    · have := hh (by omega)
      omega

/-- An odd column with west weight 0 and east weight 4 or 8 splits the east weight equally between north and south. -/
private theorem split_west (u : Nat) (i : Int) (hi : i % 2 = 1)
    (hout : edgeWeight u (u+10) ⟨(i,0),Side.west⟩ = 0)
    (hin : edgeWeight u (u+10) ⟨(i,0),Side.east⟩ = 4 ∨ edgeWeight u (u+10) ⟨(i,0),Side.east⟩ = 8) :
    2 * edgeWeight u (u+10) ⟨(i,0),Side.north⟩ = edgeWeight u (u+10) ⟨(i,0),Side.east⟩ ∧
    2 * edgeWeight u (u+10) ⟨(i,0),Side.south⟩ = edgeWeight u (u+10) ⟨(i,0),Side.east⟩ := by
  have hns := weight_ns_ew u (i,0)
  have hz : ∀ k, k < 10 → ind u k ⟨(i,0),Side.west⟩ = 0 :=
    indSum_zero_terms u _ 10 (by rw [← weight_eq]; exact hout)
  obtain ⟨t1, t2⟩ := high_count u (i,0) ⟨(i,0),Side.east⟩ ⟨(i,0),Side.north⟩ 10
    (fun k hk => by have := ind_ew u k (i,0); have := hz k hk; omega)
    (fun k hk hl => ((odd_tile u k i hi).1 hl).1.trans (hz k hk))
    (fun k _ hh => ((odd_tile u k i hi).2 hh).1) 10 (Nat.le_refl _)
  rw [← weight_eq] at t1 t2
  unfold highBelow at t2
  have hN : 2 * edgeWeight u (u+10) ⟨(i,0),Side.north⟩ = edgeWeight u (u+10) ⟨(i,0),Side.east⟩ := by
    rcases hin with e | e <;> omega
  exact ⟨hN, by omega⟩

/-- The mirror statement: east weight 0 and west weight 4 or 8. Here the high symbols count the south uses. -/
private theorem split_east (u : Nat) (i : Int) (hi : i % 2 = 1)
    (hout : edgeWeight u (u+10) ⟨(i,0),Side.east⟩ = 0)
    (hin : edgeWeight u (u+10) ⟨(i,0),Side.west⟩ = 4 ∨ edgeWeight u (u+10) ⟨(i,0),Side.west⟩ = 8) :
    2 * edgeWeight u (u+10) ⟨(i,0),Side.north⟩ = edgeWeight u (u+10) ⟨(i,0),Side.west⟩ ∧
    2 * edgeWeight u (u+10) ⟨(i,0),Side.south⟩ = edgeWeight u (u+10) ⟨(i,0),Side.west⟩ := by
  have hns := weight_ns_ew u (i,0)
  have hz : ∀ k, k < 10 → ind u k ⟨(i,0),Side.east⟩ = 0 :=
    indSum_zero_terms u _ 10 (by rw [← weight_eq]; exact hout)
  obtain ⟨t1, t2⟩ := high_count u (i,0) ⟨(i,0),Side.west⟩ ⟨(i,0),Side.south⟩ 10
    (fun k hk => by have := ind_ew u k (i,0); have := hz k hk; omega)
    (fun k hk hl => ((odd_tile u k i hi).1 hl).2.trans (hz k hk))
    (fun k _ hh => ((odd_tile u k i hi).2 hh).2) 10 (Nat.le_refl _)
  rw [← weight_eq] at t1 t2
  unfold highBelow at t2
  have hS : 2 * edgeWeight u (u+10) ⟨(i,0),Side.south⟩ = edgeWeight u (u+10) ⟨(i,0),Side.west⟩ := by
    rcases hin with e | e <;> omega
  exact ⟨by omega, hS⟩

/-! ## North weights of the two schedules -/

/-- The β schedule uses north on the last three of the ten laps. -/
private theorem beta_north (u : Nat) (i : Int) (p : Side) (hb : BetaSchedule u (u+10) i p) :
    edgeWeight u (u+10) ⟨(i,0),Side.north⟩ = 3 := by
  have key : ∀ k, k < 10 → (7 ≤ k → ind u k ⟨(i,0),Side.north⟩ = 1) ∧ (k < 7 → ind u k ⟨(i,0),Side.north⟩ = 0) := by
    intro k hk
    have hn := (hb (u+k) (by omega) (by omega)).2.2.2.1
    exact ⟨fun _ => (ind_one_iff u k _).mpr (hn.mpr (by omega)),
      fun _ => (ind_zero_iff u k _).mpr fun g => by have := hn.mp g; omega⟩
  rw [weight_terms, (key 0 (by omega)).2 (by omega), (key 1 (by omega)).2 (by omega), (key 2 (by omega)).2 (by omega),
    (key 3 (by omega)).2 (by omega), (key 4 (by omega)).2 (by omega), (key 5 (by omega)).2 (by omega),
    (key 6 (by omega)).2 (by omega), (key 7 (by omega)).1 (by omega), (key 8 (by omega)).1 (by omega),
    (key 9 (by omega)).1 (by omega)]

/-- The δ schedule uses north on the eighth of the ten laps only. -/
private theorem delta_north (u : Nat) (i : Int) (p : Side) (hd : DeltaSchedule u (u+10) i p) :
    edgeWeight u (u+10) ⟨(i,0),Side.north⟩ = 1 := by
  have key : ∀ k, k < 10 → (k = 7 → ind u k ⟨(i,0),Side.north⟩ = 1) ∧ (k ≠ 7 → ind u k ⟨(i,0),Side.north⟩ = 0) := by
    intro k hk
    have hn := (hd (u+k) (by omega) (by omega)).2.2.2.1
    exact ⟨fun _ => (ind_one_iff u k _).mpr (hn.mpr (by omega)),
      fun _ => (ind_zero_iff u k _).mpr fun g => by have := hn.mp g; omega⟩
  rw [weight_terms, (key 0 (by omega)).2 (by omega), (key 1 (by omega)).2 (by omega), (key 2 (by omega)).2 (by omega),
    (key 3 (by omega)).2 (by omega), (key 4 (by omega)).2 (by omega), (key 5 (by omega)).2 (by omega),
    (key 6 (by omega)).2 (by omega), (key 7 (by omega)).1 (by omega), (key 8 (by omega)).2 (by omega),
    (key 9 (by omega)).2 (by omega)]

/-! ## The end columns -/

section Ends
variable (u : Nat) (hu : u % 2 = 1) (h : BlankReturnDataEq u (u+10))
include hu h

/-- The schedule part of a masked end, for either outward side. -/
private theorem masked_end (i : Int) (hx : returnMask u (u+10) (i,0)) (h5 : visitTotal u (u+10) (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west) (hd : labelDifference u (u+10) ⟨(i,0),p⟩ = 1) :
    (BetaSchedule u (u+10) i p ∧ edgeWeight u (u+10) ⟨(i,0),Side.north⟩ = 3 ∧
      edgeWeight u (u+10) ⟨(i,0),Side.south⟩ = 2) ∨
    (DeltaSchedule u (u+10) i p ∧ edgeWeight u (u+10) ⟨(i,0),Side.north⟩ = 1 ∧
      edgeWeight u (u+10) ⟨(i,0),Side.south⟩ = 4) := by
  obtain ⟨ρ, hρ, h3⟩ := contact_offset u hu h
  have hvt := visitTotal_eq_east_add_west (show u ≤ u+10 by omega) (i,0)
  have hns := weight_ns_ew u (i,0)
  rcases (five_visit_beta_delta u (u+10) hu (by omega) (by omega) h ρ hρ (by omega) i ⟨hx, h5⟩ p hp hd).1 with hb | hb
  · have := beta_north u i p hb
    exact Or.inl ⟨hb, this, by omega⟩
  · have := delta_north u i p hb
    exact Or.inr ⟨hb, this, by omega⟩

/-- An odd column with east weight at least four and west weight at most one is a west end. -/
private theorem west_end (i : Int) (hi : i % 2 = 1) (hin : 4 ≤ edgeWeight u (u+10) ⟨(i,0),Side.east⟩)
    (hout : edgeWeight u (u+10) ⟨(i,0),Side.west⟩ ≤ 1) : TenEnd u (u+10) i Side.west := by
  have hv : (u+10) % 2 = 1 := by omega
  have hvt := visitTotal_eq_east_add_west (show u ≤ u+10 by omega) (i,0)
  have hle := weight_le u ⟨(i,0),Side.east⟩
  unfold TenEnd
  rw [show Side.west.opposite = Side.east from rfl]
  rcases (ten_lap_odd_weights u (u+10) hu hv (by omega) rfl h i hi).2 with ⟨hx, hE, hW⟩ | ⟨hx, ⟨h1, _⟩ | ⟨h5, _⟩⟩
  · have hW0 : edgeWeight u (u+10) ⟨(i,0),Side.west⟩ = 0 := by omega
    have hE4 : edgeWeight u (u+10) ⟨(i,0),Side.east⟩ = 4 ∨ edgeWeight u (u+10) ⟨(i,0),Side.east⟩ = 8 := by omega
    exact ⟨hE4, Or.inl ⟨hx, hW0, split_west u i hi hW0 hE4⟩⟩
  · omega
  · obtain ⟨ρ, hρ, h3⟩ := contact_offset u hu h
    rcases (row_support_eight u (u+10) hu hv (by omega) h ρ hρ (by omega) i hx).1 with ⟨_, _, w⟩ | ⟨dE, dW, w⟩
    · omega
    · have hE4 : edgeWeight u (u+10) ⟨(i,0),Side.east⟩ = 4 := by omega
      exact ⟨Or.inl hE4, Or.inr ⟨hx, h5, hE4, w, dW, dE, masked_end u hu h i hx h5 Side.west (Or.inr rfl) dW⟩⟩

/-- An odd column with west weight at least four and east weight at most one is an east end. -/
private theorem east_end (i : Int) (hi : i % 2 = 1) (hin : 4 ≤ edgeWeight u (u+10) ⟨(i,0),Side.west⟩)
    (hout : edgeWeight u (u+10) ⟨(i,0),Side.east⟩ ≤ 1) : TenEnd u (u+10) i Side.east := by
  have hv : (u+10) % 2 = 1 := by omega
  have hvt := visitTotal_eq_east_add_west (show u ≤ u+10 by omega) (i,0)
  have hle := weight_le u ⟨(i,0),Side.west⟩
  unfold TenEnd
  rw [show Side.east.opposite = Side.west from rfl]
  rcases (ten_lap_odd_weights u (u+10) hu hv (by omega) rfl h i hi).2 with ⟨hx, hE, hW⟩ | ⟨hx, ⟨h1, _⟩ | ⟨h5, _⟩⟩
  · have hE0 : edgeWeight u (u+10) ⟨(i,0),Side.east⟩ = 0 := by omega
    have hW4 : edgeWeight u (u+10) ⟨(i,0),Side.west⟩ = 4 ∨ edgeWeight u (u+10) ⟨(i,0),Side.west⟩ = 8 := by omega
    exact ⟨hW4, Or.inl ⟨hx, hE0, split_east u i hi hE0 hW4⟩⟩
  · omega
  · obtain ⟨ρ, hρ, h3⟩ := contact_offset u hu h
    rcases (row_support_eight u (u+10) hu hv (by omega) h ρ hρ (by omega) i hx).1 with ⟨dE, dW, w⟩ | ⟨_, _, w⟩
    · have hW4 : edgeWeight u (u+10) ⟨(i,0),Side.west⟩ = 4 := by omega
      exact ⟨Or.inl hW4, Or.inr ⟨hx, h5, hW4, w, dE, dW, masked_end u hu h i hx h5 Side.east (Or.inl rfl) dE⟩⟩
    · omega

/-! ## The marked columns are bounded -/

/-- A marked column has both horizontal weights at least four. -/
private theorem marked_weights (i : Int) (hm : EightMarked u (u+10) i) :
    4 ≤ edgeWeight u (u+10) ⟨(i,0),Side.east⟩ ∧ 4 ≤ edgeWeight u (u+10) ⟨(i,0),Side.west⟩ := by
  by_cases h0 : i = 0
  · subst h0
    obtain ⟨_, _, _, _, hE, hW, _⟩ := ten_lap_origin_weights u (u+10) hu (by omega) (by omega) rfl h
    omega
  · rcases (ten_lap_even_weights u (u+10) hu (by omega) (by omega) rfl h i
      (hm.elim (fun e => absurd e h0) (·.1)) h0).2.2 with ⟨_, _, _, hE, hW⟩ | ⟨hn, _⟩
    · omega
    · exact absurd hm hn

/-- Marked columns lie in a bounded interval: a marked cell has been visited by the return u + 10. -/
private theorem marked_bounded : ∃ B : Nat, ∀ i : Int, EightMarked u (u+10) i → -(B : Int) ≤ i ∧ i ≤ (B : Int) := by
  obtain ⟨l, hl⟩ := exists_visited_list (u+10)
  obtain ⟨B1, h1⟩ := exists_int_bound_on_list l (fun c => c.1)
  obtain ⟨B2, h2⟩ := exists_int_bound_on_list l (fun c => -c.1)
  refine ⟨B1 + B2, fun i hm => ?_⟩
  have hw := (marked_weights u hu h i hm).2
  cases hvis : visitedIter (u+10) Parity.blank emptyVisited (i,0) with
  | false =>
    have hz := (blank_unvisited_counters_zero (u+10) (i,0) hvis .west).1
    rw [← countAt_eq] at hz
    have := countAt_add_edgeWeight (show u ≤ u+10 by omega) ⟨(i,0),Side.west⟩
    omega
  | true =>
    have hmem := (hl (i,0)).mp hvis
    have a : i < (B1 : Int) := h1 _ hmem
    have b : -i < (B2 : Int) := h2 _ hmem
    omega

end Ends

/-- A nonempty set of integers that is bounded above has a greatest member. -/
private theorem exists_greatest (P : Int → Prop) (B : Int) (hB : ∀ i, P i → i ≤ B) (i₀ : Int) (h₀ : P i₀) :
    ∃ b, P b ∧ ∀ i, P i → i ≤ b := by
  have key : ∀ (n : Nat) (j : Int), P j → B - j ≤ (n : Int) → ∃ b, P b ∧ ∀ i, P i → i ≤ b := by
    intro n
    induction n with
    | zero => intro j hj hn; exact ⟨j, hj, fun i hi => by have := hB i hi; omega⟩
    | succ n ih =>
      intro j hj hn
      by_cases hex : ∃ i, P i ∧ j < i
      · obtain ⟨i, hi, hlt⟩ := hex
        exact ih i hi (by omega)
      · exact ⟨j, hj, fun i hi => Int.not_lt.mp fun hlt => hex ⟨i, hi, hlt⟩⟩
  exact key (B - i₀).toNat i₀ h₀ (by omega)

/-- The outward weight of an end is 0, or it is 1 at a five-visit mask cell. -/
private theorem end_outward {u v : Nat} {i : Int} {s : Side} (he : TenEnd u v i s) :
    edgeWeight u v ⟨(i,0),s⟩ = 0 ∨
      (edgeWeight u v ⟨(i,0),s⟩ = 1 ∧ returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5) := by
  rcases he.2 with ⟨_, h0, _⟩ | ⟨hx, h5, _, h1, _⟩
  · exact Or.inl h0
  · exact Or.inr ⟨h1, hx, h5⟩

/-! ## The extreme marked columns -/

/-- **The two ends.** At separation ten the marked columns have a least member a ≤ 0 and a greatest member b ≥ 0, either
of which may be 0. The columns a - 1 and b + 1 are ends (`TenEnd`), at most one of them is used outward, and then once.
The odd columns further out have at most one visit and no south use, so on each of the ten laps the odd south crossing of
row zero lies in [a - 1, b + 1], end points included. -/
theorem ten_lap_extremes (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v) :
    ∃ a b : Int, EightMarked u v a ∧ EightMarked u v b ∧
      (∀ i : Int, EightMarked u v i → a ≤ i ∧ i ≤ b) ∧
      a % 2 = 0 ∧ b % 2 = 0 ∧ a ≤ 0 ∧ 0 ≤ b ∧
      TenEnd u v (a-1) Side.west ∧ TenEnd u v (b+1) Side.east ∧
      edgeWeight u v ⟨(a-1,0),Side.west⟩ + edgeWeight u v ⟨(b+1,0),Side.east⟩ ≤ 1 ∧
      (∀ i : Int, i % 2 = 1 → (i < a-1 ∨ b+1 < i) →
        visitTotal u v (i,0) ≤ 1 ∧ edgeWeight u v ⟨(i,0),Side.south⟩ = 0) ∧
      ∀ k : Nat, k < 10 →
        ∃ j : Int, j % 2 = 1 ∧ a-1 ≤ j ∧ j ≤ b+1 ∧
          ∀ i : Int, OnGamma (lapIter (u+k) Parity.blank) (axisHalfEdge i) ↔ i = 0 ∨ i = j := by
  subst h10
  have mark0 : EightMarked u (u+10) 0 := Or.inl rfl
  have markEven : ∀ i, EightMarked u (u+10) i → i % 2 = 0 := fun i hm => hm.elim (fun e => by omega) (·.1)
  -- The least and the greatest marked column.
  obtain ⟨B, hB⟩ := marked_bounded u hu h
  obtain ⟨b, hb, hbmax⟩ := exists_greatest (EightMarked u (u+10)) B (fun i hi => (hB i hi).2) 0 mark0
  obtain ⟨a', ha', hamax⟩ := exists_greatest (fun i => EightMarked u (u+10) (-i)) B
    (fun i hi => by have := (hB _ hi).1; omega) 0 mark0
  obtain ⟨a, rfl⟩ : ∃ a, a' = -a := ⟨-a', by omega⟩
  have ha : EightMarked u (u+10) a := by simpa using ha'
  have hamin : ∀ i, EightMarked u (u+10) i → a ≤ i := fun i hi => by
    have := hamax (-i) (by simpa using hi)
    omega
  have ha0 := hamin 0 mark0
  have hb0 := hbmax 0 mark0
  have ea := markEven a ha
  have eb := markEven b hb
  -- Even columns outside [a, b] are unmarked.
  have outside : ∀ i : Int, i % 2 = 0 → i < a ∨ b < i →
      edgeWeight u (u+10) ⟨(i,0),Side.east⟩ ≤ 1 ∧ edgeWeight u (u+10) ⟨(i,0),Side.west⟩ ≤ 1 := by
    intro i hi hout
    rcases (ten_lap_even_weights u (u+10) hu hv huv rfl h i hi (by omega)).2.2 with ⟨hm, _⟩ | ⟨_, _, hle⟩
    · have := hamin i hm
      have := hbmax i hm
      omega
    · exact hle
  -- The two end columns.
  have inL := weight_shared u (u+10) a
  have inR := edgeWeight_east_west u (u+10) b
  have mwa := marked_weights u hu h a ha
  have mwb := marked_weights u hu h b hb
  have endL := west_end u hu h (a-1) (by omega) (by omega) (by
    rw [← weight_shared]; exact (outside (a-1-1) (by omega) (by omega)).1)
  have endR := east_end u hu h (b+1) (by omega) (by omega) (by
    rw [edgeWeight_east_west]; exact (outside (b+1+1) (by omega) (by omega)).2)
  -- At most one of them is masked, since a five-visit mask cell of row zero is unique.
  have hsum : edgeWeight u (u+10) ⟨(a-1,0),Side.west⟩ + edgeWeight u (u+10) ⟨(b+1,0),Side.east⟩ ≤ 1 := by
    rcases end_outward endL with l | ⟨l, ml, l5⟩ <;> rcases end_outward endR with r | ⟨r, mr, r5⟩
    · omega
    · omega
    · omega
    · obtain ⟨ρ, hρ, h3⟩ := contact_offset u hu h
      have := five_visit_unique u (u+10) hu hv huv h ρ hρ (by omega) (a-1) (b+1) ⟨ml, l5⟩ ⟨mr, r5⟩
      omega
  -- The odd columns further out.
  have exterior : ∀ i : Int, i % 2 = 1 → (i < a-1 ∨ b+1 < i) →
      visitTotal u (u+10) (i,0) ≤ 1 ∧ edgeWeight u (u+10) ⟨(i,0),Side.south⟩ = 0 := by
    intro i hi hout
    have hW := (outside (i-1) (by omega) (by omega)).1
    have hE := (outside (i+1) (by omega) (by omega)).2
    rw [weight_shared] at hW
    rw [← edgeWeight_east_west] at hE
    have hvt := visitTotal_eq_east_add_west (Nat.le_of_lt huv) (i,0)
    have hns := weight_ns_ew u (i,0)
    rcases (ten_lap_odd_weights u (u+10) hu hv huv rfl h i hi).2 with ⟨_, dE, dW⟩ | ⟨_, ⟨h1, hS, _⟩ | ⟨h5, _⟩⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, hS⟩
    · omega
  refine ⟨a, b, ha, hb, fun i hi => ⟨hamin i hi, hbmax i hi⟩, ea, eb, ha0, hb0, endL, endR, hsum, exterior, ?_⟩
  -- The odd south crossing of each lap lies between the ends.
  intro k hk
  obtain ⟨j, hj, hiff⟩ := lap_crossings u k
  have hone : ind u k ⟨(j,0),Side.south⟩ = 1 := (ind_one_iff u k _).mpr ((hiff j).mpr (Or.inr rfl))
  have hpos := ind_le_indSum u ⟨(j,0),Side.south⟩ 10 k hk
  rw [← weight_eq] at hpos
  have hin : ¬ (j < a-1 ∨ b+1 < j) := fun hout => by
    have := (exterior j hj hout).2
    omega
  exact ⟨j, hj, by omega, by omega, hiff⟩

/-! ## Consequences of the end description -/

/-- **Bounds at an end.** The south weight is at most 4; if the inward weight is 4, the north weight is at most 2 plus the
outward weight; and a lap of [u, v) that uses the outward side also uses north. -/
theorem ten_end_bounds (u v : Nat) (i : Int) (outward : Side) (he : TenEnd u v i outward) :
    edgeWeight u v ⟨(i,0),Side.south⟩ ≤ 4 ∧
    (edgeWeight u v ⟨(i,0),outward.opposite⟩ = 4 →
      edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 2 + edgeWeight u v ⟨(i,0),outward⟩) ∧
    ∀ t : Nat, u ≤ t → t < v →
      OnGamma (lapIter t Parity.blank) ⟨(i,0),outward⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ := by
  obtain ⟨hin, ⟨_, h0, hN, hS⟩ | ⟨_, _, _, h1, _, _, ⟨hb, hN, hS⟩ | ⟨hd, hN, hS⟩⟩⟩ := he
  · refine ⟨by omega, fun _ => by omega, fun t hut htv hg => ?_⟩
    rw [edgeWeight_eq u v (by omega)] at h0
    have hz := (ind_zero_iff u (t-u) _).mp (indSum_zero_terms u _ (v-u) h0 (t-u) (by omega))
    rw [Nat.add_sub_of_le hut] at hz
    exact absurd hg hz
  · refine ⟨by omega, fun _ => by omega, fun t hut htv hg => ?_⟩
    obtain ⟨hp, _, _, hn, _⟩ := hb t hut htv
    exact hn.mpr (Or.inr (Or.inr (hp.mp hg)))
  · refine ⟨by omega, fun _ => by omega, fun t hut htv hg => ?_⟩
    obtain ⟨hp, _, _, hn, _⟩ := hd t hut htv
    exact hn.mpr (hp.mp hg)

end TurmiteLean.Highways.PlateauTenLap
