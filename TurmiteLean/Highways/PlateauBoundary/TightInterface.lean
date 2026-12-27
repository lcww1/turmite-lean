import TurmiteLean.Highways.PlateauBoundary.EqualityProfiles

/-!
# A tight selected interface in the equality case D = 8V + 6

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, D = v - u, and
V = `rayRises u v true + rayRises u v false`. The only further hypothesis is D = 8V + 6. Weights and tallies cover the laps of
[u, v), and columns are signed physical `Int` coordinates on row zero. By `six_equality_zero_profile` the levels at ±2 are zero,
the origin has one double visit from each block, and F = 4V + 2, where F is the sum of the tallies of `CrossesRay (-2)` and
`CrossesRay 2`.

**Tight interfaces.** A selected interface (i, z) is *tight* here if the south weight of (z, 0) is twice the level of i. This is
a condition on one interface. It is not equality in `two_ray_rises_bound`, which fails under D = 8V + 6.

**Results.**
* `six_equality_tight_interface`: some selected interface is tight.
* `six_tight_interface_visits`: at any tight selected interface the level is one, i has seven visits and z has three, all on
  different laps for each cell, and the weights of all sides of both cells are determined.
* `six_tight_interface_first_lap`: at any tight selected interface the first lap q of [u, v) that visits either cell visits both
  once, on the north side and the common link. This q is odd, crosses row zero at i - z, visits the origin twice from the block
  `rayBlock (z-i)`, and is the only lap of [u, v) with `linkAlone i z`.

The first result is an existence statement. The other two assume a tight selected interface as hypotheses `hsel` and `ht`.

**Route.** An odd column z with |z| ≥ 3 has south weight at least twice the difference of the levels beside it. If a selected
interface is not tight then, by parity, its south weight exceeds this bound by at least two, and z is called loose. There are two selected interfaces at
different columns, and the surplus F - 4V is only two, so they are not both loose. This covers large columns on one or both
rays. At a tight interface the single origin doubles bound the link count by one, and the exact charges give level one. The link
has odd weight, so at u it is not paired with south at either end. Both symbols are unchanged until the first visit.

**Scope.** It is not shown that such a pair u, v exists, nor that none exists. Other laps than q may visit both cells: q is only
the unique lap that uses the link and not the south side of (z, 0).
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## The surplus of one step on a ray -/

/-- The odd column between the columns of index n and n + 1 on a ray. -/
private def stepColumn (west : Bool) (n : Nat) : Int :=
  if west then -(2 * (n : Int) + 3) else 2 * (n : Int) + 3

private theorem step_west (n : Nat) : stepColumn true n = -(2 * (n : Int) + 3) := rfl

private theorem step_east (n : Nat) : stepColumn false n = 2 * (n : Int) + 3 := rfl

/-- The south weight of z exceeds twice the difference of the two levels beside z by at least two. -/
private def Loose (u v : Nat) (z : Int) : Prop :=
  2 * columnLevel u v (z-1) + 2 ≤ 2 * columnLevel u v (z+1) + edgeWeight u v (axisHalfEdge z) ∧
  2 * columnLevel u v (z+1) + 2 ≤ 2 * columnLevel u v (z-1) + edgeWeight u v (axisHalfEdge z)

/-- The crossings counted in a prefix are active crossings on the ray. Copied from the private declaration of this name in
CumulativeRises.lean. -/
private theorem crossings_le_ray (u v : Nat) (west : Bool) (n : Nat) :
    riseCrossings u v west n ≤ lapTally u (CrossesRay (riseColumn west 0)) (v-u) := by
  cases west with
  | true =>
    have e0 : riseColumn true 0 = -2 := rfl
    exact window_tally_mono u v _ _ fun t _ _ ⟨c, _, _, h2, g⟩ => ⟨c, ⟨by omega, g⟩, by omega⟩
  | false =>
    have e0 : riseColumn false 0 = 2 := rfl
    exact window_tally_mono u v _ _ fun t _ _ ⟨c, _, h1, _, g⟩ => ⟨c, ⟨by omega, g⟩, by omega⟩

/-- From index n to n + 1 the crossing count grows by the south weight of the column between them. -/
private theorem step_data (u v : Nat) (hle : u ≤ v) (west : Bool) (n : Nat) :
    riseCrossings u v west (n+1) = riseCrossings u v west n + edgeWeight u v (axisHalfEdge (stepColumn west n)) ∧
    ((riseLevel u v west n = columnLevel u v (stepColumn west n + 1) ∧
        riseLevel u v west (n+1) = columnLevel u v (stepColumn west n - 1)) ∨
     (riseLevel u v west n = columnLevel u v (stepColumn west n - 1) ∧
        riseLevel u v west (n+1) = columnLevel u v (stepColumn west n + 1))) := by
  have z0 := step_west n
  have z1 := step_east n
  cases west with
  | true =>
    have c0 : riseColumn true n = -(2 * ((n : Int) + 1)) := rfl
    have c1 : riseColumn true (n+1) = -(2 * (((n+1 : Nat) : Int) + 1)) := rfl
    have e0 : riseColumn true n = stepColumn true n + 1 := by omega
    have e1 : riseColumn true (n+1) = stepColumn true n - 1 := by omega
    refine ⟨?_, Or.inl ⟨congrArg (columnLevel u v) e0, congrArg (columnLevel u v) e1⟩⟩
    show crossingsBetween u v (riseColumn true (n+1)) (-2) = crossingsBetween u v (riseColumn true n) (-2) + _
    rw [e0, e1]
    generalize stepColumn true n = z at *
    have s := crossings_between_add u v (z-1) (z+1) (-2) (by omega) (by omega) (by omega)
    have w := crossings_between_adjacent u v hle (z-1) (by omega)
    rw [show z - 1 + 2 = z + 1 by omega, Int.sub_add_cancel] at w
    omega
  | false =>
    have c0 : riseColumn false n = 2 * ((n : Int) + 1) := rfl
    have c1 : riseColumn false (n+1) = 2 * (((n+1 : Nat) : Int) + 1) := rfl
    have e0 : riseColumn false n = stepColumn false n - 1 := by omega
    have e1 : riseColumn false (n+1) = stepColumn false n + 1 := by omega
    refine ⟨?_, Or.inr ⟨congrArg (columnLevel u v) e0, congrArg (columnLevel u v) e1⟩⟩
    show crossingsBetween u v 2 (riseColumn false (n+1)) = crossingsBetween u v 2 (riseColumn false n) + _
    rw [e0, e1]
    generalize stepColumn false n = z at *
    have s := crossings_between_add u v 2 (z-1) (z+1) (by omega) (by omega) (by omega)
    have w := crossings_between_adjacent u v hle (z-1) (by omega)
    rw [show z - 1 + 2 = z + 1 by omega, Int.sub_add_cancel] at w
    omega

section Window
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
include hu hv huv h

/-- The slack C n + 2 J n - 4 P n does not decrease in one step, and it grows by at least two in a loose step. -/
private theorem step_slack (west : Bool) (n : Nat) :
    riseCrossings u v west n + 2 * riseLevel u v west n + 4 * risePrefix u v west (n+1) ≤
      riseCrossings u v west (n+1) + 2 * riseLevel u v west (n+1) + 4 * risePrefix u v west n ∧
    (Loose u v (stepColumn west n) →
      riseCrossings u v west n + 2 * riseLevel u v west n + 4 * risePrefix u v west (n+1) + 2 ≤
        riseCrossings u v west (n+1) + 2 * riseLevel u v west (n+1) + 4 * risePrefix u v west n) := by
  obtain ⟨c, l⟩ := step_data u v (Nat.le_of_lt huv) west n
  have p : risePrefix u v west (n+1) =
    risePrefix u v west n + (riseLevel u v west (n+1) - riseLevel u v west n) := rfl
  have odd : stepColumn west n % 2 = 1 := by
    have z0 := step_west n
    have z1 := step_east n
    cases west <;> omega
  have a := adjacent_level_bound u v hu hv huv h (stepColumn west n - 1) (by omega)
  rw [show stepColumn west n - 1 + 2 = stepColumn west n + 1 by omega, Int.sub_add_cancel] at a
  unfold Loose
  constructor
  · omega
  · intro g
    omega

/-- The slack does not decrease between the indices n and n + k. Adapted from the private declaration of this name in
CumulativeRises.lean. -/
private theorem slack_mono (west : Bool) (n : Nat) : ∀ k : Nat,
    riseCrossings u v west n + 2 * riseLevel u v west n + 4 * risePrefix u v west (n+k) ≤
      riseCrossings u v west (n+k) + 2 * riseLevel u v west (n+k) + 4 * risePrefix u v west n
  | 0 => Nat.le_refl _
  | k+1 => by
    have ih := slack_mono west n k
    have s := (step_slack u v hu hv huv h west (n+k)).1
    rw [show n + (k+1) = n + k + 1 from rfl]
    omega

/-- After index n the ray bound retains the slack at n. -/
private theorem slack_tail (west : Bool) (n : Nat) :
    riseCrossings u v west n + 2 * riseLevel u v west n + 4 * rayRises u v west ≤
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 4 * risePrefix u v west n := by
  obtain ⟨N, hN⟩ := ray_rises_stable u v hu hv huv h west
  have e := hN (n+N) (by omega)
  have c := crossings_le_ray u v west (n+N)
  have m := slack_mono u v hu hv huv h west n N
  omega

/-- One loose step leaves a surplus of two in the ray bound. -/
private theorem one_loose (west : Bool) (n : Nat) (hl : Loose u v (stepColumn west n)) :
    4 * rayRises u v west + 2 ≤
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 2 * riseLevel u v west 0 := by
  have a := rise_prefix_bound u v hu hv huv h west n
  have b := (step_slack u v hu hv huv h west n).2 hl
  have c := slack_tail u v hu hv huv h west (n+1)
  omega

/-- Two different loose steps on one ray leave a surplus of four in the ray bound. -/
private theorem two_loose (west : Bool) (n m : Nat) (hnm : n < m) (hn : Loose u v (stepColumn west n))
    (hm : Loose u v (stepColumn west m)) :
    4 * rayRises u v west + 4 ≤
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 2 * riseLevel u v west 0 := by
  have a := rise_prefix_bound u v hu hv huv h west n
  have b := (step_slack u v hu hv huv h west n).2 hn
  have k := slack_mono u v hu hv huv h west (n+1) (m-(n+1))
  rw [show n + 1 + (m-(n+1)) = m by omega] at k
  have b' := (step_slack u v hu hv huv h west m).2 hm
  have c := slack_tail u v hu hv huv h west (m+1)
  omega

/-- If F + 2s ≤ 4V + 2, where s is the sum of the levels at ±2, no two different odd columns of distance at least three are
both loose. -/
private theorem not_both_loose
    (hF : lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2) ≤ 4 * (rayRises u v true + rayRises u v false) + 2)
    (y z : Int) (hy : y % 2 = 1) (hz : z % 2 = 1) (fy : y ≤ -3 ∨ 3 ≤ y) (fz : z ≤ -3 ∨ 3 ≤ z) (hne : y ≠ z)
    (ly : Loose u v y) (lz : Loose u v z) : False := by
  have bW : 4 * rayRises u v true ≤ lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) :=
    ray_rises_bound u v hu hv huv h true
  have bE : 4 * rayRises u v false ≤ lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 :=
    ray_rises_bound u v hu hv huv h false
  have oW : ∀ n, Loose u v (stepColumn true n) →
      4 * rayRises u v true + 2 ≤ lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) :=
    fun n l => one_loose u v hu hv huv h true n l
  have oE : ∀ n, Loose u v (stepColumn false n) →
      4 * rayRises u v false + 2 ≤ lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 :=
    fun n l => one_loose u v hu hv huv h false n l
  have tW : ∀ n m, n < m → Loose u v (stepColumn true n) → Loose u v (stepColumn true m) →
      4 * rayRises u v true + 4 ≤ lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) :=
    fun n m g l l' => two_loose u v hu hv huv h true n m g l l'
  have tE : ∀ n m, n < m → Loose u v (stepColumn false n) → Loose u v (stepColumn false m) →
      4 * rayRises u v false + 4 ≤ lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 :=
    fun n m g l l' => two_loose u v hu hv huv h false n m g l l'
  have index : ∀ x : Int, x % 2 = 1 → (x ≤ -3 ∨ 3 ≤ x) →
      (x < 0 ∧ ∃ n, x = stepColumn true n) ∨ (0 < x ∧ ∃ n, x = stepColumn false n) := by
    intro x hx fx
    rcases fx with g | g
    · refine Or.inl ⟨by omega, ((-x-3)/2).toNat, ?_⟩
      rw [step_west]
      omega
    · refine Or.inr ⟨by omega, ((x-3)/2).toNat, ?_⟩
      rw [step_east]
      omega
  rcases index y hy fy with ⟨-, n, rfl⟩ | ⟨-, n, rfl⟩ <;> rcases index z hz fz with ⟨-, m, rfl⟩ | ⟨-, m, rfl⟩
  · rcases Nat.lt_trichotomy n m with g | g | g
    · have := tW n m g ly lz
      omega
    · exact hne (congrArg _ g)
    · have := tW m n g lz ly
      omega
  · have := oW n ly
    have := oE m lz
    omega
  · have := oE n ly
    have := oW m lz
    omega
  · rcases Nat.lt_trichotomy n m with g | g | g
    · have := tE n m g ly lz
      omega
    · exact hne (congrArg _ g)
    · have := tE m n g lz ly
      omega

/-- If the levels at ±2 are zero, a selected interface is tight or its odd column is loose. -/
private theorem tight_or_loose (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) (i z : Int)
    (hi : SelectedInterface u v i z) :
    edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i ∨ Loose u v z := by
  obtain ⟨hl, hz, hfar, hsmall⟩ := zero_selected_geometry u v hs i z hi
  have he := hl.2.1
  have even := edgeWeight_even u v huv _ (delta_south u v hu hv h z)
  have even' : edgeWeight u v (axisHalfEdge z) % 2 = 0 := even
  have zero : columnLevel u v (2*z-i) = 0 := by
    have : ¬ 7 ≤ edgeWeight u v ⟨(2*z-i,0),Side.north⟩ := fun g => hsmall ⟨by omega, by omega, g⟩
    unfold columnLevel
    omega
  have a := adjacent_level_bound u v hu hv huv h (z-1) (by omega)
  rw [show z - 1 + 2 = z + 1 by omega, Int.sub_add_cancel] at a
  unfold Loose
  rcases hz with e | e
  · rw [show 2*z-i = z-1 by omega] at zero
    rw [show i = z+1 by omega]
    omega
  · rw [show 2*z-i = z+1 by omega] at zero
    rw [show i = z-1 by omega]
    omega

end Window

/-- **A tight interface exists.** If v - u = 8V + 6, some selected interface (i, z) has south weight at z equal to twice the
level of i. The large columns may lie on one ray or on both, and there may be only one of them. -/
theorem six_equality_tight_interface (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 6) :
    ∃ i z : Int, SelectedInterface u v i z ∧
      edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i := by
  obtain ⟨-, -, -, -, ha, hb, -, -, hF⟩ := six_equality_zero_profile u v hu hv huv h heq
  have hs : columnLevel u v (-2) + columnLevel u v 2 = 0 := by omega
  obtain ⟨i, k, hi, hk, hne⟩ := zero_selected_interfaces u v hu hv huv h hs
  rcases tight_or_loose u v hu hv huv h hs i (i+1) hi with t | li
  · exact ⟨i, i+1, hi, t⟩
  rcases tight_or_loose u v hu hv huv h hs k (k-1) hk with t | lk
  · exact ⟨k, k-1, hk, t⟩
  have gi := zero_selected_geometry u v hs i (i+1) hi
  have gk := zero_selected_geometry u v hs k (k-1) hk
  have ei := gi.1.2.1
  have ek := gk.1.2.1
  exact (not_both_loose u v hu hv huv h (by omega) (i+1) (k-1) (by omega) (by omega) gi.2.2.1 gk.2.2.1 hne li lk).elim

/-! ## The weights at a tight interface -/

/-- At a selected interface with levels zero at ±2 the link count is at most one if the origin has one double visit from each
block. -/
private theorem link_count_le_one (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (dL : lapTally u (blockDouble (0,0) .left) (v-u) = 1) (dR : lapTally u (blockDouble (0,0) .right) (v-u) = 1)
    (i z : Int) (hi : SelectedInterface u v i z) : linkCount u v i z ≤ 1 := by
  have one : ∀ b : Rotor, lapTally u (blockDouble (0,0) b) (v-u) = 1 := by
    intro b
    cases b
    · exact dL
    · exact dR
  obtain ⟨hl, hz, hfar, -⟩ := zero_selected_geometry u v hs i z hi
  rcases hi with hn | ⟨ho, hone⟩
  · have hd : i ≤ -4 ∨ 4 ≤ i := by
      have := hl.2.1
      rcases hn.2 with ⟨g, e, -⟩ | ⟨g, e, -⟩ <;> omega
    have c := near_link_charge u v hu hv huv h i z hn hd
    rw [one] at c
    exact c
  · have c := outer_link_charge u v hu hv huv h i z ho hone
    rw [one] at c
    exact c

/-- The side of (z, 0) away from i has weight at most one if the other even neighbour is not large. Copied from the private
declaration of this name in OddUses.lean. -/
private theorem away_weight_le_one (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hi : i % 2 = 0) (hz : z = i-1 ∨ z = i+1) (hfar : z ≤ -3 ∨ 3 ≤ z) (hsmall : ¬ LargeColumn u v (2*z-i)) :
    edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ ≤ 1 := by
  have w := not_large_side_weights u v hu hv huv h (2*z-i) (by omega) (by omega) hsmall
  rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
  · rw [show 2*z-i = z-1 by omega] at w
    have x := edgeWeight_east_west u v (z-1)
    rw [Int.sub_add_cancel] at x
    rw [r]
    show edgeWeight u v ⟨(z,0),Side.west⟩ ≤ 1
    omega
  · rw [show 2*z-i = z+1 by omega] at w
    have x := edgeWeight_east_west u v z
    rw [r]
    show edgeWeight u v ⟨(z,0),Side.east⟩ ≤ 1
    omega

/-- The units of the two blocks at a horizontal side differ by at most one between returns with equal return data. Copied from
the private declaration of this name in OddUses.lean. -/
private theorem units_balance (u v : Nat) (huv : u ≤ v) (h : BlankReturnDataEq u v) (x : Cell) (m : Side)
    (hm : m = Side.east ∨ m = Side.west) :
    blockUnits u v x (rS (oddColour x) m) ≤ blockUnits u v x (rS (oddColour x) m.opposite) + 1 ∧
    blockUnits u v x (rS (oddColour x) m.opposite) ≤ blockUnits u v x (rS (oddColour x) m) + 1 := by
  have b := block_balance u v huv x (h.2.1 x)
  have t : ∀ (col : Bool) (m : Side), (m = Side.east ∨ m = Side.west) →
      (rS col m = .left ∧ rS col m.opposite = .right) ∨ (rS col m = .right ∧ rS col m.opposite = .left) := by
    intro col m hm
    rcases hm with rfl | rfl <;> cases col <;> decide
  rcases t (oddColour x) m hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; exact b
  · rw [e1, e2]; exact b.symm

/-- The vertical and the horizontal weights of a cell have the same sum. -/
private theorem weights_ns_ew (u v : Nat) (hle : u ≤ v) (x : Cell) :
    edgeWeight u v ⟨x,Side.north⟩ + edgeWeight u v ⟨x,Side.south⟩ =
      edgeWeight u v ⟨x,Side.east⟩ + edgeWeight u v ⟨x,Side.west⟩ := by
  have e := indSum_ns_ew u x (v-u)
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at e
  exact e

/-- A half-edge of weight zero is not used on any lap of [u, v). Copied from the private declaration of this name in
EndCrossings.lean. -/
private theorem unused_of_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

/-- If a side s of x is not used on the lap at t, the visits to x are the uses of the opposite side. -/
private theorem visits_of_unused (t : Nat) (x : Cell) (s : Side)
    (hs : ¬ OnGamma (lapIter t Parity.blank) ⟨x,s.opposite⟩) :
    visitCount (lapIter t Parity.blank) x ≤ 1 ∧
    (0 < visitCount (lapIter t Parity.blank) x ↔ OnGamma (lapIter t Parity.blank) ⟨x,s⟩) := by
  have k : _ = visitCount (lapIter t Parity.blank) x := ind_opp t 0 x s
  have z : ind t 0 ⟨x,s.opposite⟩ = 0 := (ind_zero_iff t 0 _).mpr hs
  have l := ind_le_one t 0 ⟨x,s⟩
  refine ⟨by omega, fun g => (ind_one_iff t 0 ⟨x,s⟩).mp (by omega), fun g => ?_⟩
  have := (ind_one_iff t 0 ⟨x,s⟩).mpr g
  omega

/-- **Seven and three single visits.** Let v - u = 8V + 6 and let (i, z) be any selected interface whose south weight at z is
twice the level of i. Then the level is one, exactly one lap uses the link without the south side of (z, 0), and that lap is odd.
The side weights of (i, 0) are 7 north, 0 south, 3 at the link and 4 opposite. Those of (z, 0) are 1 north, 2 south, 3 at the
link and 0 opposite. No lap of [u, v) visits either cell twice. -/
theorem six_tight_interface_visits (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 6)
    (i z : Int) (hsel : SelectedInterface u v i z)
    (ht : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i) :
    let m := linkSide i z
    columnLevel u v i = 1 ∧
    linkCount u v i z = 1 ∧ oddLinks u v i z = 1 ∧
    edgeWeight u v ⟨(i,0),Side.north⟩ = 7 ∧
    edgeWeight u v ⟨(i,0),Side.south⟩ = 0 ∧
    edgeWeight u v ⟨(i,0),m.opposite⟩ = 3 ∧
    edgeWeight u v ⟨(i,0),m⟩ = 4 ∧
    edgeWeight u v ⟨(z,0),Side.north⟩ = 1 ∧
    edgeWeight u v ⟨(z,0),Side.south⟩ = 2 ∧
    edgeWeight u v ⟨(z,0),m⟩ = 3 ∧
    edgeWeight u v ⟨(z,0),m.opposite⟩ = 0 ∧
    visitTotal u v (i,0) = 7 ∧ visitTotal u v (z,0) = 3 ∧
    ∀ t : Nat, u ≤ t → t < v →
      visitCount (lapIter t Parity.blank) (i,0) ≤ 1 ∧
      visitCount (lapIter t Parity.blank) (z,0) ≤ 1 := by
  intro m
  have hle := Nat.le_of_lt huv
  obtain ⟨-, -, dL, dR, ha, hb, -⟩ := six_equality_zero_profile u v hu hv huv h heq
  have hs : columnLevel u v (-2) + columnLevel u v 2 = 0 := by omega
  obtain ⟨hl, hz, hfar, hsmall⟩ := zero_selected_geometry u v hs i z hsel
  have le1 := link_count_le_one u v hu hv huv h hs dL dR i z hsel
  obtain ⟨c1, -, c3⟩ := interface_exact_charges u v hu hv huv h i z hl hz hfar hsmall ht
  have parts := links_partition u v i z
  have hN := hl.2.2
  have pos : 1 ≤ columnLevel u v i := by
    unfold columnLevel
    omega
  have J1 : columnLevel u v i = 1 := by omega
  have S2 : edgeWeight u v ⟨(z,0),Side.south⟩ = 2 := by
    have : edgeWeight u v ⟨(z,0),Side.south⟩ = 2 * columnLevel u v i := ht
    omega
  have A3 : edgeWeight u v ⟨(z,0),linkSide i z⟩ = 3 := by omega
  have B0 : edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ = 0 := by
    have hm := linkSide_horizontal i z
    have B1 := away_weight_le_one u v hu hv huv h i z hl.2.1 hz hfar hsmall
    obtain ⟨C, k1, k2, -⟩ := cell_block_counts u v hle (z,0) (linkSide i z) hm
    have b := units_balance u v hle h (z,0) (linkSide i z) hm
    omega
  have sumZ := weights_ns_ew u v hle (z,0)
  have sumI := weights_ns_ew u v hle (i,0)
  have totZ := visitTotal_eq_east_add_west hle (z,0)
  have totI := visitTotal_eq_east_add_west hle (i,0)
  have bal := even_side_balance u v huv h i hl.2.1 hl.1
  have sides : edgeWeight u v ⟨(i,0),(linkSide i z).opposite⟩ = 3 ∧
      edgeWeight u v ⟨(i,0),linkSide i z⟩ = 4 ∧
      edgeWeight u v ⟨(i,0),Side.north⟩ = 7 ∧ edgeWeight u v ⟨(i,0),Side.south⟩ = 0 ∧
      edgeWeight u v ⟨(z,0),Side.north⟩ = 1 ∧
      visitTotal u v (i,0) = 7 ∧ visitTotal u v (z,0) = 3 := by
    rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
    · have x := edgeWeight_east_west u v z
      rw [show z + 1 = i by omega] at x
      rw [r] at A3 B0 ⊢
      have o : Side.east.opposite = Side.west := rfl
      rw [o] at B0 ⊢
      omega
    · have x := edgeWeight_east_west u v i
      rw [← e] at x
      rw [r] at A3 B0 ⊢
      have o : Side.west.opposite = Side.east := rfl
      rw [o] at B0 ⊢
      omega
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sides
  refine ⟨J1, by omega, by omega, s3, s4, s1, s2, s5, S2, A3, B0, s6, s7, fun t h1 h2 => ⟨?_, ?_⟩⟩
  · exact (visits_of_unused t (i,0) Side.north (unused_of_zero u v _ s4 t h1 h2)).1
  · exact (visits_of_unused t (z,0) (linkSide i z) (unused_of_zero u v _ B0 t h1 h2)).1

/-! ## Tallies

`tally_witness`, `tally_pos` and `tally_unique` are copies of the private declarations of these names in EqualityProfiles.lean. -/

open Classical in
private theorem tally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + (if P (u+n) then 1 else 0) := rfl

private theorem tally_witness (u : Nat) (P : Nat → Prop) :
    ∀ n, 0 < lapTally u P n → ∃ t, u ≤ t ∧ t < u + n ∧ P t
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n+1, h => by
    by_cases hP : P (u+n)
    · exact ⟨u+n, by omega, by omega, hP⟩
    · rw [tally_step, ite_eq_right hP] at h
      obtain ⟨t, h1, h2, h3⟩ := tally_witness u P n h
      exact ⟨t, h1, by omega, h3⟩

private theorem tally_pos (u : Nat) (P : Nat → Prop) (t : Nat) (ht : u ≤ t) (hP : P t) :
    ∀ n, t < u + n → 0 < lapTally u P n
  | 0, h => by omega
  | n+1, h => by
    rw [tally_step]
    by_cases e : t = u + n
    · rw [← e, ite_eq_left hP]
      omega
    · have := tally_pos u P t ht hP n (by omega)
      omega

private theorem tally_unique (u : Nat) (P : Nat → Prop) (p q : Nat) (hp : u ≤ p) (hq : u ≤ q) (hP : P p) (hQ : P q) :
    ∀ n, lapTally u P n ≤ 1 → p < u + n → q < u + n → p = q
  | 0, _, h, _ => by omega
  | n+1, h1, h2, h3 => by
    rw [tally_step] at h1
    by_cases e : p = u + n
    · by_cases e' : q = u + n
      · omega
      · have := tally_pos u P q hq hQ n (by omega)
        rw [← e, ite_eq_left hP] at h1
        omega
    · by_cases e' : q = u + n
      · have := tally_pos u P p hp hP n (by omega)
        rw [← e', ite_eq_left hQ] at h1
        omega
      · exact tally_unique u P p q hp hq hP hQ n (by omega) (by omega) (by omega)

/-! ## The first visit -/

private theorem mate_table : ∀ (T : Tile) (s : Side), (s = Side.east ∨ s = Side.west) →
    T.mate s = Side.south ∨ (T.mate s = Side.north ∧ T.mate Side.north = s) := by
  intro T s hs
  rcases hs with rfl | rfl <;> cases T <;> decide

/-- A horizontal side of odd weight in row zero is paired with north at u. If it were paired with south, whose label difference
is zero, its weight would be even. -/
private theorem odd_side_north (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (x : Int) (s : Side) (hs : s = Side.east ∨ s = Side.west) (odd : edgeWeight u v ⟨(x,0),s⟩ % 2 = 1) :
    (tiling (lapIter u Parity.blank) (x,0)).mate s = Side.north ∧
    (tiling (lapIter u Parity.blank) (x,0)).mate Side.north = s := by
  rcases mate_table (tiling (lapIter u Parity.blank) (x,0)) s hs with e | e
  · have a : labelDifference u v ⟨(x,0),(tiling (lapIter u Parity.blank) (x,0)).mate s⟩ = labelDifference u v ⟨(x,0),s⟩ :=
      (labelDifference_admissible u v hu hv h).arc_constant ⟨(x,0),s⟩
    rw [e, delta_south u v hu hv h x] at a
    have := edgeWeight_even u v huv _ a.symm
    omega
  · exact e

/-- The tile of a cell without visits on the laps of [u, u + k) is the same at u + k as at u. -/
private theorem tile_const (u k : Nat) (x : Cell)
    (hz : ∀ j, j < k → visitCount (lapIter (u+j) Parity.blank) x = 0) :
    tiling (lapIter (u+k) Parity.blank) x = tiling (lapIter u Parity.blank) x := by
  have e := symbol_const u x k hz
  show Tile.ofRotor (oddColour x) (rotorOf (lapIter (u+k) Parity.blank x)) =
    Tile.ofRotor (oddColour x) (rotorOf (lapIter u Parity.blank x))
  rw [e]

/-! `origin_table`, `horizontal_table`, `west_charge` and `east_charge` are copies of the private declarations of these names in
EndCrossings.lean and EqualityProfiles.lean. -/

private theorem origin_table : ∀ r : Rotor,
    (r = .left ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.west) ∨
    (r = .right ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.east) := by
  intro r
  cases r <;> decide

private theorem horizontal_table : ∀ T : Tile,
    (T.mate Side.east = Side.south ∧ T.mate Side.south = Side.east ∧ T.mate Side.west = Side.north) ∨
    (T.mate Side.west = Side.south ∧ T.mate Side.south = Side.west ∧ T.mate Side.east = Side.north) := by
  intro T
  cases T <;> decide

/-- A lap crossing at -1 without the outward side of (-1, 0) and with a north use in row zero visits the origin twice in the
block `right`. -/
private theorem west_charge (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩)
    (i : Int) (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) : blockDouble (0,0) .right t := by
  have m := onGamma_mate (lapIter t Parity.blank) (-1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.west⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
    (onGamma_cross (lapIter t Parity.blank) ⟨(0,0),Side.west⟩).symm
  rcases horizontal_table (tiling (lapIter t Parity.blank) (-1,0)) with ⟨e1, e2, -⟩ | ⟨-, e2, -⟩
  · rw [e2] at m
    have hW := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨-, r⟩ | ⟨r, r'⟩
    · exact absurd hN (reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inl ⟨r, e1⟩) i)
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.east := r'
      rw [r2] at o
      have hE := o.mpr (onGamma_axis _)
      refine ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
  · rw [e2] at m
    exact absurd (m.mpr hs) hw

/-- A lap crossing at 1 without the outward side of (1, 0) and with a north use in row zero visits the origin twice in the
block `left`. -/
private theorem east_charge (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩)
    (i : Int) (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) : blockDouble (0,0) .left t := by
  have m := onGamma_mate (lapIter t Parity.blank) (1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.east⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
    onGamma_cross (lapIter t Parity.blank) ⟨(1,0),Side.west⟩
  rcases horizontal_table (tiling (lapIter t Parity.blank) (1,0)) with ⟨-, e2, -⟩ | ⟨e1, e2, -⟩
  · rw [e2] at m
    exact absurd (m.mpr hs) hw
  · rw [e2] at m
    have hE := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨r, r'⟩ | ⟨-, r⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.west := r'
      rw [r2] at o
      have hW := o.mpr (onGamma_axis _)
      refine ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
    · exact absurd hN (reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inr ⟨r, e1⟩) i)

/-- If the levels at ±2 are zero, a lap of [u, v) that crosses row zero at i - z = ±1 and uses a north side of row zero visits
the origin twice, from the block `rayBlock (z-i)`. -/
private theorem crossing_double (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) (i z : Int) (hz : z = i-1 ∨ z = i+1)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)))
    (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) : blockDouble (0,0) (rayBlock (z-i)) t := by
  have small : ∀ k : Int, columnLevel u v k = 0 → ¬ LargeColumn u v k := by
    intro k e l
    have := l.2.2
    unfold columnLevel at e
    omega
  have zero := neighbour_outward_zero u v hu hv huv h
  rcases hz with e | e
  · rw [show i - z = 1 by omega] at hc
    rw [show z - i = -1 by omega]
    exact east_charge t hc (unused_of_zero u v _ (zero.2 (small 2 (by omega))) t ht htv) i hN
  · rw [show i - z = -1 by omega] at hc
    rw [show z - i = 1 by omega]
    exact west_charge t hc (unused_of_zero u v _ (zero.1 (small (-2) (by omega))) t ht htv) i hN

/-- **The first visit is common.** Let v - u = 8V + 6 and let (i, z) be any selected interface whose south weight at z is twice
the level of i. The first lap q of [u, v) that visits (i, 0) or (z, 0) visits each of them once, using north and the common link.
It is odd, it crosses row zero at i - z, and it visits the origin twice from the block `rayBlock (z-i)`. It is the only lap of
[u, v) that uses the link without the south side of (z, 0). Later laps may use the link together with that south side. -/
theorem six_tight_interface_first_lap (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 6)
    (i z : Int) (hsel : SelectedInterface u v i z)
    (ht : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i) :
    let m := linkSide i z
    ∃ q : Nat, u ≤ q ∧ q < v ∧ q % 2 = 1 ∧
      (∀ t : Nat, u ≤ t → t < q →
        visitCount (lapIter t Parity.blank) (i,0) = 0 ∧
        visitCount (lapIter t Parity.blank) (z,0) = 0) ∧
      visitCount (lapIter q Parity.blank) (i,0) = 1 ∧
      visitCount (lapIter q Parity.blank) (z,0) = 1 ∧
      linkAlone i z q ∧
      (∀ t : Nat, u ≤ t → t < v → (linkAlone i z t ↔ t = q)) ∧
      OnGamma (lapIter q Parity.blank) ⟨(i,0),Side.north⟩ ∧
      OnGamma (lapIter q Parity.blank) ⟨(z,0),Side.north⟩ ∧
      (tiling (lapIter q Parity.blank) (i,0)).mate Side.north = m.opposite ∧
      (tiling (lapIter q Parity.blank) (z,0)).mate Side.north = m ∧
      OnGamma (lapIter q Parity.blank) (axisHalfEdge (i-z)) ∧
      blockDouble (0,0) (rayBlock (z-i)) q := by
  intro m
  obtain ⟨-, -, -, -, ha, hb, -⟩ := six_equality_zero_profile u v hu hv huv h heq
  have hs : columnLevel u v (-2) + columnLevel u v 2 = 0 := by omega
  obtain ⟨-, hz, -, -⟩ := zero_selected_geometry u v hs i z hsel
  obtain ⟨-, L1, O1, -, SI, AI, -, -, -, AZ, BZ, -, -, cap⟩ := six_tight_interface_visits u v hu hv huv h heq i z hsel ht
  have hm : m = Side.east ∨ m = Side.west := linkSide_horizontal i z
  have hm' : m.opposite = Side.east ∨ m.opposite = Side.west := by
    rcases hm with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- the link joins the two cells
  have link : ∀ t, OnGamma (lapIter t Parity.blank) ⟨(i,0),m.opposite⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩ := by
    intro t
    have x := onGamma_cross (lapIter t Parity.blank) ⟨(z,0),linkSide i z⟩
    have e : cross ⟨(z,0),linkSide i z⟩ = ⟨(i,0),(linkSide i z).opposite⟩ := by
      rcases link_cases i z hz with ⟨-, r, c⟩ | ⟨-, r, c⟩
      · rw [c, r]; rfl
      · rw [c, r]; rfl
    rw [e] at x
    exact x
  -- the visits to each cell, lap by lap
  have visI := fun t (h1 : u ≤ t) (h2 : t < v) => (visits_of_unused t (i,0) Side.north (unused_of_zero u v _ SI t h1 h2)).2
  have visZ := fun t (h1 : u ≤ t) (h2 : t < v) => (visits_of_unused t (z,0) m (unused_of_zero u v _ BZ t h1 h2)).2
  -- the odd witness of the link, and the least lap that visits either cell
  obtain ⟨w, w1, w2, w3, w4⟩ := tally_witness u (fun t => t % 2 = 1 ∧ linkAlone i z t) (v-u) (Nat.lt_of_lt_of_eq Nat.one_pos O1.symm)
  have wv : w < v := by omega
  obtain ⟨k, k1, k2, k3⟩ := exists_first
    (fun k => 0 < visitCount (lapIter (u+k) Parity.blank) (i,0) ∨ 0 < visitCount (lapIter (u+k) Parity.blank) (z,0))
    (w-u) ⟨w-u, Nat.le_refl _, by
      rw [Nat.add_sub_cancel' w1]
      exact Or.inr ((visZ w w1 wv).mpr w4.1)⟩
  have before : ∀ j, j < k → visitCount (lapIter (u+j) Parity.blank) (i,0) = 0 ∧
      visitCount (lapIter (u+j) Parity.blank) (z,0) = 0 := by
    intro j hj
    have := k3 j hj
    omega
  have qu : u ≤ u + k := by omega
  have qv : u + k < v := by omega
  obtain ⟨pI, pI'⟩ := odd_side_north u v hu hv huv h i m.opposite hm' (congrArg (· % 2) AI)
  obtain ⟨pZ, pZ'⟩ := odd_side_north u v hu hv huv h z m hm (congrArg (· % 2) AZ)
  rw [← tile_const u k (i,0) fun j hj => (before j hj).1] at pI pI'
  rw [← tile_const u k (z,0) fun j hj => (before j hj).2] at pZ pZ'
  have nI := onGamma_mate (lapIter (u+k) Parity.blank) (i,0) m.opposite
  have nZ := onGamma_mate (lapIter (u+k) Parity.blank) (z,0) m
  rw [pI] at nI
  rw [pZ] at nZ
  have used : OnGamma (lapIter (u+k) Parity.blank) ⟨(z,0),m⟩ := by
    rcases k2 with g | g
    · exact (link _).mp (nI.mp ((visI _ qu qv).mp g))
    · exact (visZ _ qu qv).mp g
  have hNI := nI.mpr ((link _).mpr used)
  have hNZ := nZ.mpr used
  have cI : visitCount (lapIter (u+k) Parity.blank) (i,0) = 1 := by
    have := (visI _ qu qv).mpr hNI
    have := (cap _ qu qv).1
    omega
  have cZ : visitCount (lapIter (u+k) Parity.blank) (z,0) = 1 := by
    have := (visZ _ qu qv).mpr used
    have := (cap _ qu qv).2
    omega
  have alone : linkAlone i z (u+k) := by
    refine ⟨used, fun g => ?_⟩
    have e : _ = visitCount (lapIter (u+k) Parity.blank) (z,0) := ind_ns (u+k) 0 (z,0)
    rw [(ind_one_iff (u+k) 0 ⟨(z,0),Side.north⟩).mpr hNZ, (ind_one_iff (u+k) 0 ⟨(z,0),Side.south⟩).mpr g] at e
    omega
  have unique : ∀ t, u ≤ t → t < v → linkAlone i z t → t = u + k := fun t h1 h2 g =>
    tally_unique u (linkAlone i z) t (u+k) h1 qu g alone (v-u) (Nat.le_of_eq L1) (by omega) (by omega)
  have odd : (u+k) % 2 = 1 := by
    rw [← unique w w1 wv w4]
    exact w3
  have hc := (zero_selected_odd_charge u v hu hv huv h hs i z hsel (u+k) qu qv odd alone).1
  refine ⟨u+k, qu, qv, odd, fun t h1 h2 => ?_, cI, cZ, alone,
    fun t h1 h2 => ⟨unique t h1 h2, fun e => e ▸ alone⟩, hNI, hNZ, pI', pZ', hc,
    crossing_double u v hu hv huv h hs i z hz (u+k) qu qv hc hNI⟩
  have b := before (t-u) (by omega)
  rw [Nat.add_sub_cancel' h1] at b
  exact b

end TurmiteLean.Highways.PlateauBoundary
