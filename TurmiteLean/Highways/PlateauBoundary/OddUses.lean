import TurmiteLean.Highways.PlateauBoundary.RiseSeparation

/-!
# Uses on odd laps and the parity-refined charges at an interface

**Conventions.** Count laps t in [u, v) by the parity of t. The functions `oddUses` and `evenUses` count uses of a given
half-edge. The functions `oddLinks` and `evenLinks` count laps that use `linkSide i z` at (z, 0) without using south there.
For arbitrary i and z this side is west if i < z and east otherwise. When the columns are adjacent it points towards i.

**Results.** The first three public theorems require no return data. The remaining six assume odd u < v with equal return
data on the blank history. No fixed separation is assumed.

* `odd_uses_tally` gives the increase in the halved cumulative counter on any half-edge over any window u ≤ v.
* `uses_partition` and `links_partition` give the two sums over lap parities.
* `horizontal_odd_uses_even` gives an even number of odd uses on each row-zero horizontal side.
  `south_use_split` divides the uses of each row-zero south side equally between the parities.

For the last four results let i be a large column of level J and z an adjacent odd column. At (z, 0) let A be the weight
of the link towards i, B the other horizontal weight and S the south weight.

* `link_use_split` gives exactly 2J odd uses of the link.
* `interface_parity_bounds` gives 2J ≤ oddLinks + S/2 and A ≤ evenLinks + S/2 + 2J.
* `interface_exact_charges` further assumes |z| ≥ 3, the other even neighbour 2z - i is not large, and S = 2J.
  Then oddLinks = J, evenLinks = A - 3J and the link count is A - 2J.
* `tight_interface_parity` retains the distance and neighbour hypotheses. Equality in the two-ray rise bound gives
  S = 2J, hence the exact parity counts and a witness on an odd lap in [u, v).

**Route.** Before each use the counter has the parity of the lap. Its half increases exactly on an odd use.
The second bit of each horizontal counter in row zero agrees at the two returns. With A among 4J - 1, 4J and 4J + 1
this forces 2J odd uses. At most S/2 laps of either parity use both the link and south, allowing for double visits.
Under the hypotheses of `interface_exact_charges`, B ≤ 1 and the block pairing south with the link has 2J + B units.
The other block has A - 2J units, giving a matching upper bound for the total link count.

These conditions do not establish the existence of a pair of returns with equal data. The proofs leave open whether
equality can hold in the separation bound for v - u.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The number of odd laps of [u, v) that use the half-edge p. -/
noncomputable def oddUses (u v : Nat) (p : LatticeHalfEdge) : Nat :=
  lapTally u (fun t => t % 2 = 1 ∧ OnGamma (lapIter t Parity.blank) p) (v-u)

/-- The number of even laps of [u, v) that use the half-edge p. -/
noncomputable def evenUses (u v : Nat) (p : LatticeHalfEdge) : Nat :=
  lapTally u (fun t => t % 2 = 0 ∧ OnGamma (lapIter t Parity.blank) p) (v-u)

/-- The number of odd laps of [u, v) that use the side of (z, 0) towards i and not its south side. -/
noncomputable def oddLinks (u v : Nat) (i z : Int) : Nat :=
  lapTally u (fun t => t % 2 = 1 ∧ linkAlone i z t) (v-u)

/-- The number of even laps of [u, v) that use the side of (z, 0) towards i and not its south side. -/
noncomputable def evenLinks (u v : Nat) (i z : Int) : Nat :=
  lapTally u (fun t => t % 2 = 0 ∧ linkAlone i z t) (v-u)

/-! ## Tallies -/

/-- One more lap adds its own one-lap tally. -/
private theorem tally_next (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + lapTally (u+n) P 1 :=
  congrArg (lapTally u P n + ·) (Nat.zero_add _).symm

private theorem tally_hit {P : Nat → Prop} {t : Nat} (h : P t) : lapTally t P 1 = 1 :=
  (Nat.zero_add _).trans (ite_eq_left h)

private theorem tally_miss {P : Nat → Prop} {t : Nat} (h : ¬ P t) : lapTally t P 1 = 0 :=
  (Nat.zero_add _).trans (ite_eq_right h)

/-- The odd and the even laps of a predicate add up to all its laps. -/
private theorem tally_parity (u : Nat) (P : Nat → Prop) : ∀ n,
    lapTally u (fun t => t % 2 = 1 ∧ P t) n + lapTally u (fun t => t % 2 = 0 ∧ P t) n = lapTally u P n
  | 0 => rfl
  | n+1 => by
    have ih := tally_parity u P n
    have s : lapTally (u+n) (fun t => t % 2 = 1 ∧ P t) 1 + lapTally (u+n) (fun t => t % 2 = 0 ∧ P t) 1 =
        lapTally (u+n) P 1 := by
      by_cases hP : P (u+n)
      · rcases Nat.mod_two_eq_zero_or_one (u+n) with e | e
        · rw [tally_miss fun g => by have := g.1; omega, tally_hit ⟨e, hP⟩, tally_hit hP]
        · rw [tally_hit ⟨e, hP⟩, tally_miss fun g => by have := g.1; omega, tally_hit hP]
      · rw [tally_miss fun g => hP g.2, tally_miss fun g => hP g.2, tally_miss hP]
    rw [tally_next u (fun t => t % 2 = 1 ∧ P t), tally_next u (fun t => t % 2 = 0 ∧ P t), tally_next u P]
    omega

/-- If P implies Q or R, the tally of P is at most the sum of the other two. -/
private theorem tally_cover (u : Nat) (P Q R : Nat → Prop) (h : ∀ t, P t → Q t ∨ R t) : ∀ n,
    lapTally u P n ≤ lapTally u Q n + lapTally u R n
  | 0 => Nat.zero_le _
  | n+1 => by
    have ih := tally_cover u P Q R h n
    rw [tally_next u P, tally_next u Q, tally_next u R]
    by_cases hP : P (u+n)
    · rw [tally_hit hP]
      rcases h _ hP with g | g
      · rw [tally_hit g]; omega
      · rw [tally_hit g]; omega
    · rw [tally_miss hP]; omega

/-- A positive tally has a lap. -/
private theorem tally_exists (u : Nat) (P : Nat → Prop) : ∀ n, 0 < lapTally u P n → ∃ t, u ≤ t ∧ t < u + n ∧ P t
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n+1, h => by
    by_cases hP : P (u+n)
    · exact ⟨u+n, by omega, by omega, hP⟩
    · rw [tally_next, tally_miss hP] at h
      obtain ⟨t, a, b, c⟩ := tally_exists u P n h
      exact ⟨t, a, by omega, c⟩

/-- The tally of the uses of p is its weight. -/
private theorem tally_uses (u : Nat) (p : LatticeHalfEdge) : ∀ n,
    lapTally u (fun t => OnGamma (lapIter t Parity.blank) p) n = indSum u p n
  | 0 => rfl
  | n+1 => by
    have ih := tally_uses u p n
    have l := ind_le_one u n p
    rw [tally_next, ih]
    show _ = indSum u p n + ind u n p
    by_cases hP : OnGamma (lapIter (u+n) Parity.blank) p
    · rw [tally_hit hP, (ind_one_iff u n p).mpr hP]
    · rw [tally_miss hP, (ind_zero_iff u n p).mpr hP]

/-! ## The halved counter -/

/-- The half of the counter of p over n laps from u. -/
private theorem half_count (u : Nat) (p : LatticeHalfEdge) : ∀ n,
    countAt u p / 2 + lapTally u (fun t => t % 2 = 1 ∧ OnGamma (lapIter t Parity.blank) p) n = countAt (u+n) p / 2
  | 0 => rfl
  | n+1 => by
    have ih := half_count u p n
    have st : countAt (u+(n+1)) p = countAt (u+n) p + ind (u+n) 0 p := countAt_step (u+n) p
    rw [tally_next]
    by_cases hP : OnGamma (lapIter (u+n) Parity.blank) p
    · have c := countAt_mod_two_on_gamma (u+n) p hP
      have e : ind (u+n) 0 p = 1 := (ind_one_iff (u+n) 0 p).mpr hP
      by_cases ho : (u+n) % 2 = 1
      · rw [tally_hit ⟨ho, hP⟩]; omega
      · rw [tally_miss fun g => ho g.1]; omega
    · have e : ind (u+n) 0 p = 0 := (ind_zero_iff (u+n) 0 p).mpr hP
      rw [tally_miss fun g => hP g.2]; omega

/-- **The odd-use tally.** For every half-edge and all u ≤ v, the number of uses on odd laps of [u, v) is the increase of the
halved cumulative counter. No return data are assumed. -/
theorem odd_uses_tally (u v : Nat) (huv : u ≤ v) (p : LatticeHalfEdge) :
    countAt u p / 2 + oddUses u v p = countAt v p / 2 := by
  have e := half_count u p (v-u)
  rw [Nat.add_sub_cancel' huv] at e
  exact e

/-- **Uses by parity.** The odd and the even uses of a half-edge add up to its weight. -/
theorem uses_partition (u v : Nat) (huv : u ≤ v) (p : LatticeHalfEdge) :
    oddUses u v p + evenUses u v p = edgeWeight u v p := by
  rw [edgeWeight_eq u v huv, ← tally_uses]
  exact tally_parity u _ (v-u)

/-- **Links by parity.** The odd and the even link laps add up to the link count. -/
theorem links_partition (u v : Nat) (i z : Int) :
    oddLinks u v i z + evenLinks u v i z = linkCount u v i z :=
  tally_parity u _ (v-u)

/-! ## Uses between returns with equal return data -/

/-- **Horizontal sides.** Between odd returns with equal return data every horizontal side in row zero has an even number of
odd uses. -/
theorem horizontal_odd_uses_even (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i : Int) (s : Side) (hs : s = Side.east ∨ s = Side.west) :
    oddUses u v ⟨(i,0),s⟩ % 2 = 0 := by
  have e := odd_uses_tally u v (Nat.le_of_lt huv) ⟨(i,0),s⟩
  have b := second_bit_preserved u v hu hv huv h i s hs
  omega

/-- **South sides.** The uses of a south side in row zero divide equally between the odd and the even laps. -/
theorem south_use_split (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (z : Int) :
    oddUses u v (axisHalfEdge z) = edgeWeight u v (axisHalfEdge z) / 2 ∧
    evenUses u v (axisHalfEdge z) = edgeWeight u v (axisHalfEdge z) / 2 := by
  have hle := Nat.le_of_lt huv
  have e := odd_uses_tally u v hle (axisHalfEdge z)
  have p := uses_partition u v hle (axisHalfEdge z)
  have w := countAt_add_edgeWeight hle (axisHalfEdge z)
  have s : edgeWeight u v (axisHalfEdge z) % 2 = 0 := edgeWeight_even u v huv _ (delta_south u v hu hv h z)
  omega

/-- The weight of the link at a large column of level J is 4J - 1, 4J or 4J + 1. -/
private theorem link_weight_range (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hi : LargeColumn u v i) (hz : z = i-1 ∨ z = i+1) :
    4 * columnLevel u v i ≤ edgeWeight u v ⟨(z,0),linkSide i z⟩ + 1 ∧
    edgeWeight u v ⟨(z,0),linkSide i z⟩ ≤ 4 * columnLevel u v i + 1 := by
  have b := even_side_balance u v huv h i hi.2.1 hi.1
  have m := north_weight_mod_eight u v hu hv huv h i hi.2.1 hi.1
  have j : columnLevel u v i = (edgeWeight u v ⟨(i,0),Side.north⟩ + 1) / 8 := rfl
  rcases link_cases i z hz with ⟨rfl, r, -⟩ | ⟨rfl, r, -⟩
  · have x := edgeWeight_east_west u v (i-1)
    rw [Int.sub_add_cancel] at x
    rw [r]
    omega
  · have x := edgeWeight_east_west u v i
    rw [r]
    omega

/-- **The link.** At a large column of level J the link has exactly 2J odd uses, and all its other uses are even. -/
theorem link_use_split (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hi : LargeColumn u v i) (hz : z = i-1 ∨ z = i+1) :
    oddUses u v ⟨(z,0),linkSide i z⟩ = 2 * columnLevel u v i ∧
    evenUses u v ⟨(z,0),linkSide i z⟩ + 2 * columnLevel u v i = edgeWeight u v ⟨(z,0),linkSide i z⟩ := by
  have hle := Nat.le_of_lt huv
  have r := link_weight_range u v hu hv huv h i z hi hz
  have o := horizontal_odd_uses_even u v hu hv huv h z _ (linkSide_horizontal i z)
  have e := odd_uses_tally u v hle ⟨(z,0),linkSide i z⟩
  have p := uses_partition u v hle ⟨(z,0),linkSide i z⟩
  have w := countAt_add_edgeWeight hle ⟨(z,0),linkSide i z⟩
  omega

/-! ## The charges at an interface -/

/-- In each parity, a use of the link is a link lap or a use of the south side. -/
private theorem uses_le_links (u v : Nat) (i z : Int) :
    oddUses u v ⟨(z,0),linkSide i z⟩ ≤ oddLinks u v i z + oddUses u v (axisHalfEdge z) ∧
    evenUses u v ⟨(z,0),linkSide i z⟩ ≤ evenLinks u v i z + evenUses u v (axisHalfEdge z) := by
  refine ⟨tally_cover u _ _ _ (fun t g => ?_) (v-u), tally_cover u _ _ _ (fun t g => ?_) (v-u)⟩
  · by_cases s : OnGamma (lapIter t Parity.blank) (axisHalfEdge z)
    · exact Or.inr ⟨g.1, s⟩
    · exact Or.inl ⟨g.1, g.2, s⟩
  · by_cases s : OnGamma (lapIter t Parity.blank) (axisHalfEdge z)
    · exact Or.inr ⟨g.1, s⟩
    · exact Or.inl ⟨g.1, g.2, s⟩

/-- **The bounds by parity.** At every large column i and adjacent odd column z, the odd link laps number at least 2J - S/2 and
the even ones at least A - 2J - S/2. The statement avoids subtraction. -/
theorem interface_parity_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hi : LargeColumn u v i) (hz : z = i-1 ∨ z = i+1) :
    2 * columnLevel u v i ≤ oddLinks u v i z + edgeWeight u v (axisHalfEdge z) / 2 ∧
    edgeWeight u v ⟨(z,0),linkSide i z⟩ ≤ evenLinks u v i z + edgeWeight u v (axisHalfEdge z) / 2 + 2 * columnLevel u v i := by
  have l := link_use_split u v hu hv huv h i z hi hz
  have s := south_use_split u v hu hv huv h z
  have c := uses_le_links u v i z
  omega

/-- The side of (z, 0) away from i has weight at most one if the other even neighbour is not large. -/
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

/-- The units of the two blocks at a horizontal side differ by at most one between returns with equal return data. -/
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

/-- **The exact charges.** Let i be large of level J and z an adjacent odd column of distance at least three whose other even
neighbour 2z - i is not large. If the south weight of (z, 0) is 2J, then there are J odd and A - 3J even link laps, A - 2J in
all, where A is the weight of the link. -/
theorem interface_exact_charges (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hi : LargeColumn u v i) (hz : z = i-1 ∨ z = i+1)
    (hfar : z ≤ -3 ∨ 3 ≤ z) (hsmall : ¬ LargeColumn u v (2*z-i))
    (hs : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i) :
    oddLinks u v i z = columnLevel u v i ∧
    evenLinks u v i z + 3 * columnLevel u v i = edgeWeight u v ⟨(z,0),linkSide i z⟩ ∧
    linkCount u v i z + 2 * columnLevel u v i = edgeWeight u v ⟨(z,0),linkSide i z⟩ := by
  have hle := Nat.le_of_lt huv
  have hm := linkSide_horizontal i z
  have r := link_weight_range u v hu hv huv h i z hi hz
  have hB := away_weight_le_one u v hu hv huv h i z hi.2.1 hz hfar hsmall
  obtain ⟨C, c1, c2, c3, -, c4, -⟩ := cell_block_counts u v hle (z,0) (linkSide i z) hm
  have b := units_balance u v hle h (z,0) (linkSide i z) hm
  have hs' : edgeWeight u v ⟨(z,0),Side.south⟩ = 2 * columnLevel u v i := hs
  have upper : linkCount u v i z + 2 * columnLevel u v i ≤ edgeWeight u v ⟨(z,0),linkSide i z⟩ := by
    have c4' : linkCount u v i z ≤ blockUnits u v (z,0) (rS (oddColour (z,0)) (linkSide i z).opposite) := c4
    clear c4
    omega
  have lower := interface_parity_bounds u v hu hv huv h i z hi hz
  have parts := links_partition u v i z
  clear c1 c2 c3 c4 b hB
  omega

/-! ## The tight case -/

/-- In the tight case the south weight of an odd column z of distance at least three is twice the difference of the levels of
its two even neighbours. -/
private theorem tight_south_weight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (ht : 4 * (rayRises u v true + rayRises u v false) =
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2))
    (z : Int) (hodd : z % 2 = 1) (hfar : z ≤ -3 ∨ 3 ≤ z) :
    edgeWeight u v (axisHalfEdge z) =
      2 * ((columnLevel u v (z-1) - columnLevel u v (z+1)) + (columnLevel u v (z+1) - columnLevel u v (z-1))) := by
  have w : 4 * rayRises u v true ≤ lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) :=
    ray_rises_bound u v hu hv huv h true
  have e : 4 * rayRises u v false ≤ lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 :=
    ray_rises_bound u v hu hv huv h false
  rcases hfar with hz | hz
  · obtain ⟨n, hn⟩ : ∃ n : Nat, z = -(2 * (n : Int)) - 3 := ⟨((-z-3)/2).toNat, by omega⟩
    have k : edgeWeight u v (axisHalfEdge (riseColumn true n - 1)) =
        2 * ((columnLevel u v (riseColumn true (n+1)) - columnLevel u v (riseColumn true n)) +
          (columnLevel u v (riseColumn true n) - columnLevel u v (riseColumn true (n+1)))) :=
      ray_rises_tight u v hu hv huv h true
        (show 4 * rayRises u v true = lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) by omega) n
    have c0 : riseColumn true n = z + 1 := by
      show -(2 * ((n : Int) + 1)) = z + 1
      omega
    have c1 : riseColumn true (n+1) = z - 1 := by
      show -(2 * (((n+1 : Nat) : Int) + 1)) = z - 1
      omega
    rw [c0, c1, Int.add_sub_cancel] at k
    exact k
  · obtain ⟨n, hn⟩ : ∃ n : Nat, z = 2 * (n : Int) + 3 := ⟨((z-3)/2).toNat, by omega⟩
    have k : edgeWeight u v (axisHalfEdge (riseColumn false n + 1)) =
        2 * ((columnLevel u v (riseColumn false (n+1)) - columnLevel u v (riseColumn false n)) +
          (columnLevel u v (riseColumn false n) - columnLevel u v (riseColumn false (n+1)))) :=
      ray_rises_tight u v hu hv huv h false
        (show 4 * rayRises u v false = lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 by omega) n
    have c0 : riseColumn false n = z - 1 := by
      show 2 * ((n : Int) + 1) = z - 1
      omega
    have c1 : riseColumn false (n+1) = z + 1 := by
      show 2 * (((n+1 : Nat) : Int) + 1) = z + 1
      omega
    rw [c0, c1, Int.sub_add_cancel] at k
    omega

/-- A large column has positive level, and a nonzero even column that is not large has level zero. -/
private theorem level_cases (u v : Nat) (i : Int) :
    (LargeColumn u v i → 1 ≤ columnLevel u v i) ∧
    (i % 2 = 0 → i ≠ 0 → ¬ LargeColumn u v i → columnLevel u v i = 0) := by
  unfold columnLevel
  refine ⟨fun l => ?_, fun hi hne hl => ?_⟩
  · have := l.2.2
    omega
  · have : ¬ 7 ≤ edgeWeight u v ⟨(i,0),Side.north⟩ := fun g => hl ⟨hne, hi, g⟩
    omega

/-- **The tight interface.** If the bound for the rises on the two rays is an equality, the exact charges hold at every large
column i and adjacent odd column z of distance at least three whose other even neighbour is not large. In particular some odd
lap of [u, v) uses the link without the south side of (z, 0). -/
theorem tight_interface_parity (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ht : 4 * (rayRises u v true + rayRises u v false) =
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2))
    (i z : Int) (hi : LargeColumn u v i) (hz : z = i-1 ∨ z = i+1)
    (hfar : z ≤ -3 ∨ 3 ≤ z) (hsmall : ¬ LargeColumn u v (2*z-i)) :
    oddLinks u v i z = columnLevel u v i ∧
    evenLinks u v i z + 3 * columnLevel u v i = edgeWeight u v ⟨(z,0),linkSide i z⟩ ∧
    ∃ t : Nat, u ≤ t ∧ t < v ∧ t % 2 = 1 ∧ linkAlone i z t := by
  have he := hi.2.1
  have south := tight_south_weight u v hu hv huv h ht z (by omega) hfar
  have zero := (level_cases u v (2*z-i)).2 (by omega) (by omega) hsmall
  have hs : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i := by
    rcases hz with hz | hz
    · rw [show 2*z-i = z-1 by omega] at zero
      rw [zero, show z+1 = i by omega] at south
      omega
    · rw [show 2*z-i = z+1 by omega] at zero
      rw [zero, show z-1 = i by omega] at south
      omega
  obtain ⟨c1, c2, -⟩ := interface_exact_charges u v hu hv huv h i z hi hz hfar hsmall hs
  have pos := (level_cases u v i).1 hi
  obtain ⟨t, a, b, c, d⟩ := tally_exists u (fun t => t % 2 = 1 ∧ linkAlone i z t) (v-u) (Nat.lt_of_lt_of_eq pos c1.symm)
  exact ⟨c1, c2, t, a, by omega, c, d⟩

end TurmiteLean.Highways.PlateauBoundary
