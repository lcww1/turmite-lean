import TurmiteLean.Highways.PlateauBoundary.EndCrossings
import TurmiteLean.Highways.PlateauEighteenLap.MarkedSpacing

/-!
# A lower bound for the separation from the ends of the large columns

**Setting.** u < v are odd returns of the blank LLRR history with equal return data and D = v - u is arbitrary. The ends are
those of `RayEnd`: on each ray that carries large columns, the nearest and the farthest one. They may coincide, and the large
columns between them need not be contiguous.

* `near_end_exists`, `outer_end_exists`: a ray with a large column has a near end and an outer end.
* `boundary_threshold`: if every end has north weight at least 8j - 1, with j ≥ 2, then 19j ≤ D + 2.
* `small_end_below_36`: if D < 36, then some end has north weight 7, 8 or 9.

**Scope.** The threshold is conditional on a high weight at every end. The second result concerns at least one end, which need
not be an outer one. Neither result excludes a pair of returns, bounds D from below without a hypothesis on weights, or
bounds the number of crossings on an opposite ray. It is not shown that a pair of returns with equal data exists. No fixed
value of D is assumed and no stage is evaluated.

**Route.** At the west neighbour of the origin write r for its outward weight and H and T for the numbers of singles and doubles
in its marked block. Its south weight is H + r. Use primes for the east neighbour and d for the total number of doubles at
the origin. Then 2(H + H') + 4(T + T') = D + d + r + r'. Under the high-weight hypothesis the omission bound and parity
give 8j + H + H' ≤ D.

* If neither distance-two column is large, r = r' = 0. Two boundary counts charge the two different classes of origin doubles.
* If exactly one is large, the origin neighbour on its side has outward weight at least 4j. Its marked doubles charge origin
  doubles pointing away from that side. A boundary count charges doubles pointing towards it. Only this neighbour can
  contribute marked doubles, so its individual spacing bound suffices.
* If both are large, r and r' are each at least 4j. Each odd column just beyond a far end has at least 2j south uses.
  These two sets of laps are disjoint from one another and from the south uses at both neighbours of the origin.

The arithmetic lemmas in all three cases give the common conclusion 19j ≤ D + 2.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-! ## Ends of a ray -/

/-- A nonempty set of integers that is bounded above has a greatest member. -/
private theorem greatest_exists (P : Int → Prop) (B : Int) (hB : ∀ i, P i → i ≤ B) (i₀ : Int) (h₀ : P i₀) :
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

/-- A nonempty set of integers that is bounded below has a least member. -/
private theorem least_exists (P : Int → Prop) (B : Int) (hB : ∀ i, P i → B ≤ i) (i₀ : Int) (h₀ : P i₀) :
    ∃ b, P b ∧ ∀ i, P i → b ≤ i := by
  obtain ⟨b, hb, hm⟩ := greatest_exists (fun i => P (-i)) (-B) (fun i hi => by have := hB _ hi; omega) (-i₀)
    (by simpa using h₀)
  exact ⟨-b, hb, fun i hi => by have := hm (-i) (by simpa using hi); omega⟩

/-- Large columns lie in a bounded interval: a large cell has been visited by the return `v`. -/
private theorem large_bounded (u v : Nat) (huv : u < v) :
    ∃ B : Nat, ∀ i : Int, LargeColumn u v i → -(B : Int) ≤ i ∧ i ≤ (B : Int) := by
  obtain ⟨l, hl⟩ := exists_visited_list v
  obtain ⟨B1, h1⟩ := exists_int_bound_on_list l (fun c => c.1)
  obtain ⟨B2, h2⟩ := exists_int_bound_on_list l (fun c => -c.1)
  refine ⟨B1 + B2, fun i hm => ?_⟩
  have hw := hm.2.2
  cases hvis : visitedIter v Parity.blank emptyVisited (i,0) with
  | false =>
    have hz := (blank_unvisited_counters_zero v (i,0) hvis .north).1
    rw [← countAt_eq] at hz
    have := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(i,0),Side.north⟩
    omega
  | true =>
    have hmem := (hl (i,0)).mp hvis
    have a : i < (B1 : Int) := h1 _ hmem
    have b : -i < (B2 : Int) := h2 _ hmem
    omega

/-- **Near ends.** A ray with a large column has one nearest to the origin. -/
theorem near_end_exists (u v : Nat) (huv : u < v) (k : Int) (hk : LargeColumn u v k) :
    (k < 0 → ∃ i z : Int, NearLargeColumn u v i z ∧ i < 0) ∧
    (0 < k → ∃ i z : Int, NearLargeColumn u v i z ∧ 0 < i) := by
  obtain ⟨B, hB⟩ := large_bounded u v huv
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨i, ⟨hi, hneg⟩, hm⟩ := greatest_exists (fun j => LargeColumn u v j ∧ j < 0) B
      (fun j hj => (hB j hj.1).2) k ⟨hk, h0⟩
    have he := hi.2.1
    exact ⟨i, i + 1, ⟨hi, Or.inl ⟨by omega, rfl, fun j hj hj0 => hm j ⟨hj, hj0⟩⟩⟩, hneg⟩
  · obtain ⟨i, ⟨hi, hpos⟩, hm⟩ := least_exists (fun j => LargeColumn u v j ∧ 0 < j) (-(B : Int))
      (fun j hj => (hB j hj.1).1) k ⟨hk, h0⟩
    have he := hi.2.1
    exact ⟨i, i - 1, ⟨hi, Or.inr ⟨by omega, rfl, fun j hj hj0 => hm j ⟨hj, hj0⟩⟩⟩, hpos⟩

/-- **Outer ends.** A ray with a large column has one farthest from the origin. -/
theorem outer_end_exists (u v : Nat) (huv : u < v) (k : Int) (hk : LargeColumn u v k) :
    (k < 0 → ∃ i z : Int, OuterLargeColumn u v i z ∧ i < 0) ∧
    (0 < k → ∃ i z : Int, OuterLargeColumn u v i z ∧ 0 < i) := by
  obtain ⟨B, hB⟩ := large_bounded u v huv
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨i, hi, hm⟩ := least_exists (LargeColumn u v) (-(B : Int)) (fun j hj => (hB j hj).1) k hk
    have he := hi.2.1
    have := hm k hk
    exact ⟨i, i - 1, ⟨hi, Or.inl ⟨by omega, rfl, hm⟩⟩, by omega⟩
  · obtain ⟨i, hi, hm⟩ := greatest_exists (LargeColumn u v) B (fun j hj => (hB j hj).2) k hk
    have he := hi.2.1
    have := hm k hk
    exact ⟨i, i + 1, ⟨hi, Or.inr ⟨by omega, rfl, hm⟩⟩, by omega⟩

/-! ## South uses at four columns -/

/-- On each lap exactly one odd column of row zero has a south use. -/
private theorem lap_south (u k : Nat) : ∃ a : Int, ∀ j : Int, j % 2 = 1 → j ≠ a → ind u k ⟨(j,0),Side.south⟩ = 0 := by
  obtain ⟨a, -, hiff⟩ := lap_crossings u k
  refine ⟨a, fun j hj hne => (ind_zero_iff u k _).mpr fun g => ?_⟩
  rcases (hiff j).mp g with h0 | h1
  · omega
  · exact hne h1

/-- Four odd columns, two of them the neighbours of the origin and one further out on each ray, share at most one south use
per lap. -/
private theorem four_souths (u : Nat) (y z : Int) (hy : y % 2 = 1) (hz : z % 2 = 1) (hy3 : y ≤ -3) (hz3 : 3 ≤ z) : ∀ n,
    indSum u ⟨(-1,0),Side.south⟩ n + indSum u ⟨(1,0),Side.south⟩ n +
      indSum u ⟨(y,0),Side.south⟩ n + indSum u ⟨(z,0),Side.south⟩ n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := four_souths u y z hy hz hy3 hz3 n
    obtain ⟨a, h0⟩ := lap_south u n
    have la := ind_le_one u n ⟨(-1,0),Side.south⟩
    have lb := ind_le_one u n ⟨(1,0),Side.south⟩
    have lc := ind_le_one u n ⟨(y,0),Side.south⟩
    have ld := ind_le_one u n ⟨(z,0),Side.south⟩
    have hm := h0 (-1) (by decide)
    have hp := h0 1 (by decide)
    have hq := h0 y hy
    have hr := h0 z hz
    have step : ind u n ⟨(-1,0),Side.south⟩ + ind u n ⟨(1,0),Side.south⟩ +
        ind u n ⟨(y,0),Side.south⟩ + ind u n ⟨(z,0),Side.south⟩ ≤ 1 := by
      clear ih h0
      by_cases ea : (-1 : Int) = a
      · have := hp (by omega)
        have := hq (by omega)
        have := hr (by omega)
        omega
      · have := hm ea
        by_cases eb : (1 : Int) = a
        · have := hq (by omega)
          have := hr (by omega)
          omega
        · have := hp eb
          by_cases ec : y = a
          · have := hr (by omega)
            omega
          · have := hq ec
            omega
    show indSum u ⟨(-1,0),Side.south⟩ n + ind u n ⟨(-1,0),Side.south⟩ +
      (indSum u ⟨(1,0),Side.south⟩ n + ind u n ⟨(1,0),Side.south⟩) +
      (indSum u ⟨(y,0),Side.south⟩ n + ind u n ⟨(y,0),Side.south⟩) +
      (indSum u ⟨(z,0),Side.south⟩ n + ind u n ⟨(z,0),Side.south⟩) ≤ n + 1
    clear hm hp hq hr la lb lc ld h0
    omega

/-! ## Arithmetic -/

/-- The relations at the origin: r, H, T belong to the west neighbour and r', H', T' to the east neighbour, dL and dR are the
double visits to the origin in the blocks `left` and `right`, and D is the separation. -/
private def OriginArith (D dL dR r r' H H' T T' : Nat) : Prop :=
  2 * (H + H') + 4 * (T + T') = D + (dL + dR) + (r + r') ∧
  T ≤ dR ∧ T' ≤ dL ∧ 2 * T ≤ r ∧ 2 * T' ≤ r' ∧ 4 * T ≤ r + r' ∧ 4 * T' ≤ r + r' ∧
  D % 2 = 0 ∧ (H + H') % 2 = 0

private theorem arith_neither {D dL dR H H' T T' j Q : Nat} (o : OriginArith D dL dR 0 0 H H' T T')
    (hj : 2 ≤ j) (hQ : 8 * j ≤ Q + 1) (hm : Q + (H + H') ≤ D) (hL : 2 * j ≤ dL + 2) (hR : 2 * j ≤ dR + 2) :
    19 * j ≤ D + 2 := by
  unfold OriginArith at o
  omega

/-- Only the west neighbour has an outward use. -/
private theorem arith_west {D dL dR r H H' T T' j Q : Nat} (o : OriginArith D dL dR r 0 H H' T T')
    (hQ : 8 * j ≤ Q + 1) (hm : Q + (H + H') ≤ D) (hL : 2 * j ≤ dL + 2) (hr : 4 * j ≤ r) :
    19 * j ≤ D + 2 := by
  unfold OriginArith at o
  omega

/-- Only the east neighbour has an outward use. -/
private theorem arith_east {D dL dR r' H H' T T' j Q : Nat} (o : OriginArith D dL dR 0 r' H H' T T')
    (hQ : 8 * j ≤ Q + 1) (hm : Q + (H + H') ≤ D) (hR : 2 * j ≤ dR + 2) (hr : 4 * j ≤ r') :
    19 * j ≤ D + 2 := by
  unfold OriginArith at o
  omega

private theorem arith_both {D dL dR r r' H H' T T' j s s' : Nat} (o : OriginArith D dL dR r r' H H' T T')
    (hr : 4 * j ≤ r) (hr' : 4 * j ≤ r') (hs : 2 * j ≤ s) (hs' : 2 * j ≤ s')
    (hF : (H + r) + (H' + r') + s + s' ≤ D) : 19 * j ≤ D + 2 := by
  unfold OriginArith at o
  omega

/-! ## Weights over the window -/

/-- Off the return mask the symbol at v is that at u. -/
private theorem symbol_eq (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (x : Cell)
    (hx : ¬ returnMask u v x) : lapIter v Parity.blank x = lapIter u Parity.blank x := by
  rw [field_eq_toggle u v hu hv h]
  exact toggleOn_of_not _ hx

section Window
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
include hu hv huv h

/-- The relations at the origin, and the south weights of its neighbours. -/
private theorem origin_arith :
    OriginArith (v-u) (lapTally u (blockDouble (0,0) .left) (v-u)) (lapTally u (blockDouble (0,0) .right) (v-u))
      (edgeWeight u v ⟨(-1,0),Side.west⟩) (edgeWeight u v ⟨(1,0),Side.east⟩)
      (lapTally u (blockSingle (-1,0) .left) (v-u)) (lapTally u (blockSingle (1,0) .right) (v-u))
      (lapTally u (blockDouble (-1,0) .left) (v-u)) (lapTally u (blockDouble (1,0) .right) (v-u)) ∧
    edgeWeight u v ⟨(-1,0),Side.south⟩ =
      lapTally u (blockSingle (-1,0) .left) (v-u) + edgeWeight u v ⟨(-1,0),Side.west⟩ ∧
    edgeWeight u v ⟨(1,0),Side.south⟩ =
      lapTally u (blockSingle (1,0) .right) (v-u) + edgeWeight u v ⟨(1,0),Side.east⟩ := by
  have hle := Nat.le_of_lt huv
  have cO := origin_double_counts u v hle (symbol_eq u v hu hv h _ fun hx => (mask_ne u v hu hv h 0 hx).1 rfl)
  have cW := west_neighbour_counts u v hle (symbol_eq u v hu hv h _ fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl)
  have cE := east_neighbour_counts u v hle (symbol_eq u v hu hv h _ fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl)
  have tW := blockVisit_tally_split u (v-u) (-1,0) .left
  have tE := blockVisit_tally_split u (v-u) (1,0) .right
  have sW : edgeWeight u v ⟨(-1,0),Side.south⟩ =
      lapTally u (blockSingle (-1,0) .left) (v-u) + edgeWeight u v ⟨(-1,0),Side.west⟩ := by omega
  have sE : edgeWeight u v ⟨(1,0),Side.south⟩ =
      lapTally u (blockSingle (1,0) .right) (v-u) + edgeWeight u v ⟨(1,0),Side.east⟩ := by omega
  have pW := edgeWeight_even u v huv _ (delta_south u v hu hv h (-1))
  have pE := edgeWeight_even u v huv _ (delta_south u v hu hv h 1)
  obtain ⟨⟨a, da⟩, ⟨b, db⟩⟩ := neighbour_outward_four_dvd u v hu hv huv h
  refine ⟨⟨by omega, (west_orientation_bounds u v hle).2.1, (east_orientation_bounds u v hle).2.1,
    west_paired_outward_bound u v hu hv huv h, east_paired_outward_bound u v hu hv huv h,
    PlateauEighteenLap.west_marked_spacing u v hu hv huv h, PlateauEighteenLap.east_marked_spacing u v hu hv huv h,
    by omega, by omega⟩, sW, sE⟩

/-- At an outer end the side of z away from i has weight at most one, and z is odd of distance at least three. -/
private theorem outer_side (i z : Int) (ho : OuterLargeColumn u v i z) :
    (z = i - 1 ∨ z = i + 1) ∧ edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ ≤ 1 ∧ z % 2 = 1 := by
  obtain ⟨hz, -, hw⟩ := outer_large_column_weights u v hu hv huv h i z ho
  have hz' : z = i - 1 ∨ z = i + 1 := hw.imp And.left And.left
  refine ⟨hz', ?_, hz⟩
  rcases link_cases i z hz' with ⟨e, r, -⟩ | ⟨e, r, -⟩ <;> rw [r]
  · show edgeWeight u v ⟨(z,0),Side.west⟩ ≤ 1
    rcases hw with ⟨-, -, g⟩ | ⟨e', -⟩
    · exact g
    · omega
  · show edgeWeight u v ⟨(z,0),Side.east⟩ ≤ 1
    rcases hw with ⟨e', -⟩ | ⟨-, -, g⟩
    · omega
    · exact g

/-- At a near end of distance at least four the side of z away from i has weight at most one. -/
private theorem near_side (i z : Int) (hn : NearLargeColumn u v i z) (hd : i ≤ -4 ∨ 4 ≤ i) :
    (z = i - 1 ∨ z = i + 1) ∧ edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ ≤ 1 := by
  obtain ⟨hl, hside⟩ := hn
  have hi := hl.2.1
  have small := not_large_side_weights u v hu hv huv h
  rcases hside with ⟨h2, rfl, hm⟩ | ⟨h2, rfl, hm⟩
  · refine ⟨Or.inr rfl, ?_⟩
    rcases link_cases i (i+1) (Or.inr rfl) with ⟨e, -⟩ | ⟨-, r, -⟩
    · omega
    · have x := edgeWeight_east_west u v (i+1)
      have g := (small (i+1+1) (by omega) (by omega) fun l => by have := hm _ l (by omega); omega).2
      rw [r]
      show edgeWeight u v ⟨(i+1,0),Side.east⟩ ≤ 1
      omega
  · refine ⟨Or.inl rfl, ?_⟩
    rcases link_cases i (i-1) (Or.inl rfl) with ⟨-, r, -⟩ | ⟨e, -⟩
    · have x := edgeWeight_east_west u v (i-1-1)
      rw [Int.sub_add_cancel] at x
      have g := (small (i-1-1) (by omega) (by omega) fun l => by have := hm _ l (by omega); omega).1
      rw [r]
      show edgeWeight u v ⟨(i-1,0),Side.west⟩ ≤ 1
      omega
    · omega

/-- The cost of a high near end of distance at least four, charged at the origin. -/
private theorem near_cost (j : Nat) (hh : ∀ i : Int, RayEnd u v i → 8*j ≤ edgeWeight u v ⟨(i,0),Side.north⟩ + 1)
    (i z : Int) (hn : NearLargeColumn u v i z) (hd : i ≤ -4 ∨ 4 ≤ i) :
    2*j ≤ lapTally u (blockDouble (0,0) (rayBlock (-i))) (v-u) + 2 := by
  obtain ⟨hz, hb⟩ := near_side u v hu hv huv h i z hn hd
  have c := (large_boundary_cost u v hu hv huv h i z hn.1 hz hb j (hh i ⟨z, Or.inl hn⟩)).1
  have := near_link_charge u v hu hv huv h i z hn hd
  omega

/-- The cost of a high outer end if all large columns are on its ray, charged at the origin. -/
private theorem outer_cost (j : Nat) (hh : ∀ i : Int, RayEnd u v i → 8*j ≤ edgeWeight u v ⟨(i,0),Side.north⟩ + 1)
    (i z : Int) (ho : OuterLargeColumn u v i z) (hone : ∀ k : Int, LargeColumn u v k → rayBlock k = rayBlock i) :
    2*j ≤ lapTally u (blockDouble (0,0) (rayBlock i)) (v-u) + 2 := by
  obtain ⟨hz, hb, -⟩ := outer_side u v hu hv huv h i z ho
  have c := (large_boundary_cost u v hu hv huv h i z ho.1 hz hb j (hh i ⟨z, Or.inr ho⟩)).1
  have := outer_link_charge u v hu hv huv h i z ho hone
  omega

/-- **The two charges.** If (-2, 0) is not large, the double visits in the block `right` number at least 2j - 2, and if (2, 0)
is not large, so do those in the block `left`. If the ray in question has a large column its near end is charged. Otherwise
all large columns are on the other ray and the outer end there is charged. -/
private theorem charges (j : Nat) (hh : ∀ i : Int, RayEnd u v i → 8*j ≤ edgeWeight u v ⟨(i,0),Side.north⟩ + 1) :
    (¬ LargeColumn u v (-2) → 2*j ≤ lapTally u (blockDouble (0,0) .right) (v-u) + 2) ∧
    (¬ LargeColumn u v 2 → 2*j ≤ lapTally u (blockDouble (0,0) .left) (v-u) + 2) := by
  obtain ⟨w, hw⟩ := large_column_exists u v hu hv huv h
  have hw0 := hw.1
  refine ⟨fun hno => ?_, fun hno => ?_⟩
  · by_cases hex : ∃ k : Int, LargeColumn u v k ∧ k < 0
    · obtain ⟨k, hk, hk0⟩ := hex
      obtain ⟨i, z, hn, hi⟩ := (near_end_exists u v huv k hk).1 hk0
      have he := hn.1.2.1
      have h2 : i ≠ -2 := fun e => hno (by rw [← e]; exact hn.1)
      have c := near_cost u v hu hv huv h j hh i z hn (by omega)
      rw [rayBlock_pos (by omega)] at c
      exact c
    · have pos : ∀ k : Int, LargeColumn u v k → 0 < k := fun k hk => by
        have := hk.1
        have : ¬ k < 0 := fun g => hex ⟨k, hk, g⟩
        omega
      obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv w hw).2 (pos w hw)
      have c := outer_cost u v hu hv huv h j hh i z ho fun k hk => by rw [rayBlock_pos (pos k hk), rayBlock_pos hi]
      rw [rayBlock_pos hi] at c
      exact c
  · by_cases hex : ∃ k : Int, LargeColumn u v k ∧ 0 < k
    · obtain ⟨k, hk, hk0⟩ := hex
      obtain ⟨i, z, hn, hi⟩ := (near_end_exists u v huv k hk).2 hk0
      have he := hn.1.2.1
      have h2 : i ≠ 2 := fun e => hno (by rw [← e]; exact hn.1)
      have c := near_cost u v hu hv huv h j hh i z hn (by omega)
      rw [rayBlock_neg (by omega)] at c
      exact c
    · have neg : ∀ k : Int, LargeColumn u v k → k < 0 := fun k hk => by
        have := hk.1
        have : ¬ 0 < k := fun g => hex ⟨k, hk, g⟩
        omega
      obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv w hw).1 (neg w hw)
      have c := outer_cost u v hu hv huv h j hh i z ho fun k hk => by rw [rayBlock_neg (neg k hk), rayBlock_neg hi]
      rw [rayBlock_neg hi] at c
      exact c

/-- A large column at distance two is a near end, and the outward weight of the adjacent neighbour is at least 4j. -/
private theorem outward_cost (j : Nat) (hh : ∀ i : Int, RayEnd u v i → 8*j ≤ edgeWeight u v ⟨(i,0),Side.north⟩ + 1) :
    (LargeColumn u v (-2) → 4*j ≤ edgeWeight u v ⟨(-1,0),Side.west⟩) ∧
    (LargeColumn u v 2 → 4*j ≤ edgeWeight u v ⟨(1,0),Side.east⟩) := by
  obtain ⟨dW, dE⟩ := neighbour_outward_four_dvd u v hu hv huv h
  have eW : edgeWeight u v ⟨(-2,0),Side.east⟩ = edgeWeight u v ⟨(-1,0),Side.west⟩ := edgeWeight_east_west u v (-2)
  have eE : edgeWeight u v ⟨(1,0),Side.east⟩ = edgeWeight u v ⟨(2,0),Side.west⟩ := edgeWeight_east_west u v 1
  refine ⟨fun l => ?_, fun l => ?_⟩
  · have q := hh (-2) ⟨-2+1, Or.inl ⟨l, Or.inl ⟨by decide, rfl, fun k hk hk0 => by have := hk.2.1; omega⟩⟩⟩
    have b := even_side_balance u v huv h (-2) (by decide) (by decide)
    omega
  · have q := hh 2 ⟨2-1, Or.inl ⟨l, Or.inr ⟨by decide, rfl, fun k hk hk0 => by have := hk.2.1; omega⟩⟩⟩
    have b := even_side_balance u v huv h 2 (by decide) (by decide)
    omega

/-- If both (-2, 0) and (2, 0) are large, the south weights of the neighbours of the origin and those of the two outer
boundary columns, at least 2j each, fit in the window. -/
private theorem both_south (j : Nat) (hh : ∀ i : Int, RayEnd u v i → 8*j ≤ edgeWeight u v ⟨(i,0),Side.north⟩ + 1)
    (hW : LargeColumn u v (-2)) (hE : LargeColumn u v 2) : ∃ s s' : Nat, 2*j ≤ s ∧ 2*j ≤ s' ∧
    edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩ + s + s' ≤ v-u := by
  have hle := Nat.le_of_lt huv
  obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv _ hW).1 (by decide)
  obtain ⟨i', z', ho', hi'⟩ := (outer_end_exists u v huv _ hE).2 (by decide)
  obtain ⟨a1, a2, a3⟩ := outer_side u v hu hv huv h i z ho
  obtain ⟨b1, b2, b3⟩ := outer_side u v hu hv huv h i' z' ho'
  have c := (large_boundary_cost u v hu hv huv h i z ho.1 a1 a2 j (hh i ⟨z, Or.inr ho⟩)).2
  have c' := (large_boundary_cost u v hu hv huv h i' z' ho'.1 b1 b2 j (hh i' ⟨z', Or.inr ho'⟩)).2
  have hz : z ≤ -3 := by
    rcases ho.2 with ⟨g, e, -⟩ | ⟨g, -⟩ <;> omega
  have hz' : 3 ≤ z' := by
    rcases ho'.2 with ⟨g, -⟩ | ⟨g, e, -⟩ <;> omega
  have hsum := four_souths u z z' a3 b3 hz hz' (v-u)
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at hsum
  exact ⟨_, _, c, c', hsum⟩

end Window

/-! ## The threshold -/

/-- **The boundary threshold.** Let u < v be odd returns with equal data and j ≥ 2. If every near end and every outer end of
the large columns has north weight at least 8j - 1, then v - u is at least 19j - 2. The hypothesis and
the conclusion are stated as additions. -/
theorem boundary_threshold (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (j : Nat) (hj : 2 ≤ j)
    (hh : ∀ i : Int, RayEnd u v i → 8*j ≤ edgeWeight u v ⟨(i,0),Side.north⟩ + 1) :
    19*j ≤ v-u + 2 := by
  obtain ⟨o, sW, sE⟩ := origin_arith u v hu hv huv h
  obtain ⟨cR, cL⟩ := charges u v hu hv huv h j hh
  obtain ⟨rW, rE⟩ := outward_cost u v hu hv huv h j hh
  obtain ⟨zW, zE⟩ := neighbour_outward_zero u v hu hv huv h
  obtain ⟨e, z, ho⟩ := outer_large_column_exists u v hu hv huv h
  have hQ := hh e ⟨z, Or.inr ho⟩
  have hm := north_plus_singles_le u v hu hv huv h e
  rw [Nat.add_assoc] at hm
  by_cases lW : LargeColumn u v (-2)
  · by_cases lE : LargeColumn u v 2
    · obtain ⟨s, s', hs, hs', hF⟩ := both_south u v hu hv huv h j hh lW lE
      rw [sW, sE] at hF
      exact arith_both o (rW lW) (rE lE) hs hs' hF
    · rw [zE lE] at o
      exact arith_west o hQ hm (cL lE) (rW lW)
  · by_cases lE : LargeColumn u v 2
    · rw [zW lW] at o
      exact arith_east o hQ hm (cR lW) (rE lE)
    · rw [zW lW, zE lE] at o
      exact arith_neither o hj hQ hm (cL lE) (cR lW)

/-- The north weight of a nonzero even column is 0, 1 or 7 modulo eight. -/
theorem north_weight_mod_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    edgeWeight u v ⟨(i,0),Side.north⟩ % 8 = 0 ∨ edgeWeight u v ⟨(i,0),Side.north⟩ % 8 = 1 ∨
      edgeWeight u v ⟨(i,0),Side.north⟩ % 8 = 7 := by
  have hN : edgeWeight u v ⟨(i,0),Side.north⟩ = visitTotal u v (i,0) := by
    unfold edgeWeight visitTotal
    rw [even_column_total_eq_north v i hi hne, even_column_total_eq_north u i hi hne]
  rw [hN]
  by_cases hm : returnMask u v (i,0)
  · by_cases hp : (lapIter u Parity.blank (i,0)).val % 2 = 0
    · exact Or.inr (Or.inl (mask_even_visit_mod_eight u v hu hv huv h i hi hne hm hp))
    · exact Or.inr (Or.inr (mask_odd_visit_mod_eight u v hu hv huv h i hi hne hm (by omega)))
  · exact Or.inl (Nat.mod_eq_zero_of_dvd (off_mask_eight_dvd u v hu hv huv h i hi hne hm))

/-- **A small end below separation 36.** If v - u < 36, at least one near or outer end of the large columns has north weight
7, 8 or 9. The end need not be an outer one, and no statement is made about the other ends. -/
theorem small_end_below_36 (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hd : v-u < 36) :
    ∃ i : Int, RayEnd u v i ∧
      (edgeWeight u v ⟨(i,0),Side.north⟩ = 7 ∨
       edgeWeight u v ⟨(i,0),Side.north⟩ = 8 ∨
       edgeWeight u v ⟨(i,0),Side.north⟩ = 9) := by
  apply Classical.byContradiction
  intro hno
  have t := boundary_threshold u v hu hv huv h 2 (Nat.le_refl 2) fun i he => by
    have hl : LargeColumn u v i := by
      obtain ⟨z, g | g⟩ := he
      · exact g.1
      · exact g.1
    have h7 := hl.2.2
    have h8 := north_weight_mod_eight u v hu hv huv h i hl.2.1 hl.1
    have n : ¬ (edgeWeight u v ⟨(i,0),Side.north⟩ = 7 ∨ edgeWeight u v ⟨(i,0),Side.north⟩ = 8 ∨
      edgeWeight u v ⟨(i,0),Side.north⟩ = 9) := fun g => hno ⟨i, he, g⟩
    omega
  omega

end TurmiteLean.Highways.PlateauBoundary
