import TurmiteLean.Highways.PlateauSixteenLap.CrossingBoundaries

/-!
# Local weight estimates at the odd column beside a large column

**Conventions.** u < v are odd returns of the blank LLRR history with equal return data. Weights and tallies cover the laps t
of the half-open interval [u, v). The large column is i and z = i - 1 or z = i + 1 is an adjacent odd column. The *link* is
the common edge of (z, 0) and (i, 0); `linkSide i z` is its side at z, which points back to i. For the bounds write

* A for the weight of the link, B for the weight of the other horizontal side of (z, 0), S for its south weight,
* Q for the north weight of (i, 0),
* L = `linkCount u v i z` for the number of laps that use the link and not the south side of (z, 0).

**Results.**
* `cell_block_counts`: the visit units of the two rotor blocks at any cell in terms of its side weights, for all u ≤ v.
* `even_side_balance`: at a nonzero even column Q is the sum of the horizontal weights, which differ by at most one.
* `link_upper_bounds`: A ≤ 2L + 3B + 1 and A ≤ 2S + B + 1, with no hypothesis on B.
* `local_boundary_bounds`, `large_boundary_cost`: the estimates under B ≤ 1.

**Scope.** The separation v - u is arbitrary and z may lie on either side of i. The hypothesis B ≤ 1 is an assumption here. It
is not shown that the pair u, v exists. No order in time of the laps is used and no stage is evaluated.

**Route.** Let K be the rotor block of (z, 0) pairing south with the link and G the other block. If C is the number of laps in
G that use south, then the units satisfy G + K = A + B, K + 2C = S + B and L ≤ G ≤ L + 2B. The two totals differ by at most
one. Since S is even, and an even horizontal weight is a multiple of four, also 2L ≤ A + 1.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The side of (z, 0) towards the column i, for z = i - 1 or z = i + 1. -/
def linkSide (i z : Int) : Side := if i < z then .west else .east

/-- The lap at t uses the side of (z, 0) towards i and does not use the south side of (z, 0). -/
def linkAlone (i z : Int) (t : Nat) : Prop :=
  OnGamma (lapIter t Parity.blank) ⟨(z,0),linkSide i z⟩ ∧
  ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩

/-- The number of laps of [u, v) with `linkAlone i z`. -/
noncomputable def linkCount (u v : Nat) (i z : Int) : Nat :=
  lapTally u (linkAlone i z) (v-u)

/-! ## Tallies -/

open Classical in
/-- The contribution of the lap at t to a tally. -/
private noncomputable def bit (P : Nat → Prop) (t : Nat) : Nat := if P t then 1 else 0

private theorem lapTally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + bit P (u+n) := rfl

private theorem bit_one {P : Nat → Prop} {t : Nat} (h : P t) : bit P t = 1 := by
  unfold bit; exact ite_eq_left h

private theorem bit_zero {P : Nat → Prop} {t : Nat} (h : ¬ P t) : bit P t = 0 := by
  unfold bit; exact ite_eq_right h

private theorem lapTally_mono (u : Nat) (P Q : Nat → Prop) : ∀ n, (∀ k, k < n → P (u+k) → Q (u+k)) →
    lapTally u P n ≤ lapTally u Q n := by
  intro n
  induction n with
  | zero => intro _; exact Nat.le_refl 0
  | succ n ih =>
    intro h
    have h1 := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have h2 := h n (Nat.lt_succ_self n)
    rw [lapTally_step, lapTally_step]
    by_cases hP : P (u+n)
    · rw [bit_one hP, bit_one (h2 hP)]; omega
    · rw [bit_zero hP]; omega

/-- Inclusion of two predicates on [u, v) bounds the tallies. -/
theorem window_tally_mono (u v : Nat) (P Q : Nat → Prop) (h : ∀ t, u ≤ t → t < v → P t → Q t) :
    lapTally u P (v-u) ≤ lapTally u Q (v-u) :=
  lapTally_mono u P Q (v-u) fun k hk => h (u+k) (by omega) (by omega)

/-! ## The units of the two blocks -/

private theorem side_table : ∀ (col : Bool) (r : Rotor) (m : Side), (m = Side.east ∨ m = Side.west) →
    (r = rS col m ∧ r ≠ rS col m.opposite ∧ (Tile.ofRotor col r).mate Side.south = m ∧
      (Tile.ofRotor col r).mate Side.north = m.opposite) ∨
    (r = rS col m.opposite ∧ r ≠ rS col m ∧ (Tile.ofRotor col r).mate Side.south = m.opposite ∧
      (Tile.ofRotor col r).mate Side.north = m) := by
  intro col r m hm
  rcases hm with rfl | rfl <;> cases col <;> cases r <;> decide

/-- The units of one lap in the block of its rotor are the visits, and there are none in the other block. -/
private theorem lap_units (u k : Nat) (x : Cell) (b : Rotor) :
    (rotorOf (lapIter (u+k) Parity.blank x) = b →
      bit (blockVisit x b) (u+k) + bit (blockDouble x b) (u+k) = vis u k x) ∧
    (rotorOf (lapIter (u+k) Parity.blank x) ≠ b →
      bit (blockVisit x b) (u+k) + bit (blockDouble x b) (u+k) = 0) := by
  refine ⟨fun h => ?_, fun h => by rw [bit_zero fun g => h g.1, bit_zero fun g => h g.1]⟩
  have hle : vis u k x ≤ 2 := visitCount_le_two _ x
  rcases (show vis u k x = 0 ∨ vis u k x = 1 ∨ vis u k x = 2 by omega) with e | e | e
  · rw [e, bit_zero fun g => Nat.ne_of_gt g.2 e, bit_zero fun g => by have := e.symm.trans g.2; omega]
  · rw [e, bit_one ⟨h, Nat.lt_of_lt_of_eq Nat.zero_lt_one e.symm⟩,
      bit_zero fun g => by have := e.symm.trans g.2; omega]
  · rw [e, bit_one ⟨h, Nat.lt_of_lt_of_eq Nat.zero_lt_two e.symm⟩, bit_one ⟨h, e⟩]

/-- The laps that use the side m and not the south side of x. -/
private def aloneAt (x : Cell) (m : Side) (t : Nat) : Prop :=
  OnGamma (lapIter t Parity.blank) ⟨x,m⟩ ∧ ¬ OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩

private theorem alone_bit (u k : Nat) (x : Cell) (m : Side) :
    (ind u k ⟨x,m⟩ = 1 → ind u k ⟨x,Side.south⟩ = 0 → bit (aloneAt x m) (u+k) = 1) ∧
    (ind u k ⟨x,m⟩ = 0 ∨ ind u k ⟨x,Side.south⟩ = 1 → bit (aloneAt x m) (u+k) = 0) := by
  refine ⟨fun a b => bit_one ⟨(ind_one_iff u k _).mp a, (ind_zero_iff u k _).mp b⟩, fun a => bit_zero fun g => ?_⟩
  rcases a with a | a
  · exact (ind_zero_iff u k _).mp a g.1
  · exact g.2 ((ind_one_iff u k _).mp a)

private theorem counts_sum (u : Nat) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west) : ∀ n, ∃ C,
    (lapTally u (blockVisit x (rS (oddColour x) m.opposite)) n + lapTally u (blockDouble x (rS (oddColour x) m.opposite)) n) +
      (lapTally u (blockVisit x (rS (oddColour x) m)) n + lapTally u (blockDouble x (rS (oddColour x) m)) n) =
        indSum u ⟨x,m⟩ n + indSum u ⟨x,m.opposite⟩ n ∧
    (lapTally u (blockVisit x (rS (oddColour x) m)) n + lapTally u (blockDouble x (rS (oddColour x) m)) n) + 2 * C =
      indSum u ⟨x,Side.south⟩ n + indSum u ⟨x,m.opposite⟩ n ∧
    C ≤ indSum u ⟨x,m.opposite⟩ n ∧ C ≤ indSum u ⟨x,Side.south⟩ n ∧
    lapTally u (aloneAt x m) n ≤
      lapTally u (blockVisit x (rS (oddColour x) m.opposite)) n + lapTally u (blockDouble x (rS (oddColour x) m.opposite)) n ∧
    lapTally u (blockVisit x (rS (oddColour x) m.opposite)) n + lapTally u (blockDouble x (rS (oddColour x) m.opposite)) n ≤
      lapTally u (aloneAt x m) n + 2 * indSum u ⟨x,m.opposite⟩ n
  | 0 => ⟨0, by simp [lapTally, indSum]⟩
  | n + 1 => by
    obtain ⟨C, ih⟩ := counts_sum u x m hm n
    have hv := ind_opp u n x m
    have l1 := ind_le_one u n ⟨x,m⟩
    have l2 := ind_le_one u n ⟨x,m.opposite⟩
    have uK := lap_units u n x (rS (oddColour x) m)
    have uG := lap_units u n x (rS (oddColour x) m.opposite)
    have ha := alone_bit u n x m
    have hS : ind u n ⟨x,(tiling (lapIter (u+n) Parity.blank) x).mate Side.south⟩ = ind u n ⟨x,Side.south⟩ :=
      gammaIndicator_mate _ x Side.south
    simp only [lapTally_step, show ∀ p, indSum u p (n+1) = indSum u p n + ind u n p from fun _ => rfl]
    rcases side_table (oddColour x) (rotorOf (lapIter (u+n) Parity.blank x)) m hm with ⟨r1, r2, s1, -⟩ | ⟨r1, r2, s1, -⟩
    · have s2 : (tiling (lapIter (u+n) Parity.blank) x).mate Side.south = m := s1
      rw [s2] at hS
      have k1 := uK.1 r1
      have k2 := uG.2 r2
      have k3 : bit (aloneAt x m) (u+n) = 0 := ha.2 (by omega)
      refine ⟨C, ?_⟩
      clear uK uG ha
      omega
    · have s2 : (tiling (lapIter (u+n) Parity.blank) x).mate Side.south = m.opposite := s1
      rw [s2] at hS
      have k1 := uK.2 r2
      have k2 := uG.1 r1
      refine ⟨C + ind u n ⟨x,m.opposite⟩, ?_⟩
      clear uK uG
      by_cases e : ind u n ⟨x,m.opposite⟩ = 1
      · have k3 := ha.2 (Or.inr (by omega))
        clear ha
        omega
      · by_cases e' : ind u n ⟨x,m⟩ = 1
        · have k3 := ha.1 e' (by omega)
          clear ha
          omega
        · have k3 := ha.2 (Or.inl (by omega))
          clear ha
          omega

/-- **Units and side weights.** Let m be a horizontal side of the cell x. The block `rS (oddColour x) m` pairs south with m and
the block `rS (oddColour x) m.opposite` pairs south with the other horizontal side. C counts the laps of the second block
that use south. The last two bounds count the laps using m without south. No return data are assumed. -/
theorem cell_block_counts (u v : Nat) (huv : u ≤ v) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west) : ∃ C,
    blockUnits u v x (rS (oddColour x) m.opposite) + blockUnits u v x (rS (oddColour x) m) =
      edgeWeight u v ⟨x,m⟩ + edgeWeight u v ⟨x,m.opposite⟩ ∧
    blockUnits u v x (rS (oddColour x) m) + 2 * C = edgeWeight u v ⟨x,Side.south⟩ + edgeWeight u v ⟨x,m.opposite⟩ ∧
    C ≤ edgeWeight u v ⟨x,m.opposite⟩ ∧ C ≤ edgeWeight u v ⟨x,Side.south⟩ ∧
    lapTally u (fun t => OnGamma (lapIter t Parity.blank) ⟨x,m⟩ ∧
        ¬ OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩) (v-u) ≤ blockUnits u v x (rS (oddColour x) m.opposite) ∧
    blockUnits u v x (rS (oddColour x) m.opposite) ≤
      lapTally u (fun t => OnGamma (lapIter t Parity.blank) ⟨x,m⟩ ∧
        ¬ OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩) (v-u) + 2 * edgeWeight u v ⟨x,m.opposite⟩ := by
  simp only [edgeWeight_eq u v huv]
  exact counts_sum u x m hm (v-u)

/-- The units of the two blocks at m differ by at most one if the rotors at the two ends agree. -/
private theorem side_balance (u v : Nat) (huv : u ≤ v) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hr : rotorOf (lapIter v Parity.blank x) = rotorOf (lapIter u Parity.blank x)) :
    blockUnits u v x (rS (oddColour x) m) ≤ blockUnits u v x (rS (oddColour x) m.opposite) + 1 ∧
    blockUnits u v x (rS (oddColour x) m.opposite) ≤ blockUnits u v x (rS (oddColour x) m) + 1 := by
  have b := block_balance u v huv x hr
  have t : ∀ (col : Bool) (m : Side), (m = Side.east ∨ m = Side.west) →
      (rS col m = .left ∧ rS col m.opposite = .right) ∨ (rS col m = .right ∧ rS col m.opposite = .left) := by
    intro col m hm
    rcases hm with rfl | rfl <;> cases col <;> decide
  rcases t (oddColour x) m hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; exact b
  · rw [e1, e2]; exact b.symm

/-! ## Estimates over the window -/

/-- **The sides of an even column.** At a nonzero even column of row zero the north weight is the sum of the horizontal
weights, and these differ by at most one. -/
theorem even_side_balance (u v : Nat) (huv : u < v) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    edgeWeight u v ⟨(i,0),Side.east⟩ + edgeWeight u v ⟨(i,0),Side.west⟩ = edgeWeight u v ⟨(i,0),Side.north⟩ ∧
    edgeWeight u v ⟨(i,0),Side.east⟩ ≤ edgeWeight u v ⟨(i,0),Side.west⟩ + 1 ∧
    edgeWeight u v ⟨(i,0),Side.west⟩ ≤ edgeWeight u v ⟨(i,0),Side.east⟩ + 1 := by
  have hle := Nat.le_of_lt huv
  have hS : edgeWeight u v ⟨(i,0),Side.south⟩ = 0 := by
    rw [edgeWeight_eq u v hle]
    exact indSum_zero u _ (v-u) fun k _ => even_south_zero u k i hi hne
  have hns := indSum_ns_ew u (i,0) (v-u)
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at hns
  obtain ⟨C, c1, c2, -, c3, -⟩ := cell_block_counts u v hle (i,0) Side.east (Or.inl rfl)
  have b := side_balance u v hle (i,0) Side.east (Or.inl rfl) (h.2.1 (i,0))
  have eo : Side.east.opposite = Side.west := rfl
  rw [eo] at c1 c2 b
  omega

theorem linkSide_horizontal (i z : Int) : linkSide i z = Side.east ∨ linkSide i z = Side.west := by
  unfold linkSide
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The two cases of the link: at z = i - 1 it is the west side of (i, 0), at z = i + 1 the east side. -/
theorem link_cases (i z : Int) (hz : z = i - 1 ∨ z = i + 1) :
    (z = i - 1 ∧ linkSide i z = Side.east ∧ cross ⟨(z,0),linkSide i z⟩ = ⟨(i,0),Side.west⟩) ∨
    (z = i + 1 ∧ linkSide i z = Side.west ∧ cross ⟨(z,0),linkSide i z⟩ = ⟨(i,0),Side.east⟩) := by
  rcases hz with rfl | rfl
  · have e : linkSide i (i-1) = Side.east := by unfold linkSide; exact ite_eq_right (by omega)
    refine Or.inl ⟨rfl, e, ?_⟩
    rw [e]
    show (⟨(i-1+1,0),Side.west⟩ : LatticeHalfEdge) = _
    rw [Int.sub_add_cancel]
  · have e : linkSide i (i+1) = Side.west := by unfold linkSide; exact ite_eq_left (by omega)
    refine Or.inr ⟨rfl, e, ?_⟩
    rw [e]
    show (⟨(i+1-1,0),Side.east⟩ : LatticeHalfEdge) = _
    rw [Int.add_sub_cancel]

/-- The unit relations at z, with the south weight even: g and k are the units of the blocks G and K. -/
private theorem link_units (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) : ∃ g k C,
    g + k = edgeWeight u v ⟨(z,0),linkSide i z⟩ + edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ ∧
    k + 2 * C = edgeWeight u v ⟨(z,0),Side.south⟩ + edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ ∧
    C ≤ edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ ∧
    linkCount u v i z ≤ g ∧ g ≤ linkCount u v i z + 2 * edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ ∧
    k ≤ g + 1 ∧ g ≤ k + 1 ∧ edgeWeight u v ⟨(z,0),Side.south⟩ % 2 = 0 := by
  have hle := Nat.le_of_lt huv
  have hm := linkSide_horizontal i z
  obtain ⟨C, c1, c2, c3, -, c4, c5⟩ := cell_block_counts u v hle (z,0) (linkSide i z) hm
  have b := side_balance u v hle (z,0) (linkSide i z) hm (h.2.1 (z,0))
  exact ⟨_, _, C, c1, c2, c3, c4, c5, b.1, b.2, edgeWeight_even u v huv _ (delta_south u v hu hv h z)⟩

/-- **The two upper bounds for the link.** At any cell (z, 0), with no hypothesis on the weight B of the other horizontal
side, A ≤ 2L + 3B + 1 and A ≤ 2S + B + 1. -/
theorem link_upper_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i z : Int) :
    edgeWeight u v ⟨(z,0),linkSide i z⟩ ≤
      2 * linkCount u v i z + 3 * edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ + 1 ∧
    edgeWeight u v ⟨(z,0),linkSide i z⟩ ≤
      2 * edgeWeight u v ⟨(z,0),Side.south⟩ + edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ + 1 := by
  obtain ⟨g, k, C, c⟩ := link_units u v hu hv huv h i z
  omega

/-- An even horizontal weight in row zero is a multiple of four. -/
theorem horizontal_even_four_dvd (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (s : Side) (hs : s = Side.east ∨ s = Side.west)
    (he : edgeWeight u v ⟨(i,0),s⟩ % 2 = 0) : 4 ∣ edgeWeight u v ⟨(i,0),s⟩ := by
  refine nonsupport_four_dvd u v hu hv huv h i s hs ?_
  have t : ∀ p : Parity, p = 0 ∨ p = 1 := by decide
  rcases t (labelDifference u v ⟨(i,0),s⟩) with e | e
  · exact e
  · have := edgeWeight_odd u v huv _ e
    omega

/-- **The local estimates.** Let i be large, z an adjacent odd column and let the side of (z, 0) away from i have weight at
most one. The bounds relate L, A, B, S and Q in the notation of the file header. -/
theorem local_boundary_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hi : LargeColumn u v i)
    (hz : z = i - 1 ∨ z = i + 1)
    (hb : edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ ≤ 1) :
    let L := linkCount u v i z
    let A := edgeWeight u v ⟨(z,0),linkSide i z⟩
    let B := edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩
    let S := edgeWeight u v ⟨(z,0),Side.south⟩
    let Q := edgeWeight u v ⟨(i,0),Side.north⟩
    S ≤ L + 4 ∧ A ≤ 2*L + 3*B + 1 ∧ A ≤ 2*S + B + 1 ∧ Q ≤ 2*A + 1 ∧
    4*L ≤ Q + 3 ∧ Q ≤ 4*L + 9 := by
  intro L A B S Q
  obtain ⟨g, k, C, c1, c2, c3, c4, c5, c6, c7, c8⟩ := link_units u v hu hv huv h i z
  have e := even_side_balance u v huv h i hi.2.1 hi.1
  have d := horizontal_even_four_dvd u v hu hv huv h z (linkSide i z) (linkSide_horizontal i z)
  have q : Q ≤ 2*A + 1 ∧ 2*A ≤ Q + 1 := by
    show edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 2 * edgeWeight u v ⟨(z,0),linkSide i z⟩ + 1 ∧
      2 * edgeWeight u v ⟨(z,0),linkSide i z⟩ ≤ edgeWeight u v ⟨(i,0),Side.north⟩ + 1
    rcases link_cases i z hz with ⟨rfl, r, -⟩ | ⟨rfl, r, -⟩
    · have x := edgeWeight_east_west u v (i-1)
      rw [Int.sub_add_cancel] at x
      rw [r]
      omega
    · have x := edgeWeight_east_west u v i
      rw [r]
      omega
  have a : 2*L ≤ A + 1 := by
    show 2 * linkCount u v i z ≤ edgeWeight u v ⟨(z,0),linkSide i z⟩ + 1
    clear q e
    omega
  clear d e
  omega

/-- **The cost of a high north weight.** If Q is at least 8j - 1, then L is at least 2j - 2 and the south weight of (z, 0) is
at least 2j. The statement avoids subtraction. -/
theorem large_boundary_cost (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hi : LargeColumn u v i)
    (hz : z = i - 1 ∨ z = i + 1)
    (hb : edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ ≤ 1)
    (j : Nat) (hq : 8*j ≤ edgeWeight u v ⟨(i,0),Side.north⟩ + 1) :
    2*j ≤ linkCount u v i z + 2 ∧ 2*j ≤ edgeWeight u v ⟨(z,0),Side.south⟩ := by
  have b := local_boundary_bounds u v hu hv huv h i z hi hz hb
  have s := edgeWeight_even u v huv _ (delta_south u v hu hv h z)
  simp only at b
  omega

end TurmiteLean.Highways.PlateauBoundary
