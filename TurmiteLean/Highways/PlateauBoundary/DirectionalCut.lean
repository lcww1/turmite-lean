import TurmiteLean.Highways.PlateauBoundary.LevelCrossings

/-!
# The directional cut at every nonzero even column

**Conventions.** Columns are signed physical `Int` coordinates on row zero, and i is a nonzero even column on either ray. Put
b = `rayBlock i`. The *neighbour* is `pairCell b`, the cell next to the origin on the ray of i. The *inward* side of (i, 0)
is `(pairSide b).opposite`, and the *outward* side of the neighbour is `pairSide b`. For i < 0 the neighbour is (-1, 0),
inward is east, outward is west and `otherBlock b` is `right`. For i > 0 all of these are reversed.

**Results.**
* `directional_cut_lap`: on one blank lap, the inward use at i plus the double visit to the neighbour in the block b is at
  most the inner crossing plus the outward use of the neighbour plus the double visit to the origin in the block
  `otherBlock b`.
* `directional_cut_weight`: the same inequality summed over any window [u, v).
* `directional_outward_weight`: between odd returns with equal data the outward weight of the neighbour is exactly four times
  the level of the column at distance two.
* `directional_cut`: the cut (7) in additive form. Only active crossings on the ray of i are counted.

**Scope.** The separation v - u is arbitrary, and i need not be large, an end or visited. The first two results use neither
the parity of the window nor return data. It is not shown that a pair of returns with equal data exists, and no stage is
evaluated.

**Route.** A double visit to the neighbour in the block b implies both the outward use and the double visit to the origin on
the same lap, so it pays for both terms on the left. Otherwise suppose the inward side at i is used. The signed corner test
puts the mirror crossing strictly between the origin and i. If it is not active, it is at the neighbour. If the outward side
is not used either, the south side of the neighbour is joined to its inward side. The lap uses north at i, so it is not a
reflected loop, and the origin is visited twice in the other block.

For the last result, the inward weight at i is at least 4J(i) - 1, and the crossings beyond i number at least 2J(i).
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-! ## Tallies -/

/-- One more lap adds its own one-lap tally. -/
private theorem lapTally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + lapTally (u+n) P 1 :=
  congrArg (lapTally u P n + ·) (Nat.zero_add _).symm

private theorem lapTally_one {P : Nat → Prop} {t : Nat} (h : P t) : lapTally t P 1 = 1 :=
  (Nat.zero_add _).trans (ite_eq_left h)

/-! ## One lap -/

/-- A used horizontal side of a nonzero even column gives the mirror crossing of the lap, the signed corner test at that
crossing and a north use of the column. -/
private theorem inward_use (t : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    ∃ a : Int, a % 2 = 1 ∧ OnGamma (lapIter t Parity.blank) (axisHalfEdge a) ∧
      (OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩ →
        WestOK a i ∧ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) ∧
      (OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩ →
        EastOK a i ∧ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) := by
  obtain ⟨a, ha, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have c := signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hiff i hi hne
  have s := even_south_zero t 0 i hi hne
  have ns := ind_ns t 0 (i,0)
  have ew := ind_ew t 0 (i,0)
  have n1 := ind_le_one t 0 ⟨(i,0),Side.north⟩
  refine ⟨a, ha, (hiff a).mpr (Or.inr rfl), fun g => ⟨c.1 g, ?_⟩, fun g => ⟨c.2 g, ?_⟩⟩
  · have k := (ind_one_iff t 0 ⟨(i,0),Side.west⟩).mpr g
    exact (ind_one_iff t 0 ⟨(i,0),Side.north⟩).mp (by omega)
  · have k := (ind_one_iff t 0 ⟨(i,0),Side.east⟩).mpr g
    exact (ind_one_iff t 0 ⟨(i,0),Side.north⟩).mp (by omega)

private theorem origin_table : ∀ r : Rotor,
    (r = .left ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.west) ∨
    (r = .right ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.east) := by
  intro r
  cases r <;> decide

private theorem horizontal_table : ∀ T : Tile,
    (T.mate Side.east = Side.south ∧ T.mate Side.south = Side.east) ∨
    (T.mate Side.west = Side.south ∧ T.mate Side.south = Side.west) := by
  intro T
  cases T <;> decide

/-- Two horizontal uses of the origin make a double visit. -/
private theorem origin_double (t : Nat) (b : Rotor) (r : rotorOf (lapIter t Parity.blank (0,0)) = b)
    (hE : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.east⟩)
    (hW : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.west⟩) : blockDouble (0,0) b t := by
  refine ⟨r, ?_⟩
  have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
  rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]

/-- A lap that crosses at -1 and uses a north side in row zero uses the west side of (-1, 0) or visits the origin twice in
the block `right`. -/
private theorem west_alternative (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (i : Int) (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) :
    OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩ ∨ blockDouble (0,0) .right t := by
  have m := onGamma_mate (lapIter t Parity.blank) (-1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.west⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
    (onGamma_cross (lapIter t Parity.blank) ⟨(0,0),Side.west⟩).symm
  rcases horizontal_table (tiling (lapIter t Parity.blank) (-1,0)) with ⟨e1, e2⟩ | ⟨-, e2⟩
  · rw [e2] at m
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨-, r⟩ | ⟨r, r'⟩
    · exact absurd hN (reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inl ⟨r, e1⟩) i)
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.east := r'
      rw [r2] at o
      exact Or.inr (origin_double t _ r (o.mpr (onGamma_axis _)) (x.mpr (m.mpr hs)))
  · rw [e2] at m
    exact Or.inl (m.mpr hs)

/-- A lap that crosses at 1 and uses a north side in row zero uses the east side of (1, 0) or visits the origin twice in the
block `left`. -/
private theorem east_alternative (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩)
    (i : Int) (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) :
    OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩ ∨ blockDouble (0,0) .left t := by
  have m := onGamma_mate (lapIter t Parity.blank) (1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.east⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
    onGamma_cross (lapIter t Parity.blank) ⟨(1,0),Side.west⟩
  rcases horizontal_table (tiling (lapIter t Parity.blank) (1,0)) with ⟨-, e2⟩ | ⟨e1, e2⟩
  · rw [e2] at m
    exact Or.inl (m.mpr hs)
  · rw [e2] at m
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨r, r'⟩ | ⟨-, r⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.west := r'
      rw [r2] at o
      exact Or.inr (origin_double t _ r (x.mpr (m.mpr hs)) (o.mpr (onGamma_axis _)))
    · exact absurd hN (reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inr ⟨r, e1⟩) i)

/-- The cut on one lap for a column on the negative ray. -/
private theorem west_cut_lap (t : Nat) (i : Int) (hi : i % 2 = 0) (hneg : i < 0) :
    ind t 0 ⟨(i,0),Side.east⟩ + lapTally t (blockDouble (-1,0) .left) 1 ≤
      lapTally t (InnerCrossing i) 1 + ind t 0 ⟨(-1,0),Side.west⟩ + lapTally t (blockDouble (0,0) .right) 1 := by
  have w := west_orientation_bounds t (t+1) (Nat.le_succ t)
  rw [edgeWeight_eq t (t+1) (Nat.le_succ t), Nat.add_sub_cancel_left] at w
  have e : indSum t ⟨(-1,0),Side.west⟩ 1 = ind t 0 ⟨(-1,0),Side.west⟩ := Nat.zero_add _
  rw [e] at w
  have l1 := ind_le_one t 0 ⟨(i,0),Side.east⟩
  have l2 := ind_le_one t 0 ⟨(-1,0),Side.west⟩
  by_cases hI : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩
  · obtain ⟨a, ha, hc, -, hE⟩ := inward_use t i hi (by omega)
    obtain ⟨hok, hN⟩ := hE hI
    unfold EastOK at hok
    by_cases h3 : a ≤ -3
    · have p : lapTally t (InnerCrossing i) 1 = 1 := lapTally_one ⟨a, ⟨Or.inl h3, hc⟩, by omega⟩
      omega
    · have ea : a = -1 := by omega
      subst ea
      rcases west_alternative t hc i hN with g | g
      · have k := (ind_one_iff t 0 ⟨(-1,0),Side.west⟩).mpr g
        omega
      · have k := lapTally_one g
        omega
  · have k := (ind_zero_iff t 0 ⟨(i,0),Side.east⟩).mpr hI
    omega

/-- The cut on one lap for a column on the positive ray. -/
private theorem east_cut_lap (t : Nat) (i : Int) (hi : i % 2 = 0) (hpos : 0 < i) :
    ind t 0 ⟨(i,0),Side.west⟩ + lapTally t (blockDouble (1,0) .right) 1 ≤
      lapTally t (InnerCrossing i) 1 + ind t 0 ⟨(1,0),Side.east⟩ + lapTally t (blockDouble (0,0) .left) 1 := by
  have w := east_orientation_bounds t (t+1) (Nat.le_succ t)
  rw [edgeWeight_eq t (t+1) (Nat.le_succ t), Nat.add_sub_cancel_left] at w
  have e : indSum t ⟨(1,0),Side.east⟩ 1 = ind t 0 ⟨(1,0),Side.east⟩ := Nat.zero_add _
  rw [e] at w
  have l1 := ind_le_one t 0 ⟨(i,0),Side.west⟩
  have l2 := ind_le_one t 0 ⟨(1,0),Side.east⟩
  by_cases hI : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩
  · obtain ⟨a, ha, hc, hW, -⟩ := inward_use t i hi (by omega)
    obtain ⟨hok, hN⟩ := hW hI
    unfold WestOK at hok
    by_cases h3 : 3 ≤ a
    · have p : lapTally t (InnerCrossing i) 1 = 1 := lapTally_one ⟨a, ⟨Or.inr h3, hc⟩, by omega⟩
      omega
    · have ea : a = 1 := by omega
      subst ea
      rcases east_alternative t hc i hN with g | g
      · have k := (ind_one_iff t 0 ⟨(1,0),Side.east⟩).mpr g
        omega
      · have k := lapTally_one g
        omega
  · have k := (ind_zero_iff t 0 ⟨(i,0),Side.west⟩).mpr hI
    omega

/-- **The directional cut on one lap.** With b = `rayBlock i`, the inward use at i and the double visit to the neighbour in
the block b are together at most the inner crossing, the outward use of the neighbour and the double visit to the origin in
the other block. -/
theorem directional_cut_lap (t : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    let b := rayBlock i
    ind t 0 ⟨(i,0),(pairSide b).opposite⟩ + lapTally t (blockDouble (pairCell b) b) 1 ≤
      lapTally t (InnerCrossing i) 1 + ind t 0 ⟨pairCell b,pairSide b⟩ +
        lapTally t (blockDouble (0,0) (otherBlock b)) 1 := by
  intro b
  by_cases hneg : i < 0
  · have hb : b = .left := rayBlock_neg hneg
    rw [hb]
    exact west_cut_lap t i hi hneg
  · have hb : b = .right := rayBlock_pos (by omega)
    rw [hb]
    exact east_cut_lap t i hi (by omega)

/-! ## Windows -/

/-- **The directional cut over a window.** The sum of `directional_cut_lap` over [u, v). -/
theorem directional_cut_weight (u v : Nat) (huv : u ≤ v) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    let b := rayBlock i
    edgeWeight u v ⟨(i,0),(pairSide b).opposite⟩ + lapTally u (blockDouble (pairCell b) b) (v-u) ≤
      lapTally u (InnerCrossing i) (v-u) + edgeWeight u v ⟨pairCell b,pairSide b⟩ +
        lapTally u (blockDouble (0,0) (otherBlock b)) (v-u) := by
  intro b
  rw [edgeWeight_eq u v huv, edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have s : ∀ p, indSum u p (n+1) = indSum u p n + ind (u+n) 0 p := fun _ => rfl
    have k : ind (u+n) 0 ⟨(i,0),(pairSide b).opposite⟩ + lapTally (u+n) (blockDouble (pairCell b) b) 1 ≤
        lapTally (u+n) (InnerCrossing i) 1 + ind (u+n) 0 ⟨pairCell b,pairSide b⟩ +
          lapTally (u+n) (blockDouble (0,0) (otherBlock b)) 1 := directional_cut_lap (u+n) i hi hne
    rw [s, s, lapTally_succ, lapTally_succ u (InnerCrossing i), lapTally_succ u (blockDouble (0,0) (otherBlock b))]
    omega

/-- Each horizontal weight of a nonzero even column differs from four times its level by at most one. -/
private theorem side_level (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 4 * columnLevel u v i + 1 ∧
      4 * columnLevel u v i ≤ edgeWeight u v ⟨(i,0),Side.east⟩ + 1) ∧
    (edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 4 * columnLevel u v i + 1 ∧
      4 * columnLevel u v i ≤ edgeWeight u v ⟨(i,0),Side.west⟩ + 1) := by
  have m := north_weight_mod_eight u v hu hv huv h i hi hne
  have b := even_side_balance u v huv h i hi hne
  unfold columnLevel
  omega

/-- **The outward weight of the neighbour.** It is four times the level of the column at distance two on the ray of i. Only
the sign of i matters. -/
theorem directional_outward_weight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    let b := rayBlock i
    edgeWeight u v ⟨pairCell b,pairSide b⟩ =
      4 * columnLevel u v (if i < 0 then -2 else 2) := by
  have _ := hi
  intro b
  have d := neighbour_outward_four_dvd u v hu hv huv h
  by_cases hneg : i < 0
  · have hb : b = .left := rayBlock_neg hneg
    rw [hb, ite_eq_left hneg]
    show edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 * columnLevel u v (-2)
    have s := (side_level u v hu hv huv h (-2) (by decide) (by decide)).1
    have e : edgeWeight u v ⟨(-2,0),Side.east⟩ = edgeWeight u v ⟨(-1,0),Side.west⟩ := edgeWeight_east_west u v (-2)
    omega
  · have hb : b = .right := rayBlock_pos (by omega)
    rw [hb, ite_eq_right hneg]
    show edgeWeight u v ⟨(1,0),Side.east⟩ = 4 * columnLevel u v 2
    have s := (side_level u v hu hv huv h 2 (by decide) (by decide)).2
    have e : edgeWeight u v ⟨(1,0),Side.east⟩ = edgeWeight u v ⟨(2,0),Side.west⟩ := edgeWeight_east_west u v 1
    omega

/-- **The directional cut (7).** Let a be the level of the column at distance two on the ray of i. Six times the level of i
plus the double visits to the neighbour in the block b is at most the number of active crossings on the ray of i, plus one,
plus 4a, plus the double visits to the origin in the other block. -/
theorem directional_cut (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    let b := rayBlock i
    let a := columnLevel u v (if i < 0 then -2 else 2)
    6 * columnLevel u v i + lapTally u (blockDouble (pairCell b) b) (v-u) ≤
      lapTally u (CrossesRay i) (v-u) + 1 + 4 * a +
        lapTally u (blockDouble (0,0) (otherBlock b)) (v-u) := by
  intro b a
  have cut : edgeWeight u v ⟨(i,0),(pairSide b).opposite⟩ + lapTally u (blockDouble (pairCell b) b) (v-u) ≤
      lapTally u (InnerCrossing i) (v-u) + edgeWeight u v ⟨pairCell b,pairSide b⟩ +
        lapTally u (blockDouble (0,0) (otherBlock b)) (v-u) :=
    directional_cut_weight u v (Nat.le_of_lt huv) i hi hne
  have out : edgeWeight u v ⟨pairCell b,pairSide b⟩ = 4 * a := directional_outward_weight u v hu hv huv h i hi hne
  have tail := (ray_crossings_levels u v hu hv huv h i hi hne).2
  have split := ray_crossings_split u v i hi hne
  have s := side_level u v hu hv huv h i hi hne
  have inward : 4 * columnLevel u v i ≤ edgeWeight u v ⟨(i,0),(pairSide b).opposite⟩ + 1 := by
    by_cases hneg : i < 0
    · have hb : b = .left := rayBlock_neg hneg
      rw [hb]
      exact s.1.2
    · have hb : b = .right := rayBlock_pos (by omega)
      rw [hb]
      exact s.2.2
  omega

end TurmiteLean.Highways.PlateauBoundary
