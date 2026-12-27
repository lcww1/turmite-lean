import TurmiteLean.Highways.PlateauBoundary.OneLevelYInterface

/-!
# Counters between two uses of a link

**Setting.** All results concern the actual blank LLRR laps. The counter `countAt t p` is taken before the lap t. The column I is
even and nonzero, P = (I, 0), and Z = (z, 0) is a horizontal neighbour of P. The link is the edge between them, that is the side
`linkSide I z` of Z and the opposite side of P.

**Results.**
* `horizontal_counter_at_use`: at a lap t using a horizontal side m of P, the counters of m and of the north side of P satisfy an
  exact linear relation, with constants given by m and the parity of t.
* `horizontal_interval_count`: if the laps a ≤ c both use m, the north weight of P over the closed interval [a, c] is determined
  by the weight of m and the parities of a and c. The case a = c is included.
* `four_link_interior`: let the link have weight 4 over [u, v) and the outward side of Z weight 0. If an even lap e and an odd
  lap q of [u, v) use the link without the south side of Z, the north weight of P over the laps strictly between them is 0 if
  e < q and 6 if q < e.

**Route.** The first result is `west_count_exact` before and after the lap, split by the residue of the north counter modulo 4.
The second is the difference of the first at a and c, with the uses on lap c added. For the third, both laps meet Z in the same
rotor block, and the symbol of Z has the parity of the lap. So e finds the first symbol of the block and q the second. The visit
total of Z therefore changes by 1 modulo 4 from e to q, and by 3 from q to e. It changes by 1, 2 or 3, since there are four visits
in all and both laps make one. Hence there are exactly 2 or 4 link uses on the closed interval. By the second result P has north
weight 2 or 8 there, and each end lap contributes one.

**Scope.** No equality of return data, schedule, selected interface or level is assumed. The third theorem does not require a list
of all link-alone laps. The weights compare counters at u and v. No equality of the endpoint symbols is required, and all intervals
are in ordinary lap order. The theorem leaves open whether such laps occur. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## One lap -/

/-- A lap that uses a side raises its counter by one. -/
private theorem countAt_used (t : Nat) (p : LatticeHalfEdge) (h : OnGamma (lapIter t Parity.blank) p) :
    countAt (t+1) p = countAt t p + 1 := by
  rw [countAt_step, (ind_one_iff t 0 p).mpr h]

/-- A lap that uses a horizontal side of a cell with unused south side uses its north side. Adapted from the private
`visit_through_north` in OddCharges.lean. -/
private theorem north_of_horizontal (t : Nat) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hin : OnGamma (lapIter t Parity.blank) ⟨x,m⟩) (iS : ind t 0 ⟨x,Side.south⟩ = 0) :
    OnGamma (lapIter t Parity.blank) ⟨x,Side.north⟩ := by
  have hv := (side_rotor t 0 x iS m hm ((ind_one_iff t 0 _).mpr hin)).1
  have ns := ind_ns t 0 x
  exact (ind_one_iff t 0 _).mp (by omega)

/-- On a lap using a horizontal side m of a row-zero cell without its south side, the rotor of the cell is the one pairing m with
north, and the visit total has the parity of the lap. Adapted from the private `visit_through_north` in OddCharges.lean. -/
private theorem rotor_and_total (t : Nat) (i : Int) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hin : OnGamma (lapIter t Parity.blank) ⟨(i,0),m⟩)
    (hS : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.south⟩) :
    rotorOf (lapIter t Parity.blank (i,0)) = rN (oddColour (i,0)) m ∧ blankVisitTotal t (i,0) % 2 = t % 2 := by
  have iS : ind t 0 ⟨(i,0),Side.south⟩ = 0 := (ind_zero_iff t 0 _).mpr hS
  have hr := (side_rotor t 0 (i,0) iS m hm ((ind_one_iff t 0 _).mpr hin)).2
  have cN := countAt_mod_two_on_gamma t _ (north_of_horizontal t (i,0) m hm hin iS)
  have cS : countAt t ⟨(i,0),Side.south⟩ % 2 = 0 := axis_bit_off t i hS
  have tot := blankVisitTotal_eq_north_add_south t (i,0)
  rw [← countAt_eq, ← countAt_eq] at tot
  exact ⟨hr, by omega⟩

/-- Two symbols with the same rotor lie in the same half of 0, 1, 2, 3. -/
private theorem same_block : ∀ a b : Symbol, rotorOf a = rotorOf b → a.val / 2 = b.val / 2 := by decide

/-! ## The counters at an even column -/

/-- At a lap t using the horizontal side m of P = (I, 0), twice the counter of m, plus 2 if m is west, is the north counter plus the
parity of t. All counters are taken before the lap. -/
theorem horizontal_counter_at_use (t : Nat) (I : Int) (hi : I % 2 = 0) (hne : I ≠ 0)
    (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (ht : OnGamma (lapIter t Parity.blank) ⟨(I,0),m⟩) :
    2 * countAt t ⟨(I,0),m⟩ + (if m = Side.east then 0 else 2) =
      countAt t ⟨(I,0),Side.north⟩ + t % 2 := by
  have hN := north_of_horizontal t (I,0) m hm ht (even_south_zero t 0 I hi hne)
  have par := countAt_mod_two_on_gamma t _ hN
  have sN := countAt_used t _ hN
  have sm := countAt_used t _ ht
  have w0 := west_count_exact t I hi hne
  have w1 := west_count_exact (t+1) I hi hne
  have t0 := blankVisitTotal_eq_count t (I,0)
  have t1 := blankVisitTotal_eq_count (t+1) (I,0)
  rw [even_column_total_eq_north _ I hi hne] at t0 t1
  rcases hm with rfl | rfl
  · rw [ite_eq_left rfl]
    split at w0 <;> split at w1 <;> omega
  · rw [ite_eq_right (by decide)]
    split at w0 <;> split at w1 <;> omega

/-- If the laps a ≤ c both use the horizontal side m of P = (I, 0), the weights of m and of the north side over the closed interval
[a, c] determine each other through the parities of a and c. For a = c both weights are one. -/
theorem horizontal_interval_count (a c : Nat) (hac : a ≤ c)
    (I : Int) (hi : I % 2 = 0) (hne : I ≠ 0)
    (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (ha : OnGamma (lapIter a Parity.blank) ⟨(I,0),m⟩)
    (hc : OnGamma (lapIter c Parity.blank) ⟨(I,0),m⟩) :
    edgeWeight a (c+1) ⟨(I,0),Side.north⟩ + 1 + c % 2 =
      2 * edgeWeight a (c+1) ⟨(I,0),m⟩ + a % 2 := by
  have ka := horizontal_counter_at_use a I hi hne m hm ha
  have kc := horizontal_counter_at_use c I hi hne m hm hc
  have sN := countAt_used c _ (north_of_horizontal c (I,0) m hm hc (even_south_zero c 0 I hi hne))
  have sm := countAt_used c _ hc
  have lN := countAt_mono hac ⟨(I,0),Side.north⟩
  have lm := countAt_mono hac ⟨(I,0),m⟩
  unfold edgeWeight
  omega

/-! ## The link -/

/-- Adapted from the private declaration of this name in BoundaryVisits.lean. -/
private theorem opposite_horizontal {l : Side} (hl : l = Side.east ∨ l = Side.west) :
    l.opposite = Side.east ∨ l.opposite = Side.west := by
  rcases hl with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The link, seen from P, is the side of P opposite to `linkSide I z`. -/
private theorem link_cross (I z : Int) (hz : z = I-1 ∨ z = I+1) :
    cross ⟨(z,0),linkSide I z⟩ = ⟨(I,0),(linkSide I z).opposite⟩ := by
  unfold linkSide
  rcases hz with rfl | rfl
  · rw [ite_eq_right (by omega)]
    show (⟨(I-1+1,0),Side.west⟩ : LatticeHalfEdge) = ⟨(I,0),Side.west⟩
    rw [Int.sub_add_cancel]
  · rw [ite_eq_left (by omega)]
    show (⟨(I+1-1,0),Side.east⟩ : LatticeHalfEdge) = ⟨(I,0),Side.east⟩
    rw [Int.add_sub_cancel]

/-- The two half-edges of an edge have the same counter. Copied from the private declaration of this name in F1LightBound.lean. -/
private theorem countAt_cross (t : Nat) (q : LatticeHalfEdge) : countAt t (cross q) = countAt t q := by
  rw [countAt_eq, countAt_eq]
  exact blank_counters_crossConsistent t q

/-- The visit total is the sum of the counters of a horizontal side and the opposite one. -/
private theorem total_opposite (t : Nat) (x : Cell) {l : Side} (hl : l = Side.east ∨ l = Side.west) :
    blankVisitTotal t x = countAt t ⟨x,l⟩ + countAt t ⟨x,l.opposite⟩ := by
  have k := blankVisitTotal_eq_count t x
  rcases hl with rfl | rfl
  · exact k
  · exact k.trans (Nat.add_comm _ _)

/-- Let the side l of (z, 0) have weight 4 over [u, v) and the opposite side weight 0. Between two laps a < c of [u, v) that use l,
the counter of l grows by 1, 2 or 3, and so does the visit total, by the same amount. -/
private theorem link_growth (u v a c : Nat) (ha : u ≤ a) (hac : a < c) (hc : c < v) (z : Int) {l : Side}
    (hl : l = Side.east ∨ l = Side.west)
    (hA : edgeWeight u v ⟨(z,0),l⟩ = 4) (hB : edgeWeight u v ⟨(z,0),l.opposite⟩ = 0)
    (ga : OnGamma (lapIter a Parity.blank) ⟨(z,0),l⟩) (gc : OnGamma (lapIter c Parity.blank) ⟨(z,0),l⟩) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ 3 ∧ countAt c ⟨(z,0),l⟩ = countAt a ⟨(z,0),l⟩ + d ∧
      blankVisitTotal c (z,0) = blankVisitTotal a (z,0) + d := by
  have sa := countAt_used a _ ga
  have sc := countAt_used c _ gc
  have l1 := countAt_mono ha ⟨(z,0),l⟩
  have l2 := countAt_mono (show a+1 ≤ c from hac) ⟨(z,0),l⟩
  have l3 := countAt_mono (show c+1 ≤ v from hc) ⟨(z,0),l⟩
  have o1 := countAt_mono ha ⟨(z,0),l.opposite⟩
  have o2 := countAt_mono (Nat.le_of_lt hac) ⟨(z,0),l.opposite⟩
  have o3 := countAt_mono (Nat.le_of_lt hc) ⟨(z,0),l.opposite⟩
  have ta := total_opposite a (z,0) hl
  have tc := total_opposite c (z,0) hl
  unfold edgeWeight at hA hB
  exact ⟨countAt c ⟨(z,0),l⟩ - countAt a ⟨(z,0),l⟩, by omega, by omega, by omega, by omega⟩

/-- Let the laps a < c use the link, and let its counter grow by d from a to c. Then the north weight of P over the laps strictly
between them is 2d - 1, corrected by the parities of a and c. -/
private theorem strict_interior (a c d : Nat) (hac : a < c) (I z : Int) (hi : I % 2 = 0) (hne : I ≠ 0) (hz : z = I-1 ∨ z = I+1)
    (ga : OnGamma (lapIter a Parity.blank) ⟨(z,0),linkSide I z⟩)
    (gc : OnGamma (lapIter c Parity.blank) ⟨(z,0),linkSide I z⟩)
    (hd : countAt c ⟨(z,0),linkSide I z⟩ = countAt a ⟨(z,0),linkSide I z⟩ + d) :
    edgeWeight (a+1) c ⟨(I,0),Side.north⟩ + 1 + c % 2 = 2 * d + a % 2 := by
  have hm := opposite_horizontal (linkSide_horizontal I z)
  have pa := (onGamma_cross _ _).mpr ga
  have pc := (onGamma_cross _ _).mpr gc
  rw [← countAt_cross c, ← countAt_cross a] at hd
  rw [link_cross I z hz] at pa pc hd
  have k := horizontal_interval_count a c (Nat.le_of_lt hac) I hi hne _ hm pa pc
  have sm := countAt_used c _ pc
  have na := countAt_used a _ (north_of_horizontal a (I,0) _ hm pa (even_south_zero a 0 I hi hne))
  have nc := countAt_used c _ (north_of_horizontal c (I,0) _ hm pc (even_south_zero c 0 I hi hne))
  have ln := countAt_mono (show a+1 ≤ c from hac) ⟨(I,0),Side.north⟩
  unfold edgeWeight at k ⊢
  omega

/-- Let the link have weight 4 over [u, v) and the outward side of Z = (z, 0) weight 0, and let an even lap e and an odd lap q of
[u, v) use the link without the south side of Z. Over the laps strictly between them the north side of P = (I, 0) has weight 0 if
e < q, and weight 6 if q < e. -/
theorem four_link_interior (u v e q : Nat)
    (he : u ≤ e) (hev : e < v) (pe : e % 2 = 0)
    (hq : u ≤ q) (hqv : q < v) (pq : q % 2 = 1)
    (I z : Int) (hi : I % 2 = 0) (hne : I ≠ 0) (hz : z = I-1 ∨ z = I+1)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (le : linkAlone I z e) (lq : linkAlone I z q) :
    (e < q → edgeWeight (e+1) q ⟨(I,0),Side.north⟩ = 0) ∧
    (q < e → edgeWeight (q+1) e ⟨(I,0),Side.north⟩ = 6) := by
  have hl := linkSide_horizontal I z
  obtain ⟨re, te⟩ := rotor_and_total e z _ hl le.1 le.2
  obtain ⟨rq, tq⟩ := rotor_and_total q z _ hl lq.1 lq.2
  have blk := same_block _ _ (re.trans rq.symm)
  rw [blank_symbol_val_eq_visitTotal_mod_four, blank_symbol_val_eq_visitTotal_mod_four] at blk
  constructor
  · intro h
    obtain ⟨d, d1, d3, hd, ht⟩ := link_growth u v e q he h hqv z hl hA hB le.1 lq.1
    have k := strict_interior e q d h I z hi hne hz le.1 lq.1 hd
    omega
  · intro h
    obtain ⟨d, d1, d3, hd, ht⟩ := link_growth u v q e hq h hev z hl hA hB lq.1 le.1
    have k := strict_interior q e d h I z hi hne hz lq.1 le.1 hd
    omega

end TurmiteLean.Highways.PlateauBoundary
