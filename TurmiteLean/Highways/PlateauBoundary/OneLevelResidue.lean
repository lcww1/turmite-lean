import TurmiteLean.Highways.PlateauBoundary.OneLevelDoubles

/-!
# The residue and the cyclic order of the four outward uses

**Setting.** u < v are odd returns of the blank LLRR history with equal return data. Laps are absolute and lie in [u, v), and
r = `mirrorMate u v m` is the cyclic mate, which pairs v - 1 with u. V = `rayRises u v true + rayRises u v false` and
s = `columnLevel u v (-2) + columnLevel u v 2`.

**Notation.** For a rotor b, X = `pairCell b` is the neighbour (-1, 0) of the origin O for `left` and (1, 0) for `right`, and
Y = `pairCell (otherBlock b)` is the other neighbour. An outward use for b is a lap that uses the side `pairSide b` of X, which is
the physical side pointing away from O. R(t) is `neighbourResidue b t`. The laps m, r, e and q are those of `OneLevelDoubles`: m
is the mark, r its mate, and e (even) and q (odd) are the doubles of O that cross at Y.

**Results.**
* `neighbour_residue_interval`: over [a, z) the residue increases, modulo 4, by the sum of the two outward weights. No return
  hypothesis is made.
* `opposite_double_residue`: if the outward weight of Y is zero, an `OppositeDouble` of parity p has residue 2p and is not an
  outward use for b. It needs no further hypothesis on the separation, levels or outward weight of X.
* `eight_equality_outward_residues`: if v - u = 8V + 8 and s = 1, the outward weights of X and Y are 4 and 0, R is 0 at e and 2 at
  q, neither of which is an outward use, and R is 2 + t % 2 at t = m and at t = r.
* `eight_equality_outward_order`: in that case there are exactly two further outward uses i and j, with residues 0 and 1. Read
  forward from e, and wrapping at most once from v - 1 to u, the order is e, i, j, q, and m and r lie after q and before the return
  to e. The order of m and r between themselves is not stated.
* `eight_equality_one_outward`: if v - u = 8V + 8 and s = 1, the allocation and outward order follow without a supplied schedule.

**Route.** When Y has zero outward weight, the symbol triple (X, Y, O) at an `OppositeDouble` is (2, 2, 0) or (3, 3, 0)
for `left` and (0, 0, 2) or (1, 1, 2) for `right`, on even and odd laps respectively. In the case v - u = 8V + 8 and s = 1,
the outward counter A of X satisfies A(v) = A(u) + 4. Set
K(t) = A(t) + 4 for t < e and K(t) = A(t) for e ≤ t. Along the window read forward from e, K does not decrease, and it increases by
one after each outward use. Also R(t) = K(t) - K(e) modulo 4, and K(t) < K(e) + 4 at an outward use. So outward uses have distinct
residues, which increase along this reading. The residues 0 and 1 are attained because A takes every value from A(u) to A(v). As
R(q) = 2 and q is not an outward use, the uses of residues 0 and 1 lie before q. The marked pair accounts for residues 2 and 3 after q.

**Scope.** These are necessary conditions. It is not shown that such a pair u < v exists. Nothing is asserted about the order of e
and q as natural numbers, nor that e and q are mirror mates. The history is not assumed periodic: only the equality of the return
data at u and v and the counter increment of 4 are used at the join. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-- The lap t lies strictly between a and z when [u, v) is read forward from a, wrapping from v - 1 to u if z < a. The endpoints
a and z are excluded, and for a = z no lap qualifies. -/
def OpenLapArc (u v a z t : Nat) : Prop :=
  u ≤ a ∧ a < v ∧ u ≤ z ∧ z < v ∧ u ≤ t ∧ t < v ∧
  ((a < t ∧ t < z) ∨ (z < a ∧ (a < t ∨ t < z)))

/-- The lap t uses the outward side of `pairCell b`, that is west of (-1, 0) for `left` and east of (1, 0) for `right`. -/
def OutwardUse (b : Rotor) (t : Nat) : Prop :=
  OnGamma (lapIter t Parity.blank) ⟨pairCell b,pairSide b⟩

/-- With r = `mirrorMate u v m`, the six laps m, r, e, q, i, j are distinct, and m, r, i, j are exactly the outward uses in [u, v).
Read cyclically forward from e, the laps i and then j lie strictly between e and q, and m and r lie strictly between q and e. The
residues at i and j are 0 and 1. The order of m and r is not part of the statement. -/
def OneLevelOutwardOrder (u v : Nat) (b : Rotor) (m e q i j : Nat) : Prop :=
  let r := mirrorMate u v m
  OpenLapArc u v e q i ∧ OpenLapArc u v e q j ∧ OpenLapArc u v e j i ∧
  OpenLapArc u v q e m ∧ OpenLapArc u v q e r ∧
  [m,r,e,q,i,j].Nodup ∧ neighbourResidue b i = 0 ∧ neighbourResidue b j = 1 ∧
  ∀ t : Nat, u ≤ t → t < v →
    (OutwardUse b t ↔ t = m ∨ t = r ∨ t = i ∨ t = j) ∧
    ((OutwardUse b t ∧ OpenLapArc u v e q t) ↔ t = i ∨ t = j) ∧
    ((OutwardUse b t ∧ OpenLapArc u v q e t) ↔ t = m ∨ t = r)

/-! ## The interval law -/

/-- Copied from the private `symbol_val_step` in PlateauEighteenLap/MarkedSpacing.lean. -/
private theorem val_step (t : Nat) (x : Cell) :
    (lapIter (t+1) Parity.blank x).val = ((lapIter t Parity.blank x).val + vis t 0 x) % 4 := by
  have e : lapIter (t+1) Parity.blank x = lapIter t Parity.blank x + increment (vis t 0 x) := symbol_step t 0 x
  rw [e]
  show ((lapIter t Parity.blank x).val + vis t 0 x % 4) % 4 = _
  omega

/-- One lap advances the residue by the number of outward sides used. Adapted from the private `residue_step` in
PlateauEighteenLap/MarkedSpacing.lean. -/
private theorem residue_step (b : Rotor) (t : Nat) : neighbourResidue b (t+1) =
    (neighbourResidue b t + (ind t 0 ⟨(-1,0),Side.west⟩ + ind t 0 ⟨(1,0),Side.east⟩)) % 4 := by
  have cW : ind t 0 ⟨(-1,0),Side.east⟩ = ind t 0 ⟨(0,0),Side.west⟩ := ind_cross t 0 ⟨(0,0),Side.west⟩
  have cE : ind t 0 ⟨(1,0),Side.west⟩ = ind t 0 ⟨(0,0),Side.east⟩ := ind_cross t 0 ⟨(0,0),Side.east⟩
  have e0 := ind_ew t 0 (0,0)
  have eW := ind_ew t 0 (-1,0)
  have eE := ind_ew t 0 (1,0)
  have l0 := (lapIter t Parity.blank (0,0)).isLt
  unfold neighbourResidue
  rw [val_step, val_step, val_step]
  generalize (if b = Rotor.left then 0 else 2) = c
  omega

private theorem weight_step (a z : Nat) (haz : a ≤ z) (p : LatticeHalfEdge) :
    edgeWeight a (z+1) p = edgeWeight a z p + ind z 0 p := by
  have s := countAt_step z p
  have l := countAt_mono haz p
  unfold edgeWeight
  omega

/-- **The interval law.** From a to z the residue increases, modulo 4, by the sum of the two outward weights over [a, z). -/
theorem neighbour_residue_interval (b : Rotor) (a z : Nat) (haz : a ≤ z) :
    neighbourResidue b z =
      (neighbourResidue b a + edgeWeight a z ⟨(-1,0),Side.west⟩ +
        edgeWeight a z ⟨(1,0),Side.east⟩) % 4 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le haz
  induction n with
  | zero =>
    have l : neighbourResidue b a < 4 := Nat.mod_lt _ (by decide)
    unfold edgeWeight
    simp only [Nat.add_zero, Nat.sub_self]
    omega
  | succ n ih =>
    have k := ih (by omega)
    rw [← Nat.add_assoc, residue_step, weight_step a (a+n) (by omega), weight_step a (a+n) (by omega)]
    omega

/-! ## One lap crossing at a neighbour of the origin

The first six private declarations are copies of those of the same names in ZeroDoubleBound.lean and OddCharges.lean. -/

private theorem unused_of_weight_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

private theorem symbol_blocks : ∀ a : Symbol,
    (rotorOf a = .left → a.val < 2) ∧ (rotorOf a = .right → 2 ≤ a.val) := by decide

private theorem even_symbols : ∀ a : Symbol, parity a = 0 →
    (rotorOf a = .left → a.val = 0) ∧ (rotorOf a = .right → a.val = 2) := by decide

private theorem not_both_neighbours (t : Nat) (h1 : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (h2 : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩) : False := by
  obtain ⟨a, -, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have a1 := (hiff (-1)).mp h1
  have a2 := (hiff 1).mp h2
  omega

private theorem visit_through_north (t : Nat) (i : Int) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hin : OnGamma (lapIter t Parity.blank) ⟨(i,0),m⟩)
    (hS : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.south⟩) :
    rotorOf (lapIter t Parity.blank (i,0)) = rN (oddColour (i,0)) m ∧
    (lapIter t Parity.blank (i,0)).val % 2 = t % 2 := by
  have iS : ind t 0 ⟨(i,0),Side.south⟩ = 0 := (ind_zero_iff t 0 _).mpr hS
  obtain ⟨hv, hr⟩ := side_rotor t 0 (i,0) iS m hm ((ind_one_iff t 0 _).mpr hin)
  have ns := ind_ns t 0 (i,0)
  have hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ := (ind_one_iff t 0 _).mp (by omega)
  have cN := countAt_mod_two_on_gamma t _ hN
  have cS : countAt t ⟨(i,0),Side.south⟩ % 2 = 0 := axis_bit_off t i hS
  have tot := blankVisitTotal_eq_north_add_south t (i,0)
  rw [← countAt_eq, ← countAt_eq] at tot
  have val := blank_symbol_val_eq_visitTotal_mod_four t (i,0)
  exact ⟨hr, by omega⟩

private theorem visit_through_south (t : Nat) (i : Int) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hS : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.south⟩)
    (hO : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),m.opposite⟩) :
    vis t 0 (i,0) = 1 ∧ rotorOf (lapIter t Parity.blank (i,0)) = rS (oddColour (i,0)) m := by
  have iS : ind t 0 ⟨(i,0),Side.south⟩ = 1 := (ind_one_iff t 0 _).mpr hS
  have iO : ind t 0 ⟨(i,0),m.opposite⟩ = 0 := (ind_zero_iff t 0 _).mpr hO
  have ns := ind_ns t 0 (i,0)
  have ew : ind t 0 ⟨(i,0),m⟩ + ind t 0 ⟨(i,0),m.opposite⟩ = vis t 0 (i,0) := by
    have e := ind_ew t 0 (i,0)
    rcases hm with rfl | rfl
    · exact e
    · exact (Nat.add_comm _ _).trans e
  have l := ind_le_one t 0 ⟨(i,0),m⟩
  exact ⟨by omega, side_rotor_south t 0 (i,0) (by omega) m hm (by omega)⟩

/-- A side of weight zero over [u, v) is unused on [u, v], the end v included. At v this is transferred from u by the equality of
the two tilings. Adapted from the private `zero_outward_unused_closed` in ZeroDoubleBound.lean. -/
private theorem unused_closed (u v : Nat) (huv : u < v) (h : BlankReturnDataEq u v) (p : LatticeHalfEdge)
    (h0 : edgeWeight u v p = 0) (t : Nat) (ht : u ≤ t) (htv : t ≤ v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  by_cases e : t = v
  · rw [e, onGamma_eq_of_tiling (tiling_eq_of_rotor h.2.1)]
    exact unused_of_weight_zero u v p h0 u (Nat.le_refl u) huv
  · exact unused_of_weight_zero u v p h0 t ht (by omega)

/-- Copied from the private declaration of this name in OddCharges.lean. For an odd lap t of [u, v) crossing at a neighbour a of the
origin, the lap r is t - 1 or, for t = u, the lap v - 1. It also crosses at a, and after it (a, 0) has its symbol before t. -/
private theorem preceding_crossing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (ho : t % 2 = 1) (a : Int) (ha : a = 1 ∨ a = -1)
    (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) :
    ∃ r : Nat, u ≤ r ∧ r < v ∧ OnGamma (lapIter r Parity.blank) (axisHalfEdge a) ∧
      (lapIter t Parity.blank (a,0)).val = ((lapIter r Parity.blank (a,0)).val + vis r 0 (a,0)) % 4 := by
  by_cases e : t = u
  · subst e
    obtain ⟨r, rfl⟩ : ∃ r, v = r + 1 := ⟨v-1, by omega⟩
    have hx : ¬ returnMask t (r+1) (a,0) := fun hm => by
      have := mask_ne t (r+1) hu hv h a hm
      omega
    have same : lapIter (r+1) Parity.blank (a,0) = lapIter t Parity.blank (a,0) := by
      rw [congrFun (field_eq_toggle t (r+1) hu hv h) (a,0), toggleOn_of_not _ hx]
    refine ⟨r, by omega, by omega, (mirror_pairing r (by omega) a).mpr ?_, ?_⟩
    · rw [onGamma_eq_of_tiling (tiling_eq_of_rotor h.2.1)]
      exact hc
    · rw [← same]
      exact val_step r (a,0)
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t-1, by omega⟩
    exact ⟨r, by omega, by omega, (mirror_pairing r (by omega) a).mpr hc, val_step r (a,0)⟩

/-- A crossing at (1, 0), whose outward weight is zero, begins at the symbol 2 on an even lap and 3 on an odd lap. Specialised from
the east cases of `zero_even_crossing_residue` and `zero_odd_crossing_residue`. -/
private theorem east_crossing_symbol (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (hz : edgeWeight u v ⟨(1,0),Side.east⟩ = 0) (t : Nat) (ht : u ≤ t) (htv : t < v)
    (hc : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩) :
    (lapIter t Parity.blank (1,0)).val = 2 + t % 2 := by
  have out := unused_closed u v huv h _ hz
  have block : ∀ s, u ≤ s → s ≤ v → OnGamma (lapIter s Parity.blank) ⟨(1,0),Side.south⟩ →
      vis s 0 (1,0) = 1 ∧ 2 ≤ (lapIter s Parity.blank (1,0)).val := fun s hs hsv g => by
    obtain ⟨one, r⟩ := visit_through_south s 1 Side.west (Or.inr rfl) g (out s hs hsv)
    exact ⟨one, (symbol_blocks _).2 (r.trans (by decide))⟩
  obtain ⟨one, sT⟩ := block t ht (Nat.le_of_lt htv) hc
  have lT := (lapIter t Parity.blank (1,0)).isLt
  rcases Nat.mod_two_eq_zero_or_one t with p | p
  · have sN := (block (t+1) (by omega) htv ((mirror_pairing t p 1).mp hc)).2
    have step := val_step t (1,0)
    omega
  · obtain ⟨r, hr, hrv, hcr, step⟩ := preceding_crossing u v hu hv huv h t ht htv p 1 (Or.inl rfl) hc
    obtain ⟨oneR, sR⟩ := block r hr (Nat.le_of_lt hrv) hcr
    have lR := (lapIter r Parity.blank (1,0)).isLt
    omega

/-- A crossing at (-1, 0), whose outward weight is zero, begins at the symbol 0 on an even lap and 1 on an odd lap. Specialised from
the west cases of `zero_even_crossing_residue` and `zero_odd_crossing_residue`. -/
private theorem west_crossing_symbol (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (hz : edgeWeight u v ⟨(-1,0),Side.west⟩ = 0) (t : Nat) (ht : u ≤ t) (htv : t < v)
    (hc : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩) :
    (lapIter t Parity.blank (-1,0)).val = t % 2 := by
  have out := unused_closed u v huv h _ hz
  have block : ∀ s, u ≤ s → s ≤ v → OnGamma (lapIter s Parity.blank) ⟨(-1,0),Side.south⟩ →
      vis s 0 (-1,0) = 1 ∧ (lapIter s Parity.blank (-1,0)).val < 2 := fun s hs hsv g => by
    obtain ⟨one, r⟩ := visit_through_south s (-1) Side.east (Or.inl rfl) g (out s hs hsv)
    exact ⟨one, (symbol_blocks _).1 (r.trans (by decide))⟩
  obtain ⟨one, sT⟩ := block t ht (Nat.le_of_lt htv) hc
  rcases Nat.mod_two_eq_zero_or_one t with p | p
  · have sN := (block (t+1) (by omega) htv ((mirror_pairing t p (-1)).mp hc)).2
    have step := val_step t (-1,0)
    omega
  · obtain ⟨r, hr, hrv, hcr, step⟩ := preceding_crossing u v hu hv huv h t ht htv p (-1) (Or.inr rfl) hc
    obtain ⟨oneR, sR⟩ := block r hr (Nat.le_of_lt hrv) hcr
    omega

/-- **The residue at an opposite double.** Let the outward weight of `pairCell (otherBlock b)` be zero. A lap of parity p that visits
the origin twice from b and crosses at `pairCell (otherBlock b)` has residue 2p and does not use the outward side of `pairCell b`. No
hypothesis is made on the separation, the levels or the outward weight of `pairCell b`. -/
theorem opposite_double_residue (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (b : Rotor) (p t : Nat) (hd : OppositeDouble u v b p t)
    (hz : edgeWeight u v ⟨pairCell (otherBlock b),pairSide (otherBlock b)⟩ = 0) :
    neighbourResidue b t = 2 * p ∧ ¬ OutwardUse b t := by
  obtain ⟨ht, htv, hp, ⟨rO, dO⟩, hc, -⟩ := hd
  have sO := even_symbols _ (stageH1 Parity.blank blank_blockAligned t (0,0) dO)
  have link := (visitCount_two_iff _ _).mp dO
  cases b
  · have hc' : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩ := hc
    have vO := sO.1 rO
    have vY := east_crossing_symbol u v hu hv huv h hz t ht htv hc'
    have inX : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
      (onGamma_cross _ ⟨(0,0),Side.west⟩).mpr (link Side.west)
    obtain ⟨rX, pX⟩ := visit_through_north t (-1) Side.east (Or.inl rfl) inX (fun g => not_both_neighbours t g hc')
    have vX := (symbol_blocks _).2 (rX.trans (by decide))
    have lX := (lapIter t Parity.blank (-1,0)).isLt
    refine ⟨?_, fun g => not_both_neighbours t (west_outward_forces_south t g) hc'⟩
    show (_ + _ + 4 - _ + 0) % 4 = _
    omega
  · have hc' : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩ := hc
    have vO := sO.2 rO
    have vY := west_crossing_symbol u v hu hv huv h hz t ht htv hc'
    have inX : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
      (onGamma_cross _ ⟨(0,0),Side.east⟩).mpr (link Side.east)
    obtain ⟨rX, pX⟩ := visit_through_north t 1 Side.west (Or.inr rfl) inX (fun g => not_both_neighbours t hc' g)
    have vX := (symbol_blocks _).1 (rX.trans (by decide))
    refine ⟨?_, fun g => not_both_neighbours t hc' (east_outward_forces_south t g)⟩
    show (_ + _ + 4 - _ + 2) % 4 = _
    omega

/-! ## The weights and the residues at equality -/

open Classical in
/-- Copied from the private `tally_pos` in OneLevel.lean. -/
private theorem tally_pos (u : Nat) (P : Nat → Prop) (t : Nat) (ht : u ≤ t) (hP : P t) :
    ∀ n, t < u + n → 0 < lapTally u P n
  | 0, h => by omega
  | n+1, h => by
    have step : lapTally u P (n+1) = lapTally u P n + (if P (u+n) then 1 else 0) := rfl
    rw [step]
    by_cases e : t = u + n
    · rw [← e, ite_eq_left hP]
      omega
    · have := tally_pos u P t ht hP n (by omega)
      omega

/-- At v - u = 8V + 8 and s = 1 the outward weights are 4 on the side of the mark and 0 on the other side. -/
private theorem equality_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m : Nat) (hm : u ≤ m) (hmv : m < v) (hmark : blockDouble (pairCell b) b m) :
    edgeWeight u v ⟨pairCell b,pairSide b⟩ = 4 ∧
    edgeWeight u v ⟨pairCell (otherBlock b),pairSide (otherBlock b)⟩ = 0 := by
  have pos := tally_pos u _ m hm hmark (v-u) (by omega)
  have outW : edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 * columnLevel u v (-2) := by
    have w := directional_outward_weight u v hu hv huv h (-2) (by decide) (by decide)
    rw [rayBlock_neg (by decide), ite_eq_left (by decide)] at w
    exact w
  have outE : edgeWeight u v ⟨(1,0),Side.east⟩ = 4 * columnLevel u v 2 := by
    have e := directional_outward_weight u v hu hv huv h 2 (by decide) (by decide)
    rw [rayBlock_pos (by decide), ite_eq_right (by decide)] at e
    exact e
  obtain ⟨-, -, -, side⟩ := eight_equality_one_orientation u v hu hv huv h heq hs
  cases b
  · have pos' : 0 < lapTally u (blockDouble (-1,0) .left) (v-u) := pos
    show edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 ∧ edgeWeight u v ⟨(1,0),Side.east⟩ = 0
    rcases side with ⟨x, z, -⟩ | ⟨-, -, x, -⟩
    · omega
    · exact absurd x (Nat.ne_of_gt pos')
  · have pos' : 0 < lapTally u (blockDouble (1,0) .right) (v-u) := pos
    show edgeWeight u v ⟨(1,0),Side.east⟩ = 4 ∧ edgeWeight u v ⟨(-1,0),Side.west⟩ = 0
    rcases side with ⟨-, -, -, y, -⟩ | ⟨z, x, -⟩
    · exact absurd y (Nat.ne_of_gt pos')
    · omega

/-- If the outward weight of the other neighbour is zero, the residue on [u, v] follows the outward counter of `pairCell b`. -/
private theorem residue_from_start (u v : Nat) (b : Rotor)
    (hz : edgeWeight u v ⟨pairCell (otherBlock b),pairSide (otherBlock b)⟩ = 0) (t : Nat) (ht : u ≤ t) (htv : t ≤ v) :
    neighbourResidue b t =
      (neighbourResidue b u + (countAt t ⟨pairCell b,pairSide b⟩ - countAt u ⟨pairCell b,pairSide b⟩)) % 4 := by
  have k := neighbour_residue_interval b u t ht
  have l := countAt_mono htv ⟨pairCell (otherBlock b),pairSide (otherBlock b)⟩
  cases b
  · have hz' : countAt v ⟨(1,0),Side.east⟩ - countAt u ⟨(1,0),Side.east⟩ = 0 := hz
    have l' : countAt t ⟨(1,0),Side.east⟩ ≤ countAt v ⟨(1,0),Side.east⟩ := l
    show _ = (_ + (countAt t ⟨(-1,0),Side.west⟩ - countAt u ⟨(-1,0),Side.west⟩)) % 4
    unfold edgeWeight at k
    omega
  · have hz' : countAt v ⟨(-1,0),Side.west⟩ - countAt u ⟨(-1,0),Side.west⟩ = 0 := hz
    have l' : countAt t ⟨(-1,0),Side.west⟩ ≤ countAt v ⟨(-1,0),Side.west⟩ := l
    show _ = (_ + (countAt t ⟨(1,0),Side.east⟩ - countAt u ⟨(1,0),Side.east⟩)) % 4
    unfold edgeWeight at k
    omega

private theorem counter_use (b : Rotor) (t : Nat) (g : OutwardUse b t) :
    countAt (t+1) ⟨pairCell b,pairSide b⟩ = countAt t ⟨pairCell b,pairSide b⟩ + 1 := by
  rw [countAt_step, (ind_one_iff t 0 _).mpr g]

private theorem counter_rest (b : Rotor) (t : Nat) (g : ¬ OutwardUse b t) :
    countAt (t+1) ⟨pairCell b,pairSide b⟩ = countAt t ⟨pairCell b,pairSide b⟩ := by
  rw [countAt_step, (ind_zero_iff t 0 _).mpr g]
  rfl

private theorem counter_total (u v : Nat) (huv : u < v) (b : Rotor)
    (hw : edgeWeight u v ⟨pairCell b,pairSide b⟩ = 4) :
    countAt v ⟨pairCell b,pairSide b⟩ = countAt u ⟨pairCell b,pairSide b⟩ + 4 := by
  have l := countAt_mono (Nat.le_of_lt huv) ⟨pairCell b,pairSide b⟩
  unfold edgeWeight at hw
  omega

/-- **The residues at equality.** Let v - u = 8V + 8 and s = 1, and let m, e and q be as in `OneLevelDoubles`. The outward weights are
4 at `pairCell b` and 0 at the other neighbour. The residue is 0 at e and 2 at q, and neither lap is an outward use. At m and at its
mate the residue is 2 on the even lap and 3 on the odd lap, whichever of the two is the mark and also if the pair is v - 1, u. -/
theorem eight_equality_outward_residues (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q) :
    let r := mirrorMate u v m
    edgeWeight u v ⟨pairCell b,pairSide b⟩ = 4 ∧
    edgeWeight u v ⟨pairCell (otherBlock b),pairSide (otherBlock b)⟩ = 0 ∧
    neighbourResidue b e = 0 ∧ neighbourResidue b q = 2 ∧
    ¬ OutwardUse b e ∧ ¬ OutwardUse b q ∧
    neighbourResidue b m = 2 + m % 2 ∧ neighbourResidue b r = 2 + r % 2 := by
  intro r
  obtain ⟨⟨m1, m2, -, -, -, par, -, mark, -, -, -, -, -, mX, -⟩, he, hq, -⟩ := ha
  have par' : m % 2 ≠ r % 2 := par
  obtain ⟨wX, wY⟩ := equality_weights u v hu hv huv h heq hs b m m1 m2 mark
  obtain ⟨e0, eN⟩ := opposite_double_residue u v hu hv huv h b 0 e he wY
  obtain ⟨q2, qN⟩ := opposite_double_residue u v hu hv huv h b 1 q hq wY
  obtain ⟨rm, rr⟩ := marked_pair_residue u v hu hv huv h b m m1 m2 mark
  refine ⟨wX, wY, e0, q2, eN, qN, rm, ?_⟩
  by_cases p : m % 2 = 0
  · -- The odd mate follows the mark by one outward use, across the join if m + 1 = v.
    have next : neighbourResidue b (m+1) = 3 := by
      have k0 := residue_from_start u v b wY m m1 (Nat.le_of_lt m2)
      have k1 := residue_from_start u v b wY (m+1) (by omega) m2
      have s := counter_use b m mX
      have l := countAt_mono m1 ⟨pairCell b,pairSide b⟩
      omega
    have mate : neighbourResidue b r = neighbourResidue b (m+1) := by
      show neighbourResidue b (mirrorMate u v m) = _
      unfold mirrorMate
      rw [ite_eq_left p]
      by_cases j : m + 1 = v
      · rw [ite_eq_left j, j]
        have k := residue_from_start u v b wY v (Nat.le_of_lt huv) (Nat.le_refl v)
        have k0 := residue_from_start u v b wY u (Nat.le_refl u) (Nat.le_of_lt huv)
        have tot := counter_total u v huv b wX
        omega
      · rw [ite_eq_right j]
    omega
  · rw [ite_eq_right p] at rr
    have rr' : neighbourResidue b r = 2 := rr
    omega

/-! ## The cyclic order

The lemmas of this section concern a natural counter A on a window [u, v) with A(v) = A(u) + 4, which increases by one after the laps
in U and is otherwise constant. `place` and `level` unwrap the window at e. -/

/-- The position of t when the window [u, v) is read forward from e. -/
private def place (u v e t : Nat) : Nat := if t < e then t + (v-u) else t

/-- The counter A when the window is read forward from e, for a total increment of 4. -/
private def level (A : Nat → Nat) (e t : Nat) : Nat := if t < e then A t + 4 else A t

private theorem arc_from (u v e z t : Nat) (he : u ≤ e ∧ e < v) (hz : u ≤ z ∧ z < v) (ht : u ≤ t ∧ t < v) :
    OpenLapArc u v e z t ↔ e < place u v e t ∧ place u v e t < place u v e z := by
  unfold OpenLapArc place
  split <;> split <;> omega

private theorem arc_to (u v e q t : Nat) (he : u ≤ e ∧ e < v) (hq : u ≤ q ∧ q < v) (ht : u ≤ t ∧ t < v) (heq : e ≠ q) :
    OpenLapArc u v q e t ↔ place u v e q < place u v e t := by
  unfold OpenLapArc place
  split <;> split <;> omega

private theorem place_first (u v e t : Nat) (he : u ≤ e ∧ e < v) (ht : u ≤ t ∧ t < v) (hne : t ≠ e) :
    e < place u v e t := by
  unfold place
  split <;> omega

private theorem place_inj (u v e s t : Nat) (hs : u ≤ s ∧ s < v) (ht : u ≤ t ∧ t < v)
    (h : place u v e s = place u v e t) : s = t := by
  unfold place at h
  split at h <;> split at h <;> omega

/-- The unwrapped counter does not decrease along the window read from e. -/
private theorem level_mono (A : Nat → Nat) (mono : ∀ s t, s ≤ t → A s ≤ A t) (u v e s t : Nat) (tot : A v = A u + 4)
    (hs : u ≤ s ∧ s < v) (ht : u ≤ t ∧ t < v)
    (h : place u v e s ≤ place u v e t) : level A e s ≤ level A e t := by
  unfold place at h
  unfold level
  by_cases s1 : s < e <;> by_cases t1 : t < e <;> simp only [s1, t1, ite_true, ite_false] at h ⊢
  · have := mono s t (by omega)
    omega
  · omega
  · have := mono s v (by omega)
    have := mono u t ht.1
    omega
  · exact mono s t h

/-- It increases strictly after a lap in U. -/
private theorem level_strict (A : Nat → Nat) (mono : ∀ s t, s ≤ t → A s ≤ A t) (u v e s t : Nat) (tot : A v = A u + 4)
    (hs : u ≤ s ∧ s < v) (ht : u ≤ t ∧ t < v) (use : A (s+1) = A s + 1)
    (h : place u v e s < place u v e t) : level A e s < level A e t := by
  unfold place at h
  unfold level
  by_cases s1 : s < e <;> by_cases t1 : t < e <;> simp only [s1, t1, ite_true, ite_false] at h ⊢
  · have := mono (s+1) t (by omega)
    omega
  · omega
  · have := mono (s+1) v (by omega)
    have := mono u t ht.1
    omega
  · have := mono (s+1) t (by omega)
    omega

/-- Every value from A(u) up to A(z), the last excluded, is the value of A at a lap in U. -/
private theorem counter_hit (A : Nat → Nat) (U : Nat → Prop) (use : ∀ t, U t → A (t+1) = A t + 1)
    (rest : ∀ t, ¬ U t → A (t+1) = A t) (u k : Nat) (hk : A u ≤ k) :
    ∀ n, k < A (u+n) → ∃ t, u ≤ t ∧ t < u + n ∧ U t ∧ A t = k := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.not_lt.mpr hk)
  | succ n ih =>
    intro h
    by_cases lt : k < A (u+n)
    · obtain ⟨t, t1, t2, t3⟩ := ih lt
      exact ⟨t, t1, by omega, t3⟩
    · rw [← Nat.add_assoc] at h
      by_cases g : U (u+n)
      · have := use _ g
        exact ⟨u+n, by omega, by omega, g, by omega⟩
      · have := rest _ g
        omega

/-- **The order of the laps in U.** R is A modulo 4 up to a constant, with R(e) = 0 and R(q) = 2, and e and q are not in U. The laps in U
have distinct residues. Those of residues 0 and 1 exist and lie in this order strictly between e and q, and those of residues 2 and 3
lie strictly between q and e. -/
private theorem counter_order (A R : Nat → Nat) (U : Nat → Prop) (u v e q : Nat)
    (mono : ∀ s t, s ≤ t → A s ≤ A t) (use : ∀ t, U t → A (t+1) = A t + 1) (rest : ∀ t, ¬ U t → A (t+1) = A t)
    (tot : A v = A u + 4) (res : ∀ t, u ≤ t → t ≤ v → R t = (R u + (A t - A u)) % 4)
    (he : u ≤ e ∧ e < v) (hq : u ≤ q ∧ q < v) (e0 : R e = 0) (q2 : R q = 2) (eN : ¬ U e) (qN : ¬ U q) :
    (∀ s t, u ≤ s ∧ s < v → u ≤ t ∧ t < v → U s → U t → R s = R t → s = t) ∧
    (∀ t, u ≤ t ∧ t < v → U t → (R t < 2 → OpenLapArc u v e q t) ∧ (2 ≤ R t → OpenLapArc u v q e t)) ∧
    (∀ t, OpenLapArc u v e q t → ¬ OpenLapArc u v q e t) ∧
    ∃ i j, (u ≤ i ∧ i < v) ∧ (u ≤ j ∧ j < v) ∧ U i ∧ U j ∧ R i = 0 ∧ R j = 1 ∧ OpenLapArc u v e j i := by
  have neq : e ≠ q := fun k => by rw [k, q2] at e0; omega
  have rE := res e he.1 (Nat.le_of_lt he.2)
  have aE := mono u e he.1
  have aE' := mono e v (Nat.le_of_lt he.2)
  -- The residue is the unwrapped counter from e, modulo 4.
  have lev : ∀ t, u ≤ t ∧ t < v → A e ≤ level A e t ∧ level A e t ≤ A e + 4 ∧ R t = (level A e t - A e) % 4 := by
    intro t ht
    have rT := res t ht.1 (Nat.le_of_lt ht.2)
    have a1 := mono u t ht.1
    have a2 := mono t v (Nat.le_of_lt ht.2)
    unfold level
    by_cases lt : t < e
    · have := mono t e (Nat.le_of_lt lt)
      rw [ite_eq_left lt]
      omega
    · have := mono e t (by omega)
      rw [ite_eq_right lt]
      omega
  have top : ∀ t, u ≤ t ∧ t < v → U t → level A e t = A e + R t := by
    intro t ht g
    obtain ⟨l1, l2, l3⟩ := lev t ht
    have s := use t g
    have lt4 : level A e t < A e + 4 := by
      unfold level
      by_cases lt : t < e
      · have := mono (t+1) e lt
        rw [ite_eq_left lt]
        omega
      · have := mono (t+1) v ht.2
        rw [ite_eq_right lt]
        omega
    omega
  have levQ : level A e q = A e + 2 := by
    obtain ⟨l1, l2, l3⟩ := lev q hq
    omega
  have before : ∀ s t, u ≤ s ∧ s < v → u ≤ t ∧ t < v → level A e s < level A e t → place u v e s < place u v e t := by
    intro s t hs ht lt
    apply Classical.byContradiction
    intro no
    have := level_mono A mono u v e t s tot ht hs (Nat.not_lt.mp no)
    omega
  have hit : ∀ k, k < 4 → ∃ t, (u ≤ t ∧ t < v) ∧ U t ∧ R t = k := by
    intro k hk
    have back : u + (v-u) = v := by omega
    by_cases low : A e + k < A v
    · obtain ⟨t, t1, t2, g, t3⟩ := counter_hit A U use rest u (A e + k) (by omega) (v-u) (by rw [back]; exact low)
      have ht : u ≤ t ∧ t < v := ⟨t1, by omega⟩
      have ge : ¬ t < e := fun lt => by
        have := mono (t+1) e lt
        have := use t g
        omega
      have l := top t ht g
      unfold level at l
      rw [ite_eq_right ge] at l
      exact ⟨t, ht, g, by omega⟩
    · obtain ⟨t, t1, t2, g, t3⟩ := counter_hit A U use rest u (A e + k - 4) (by omega) (v-u) (by rw [back]; omega)
      have ht : u ≤ t ∧ t < v := ⟨t1, by omega⟩
      have lt : t < e := by
        apply Classical.byContradiction
        intro ge
        have := mono e t (Nat.not_lt.mp ge)
        omega
      have l := top t ht g
      unfold level at l
      rw [ite_eq_left lt] at l
      exact ⟨t, ht, g, by omega⟩
  have notE : ∀ t, U t → t ≠ e := fun t g k => eN (k ▸ g)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hs ht gs gt k
    have ls := top s hs gs
    have lt := top t ht gt
    rcases Nat.lt_trichotomy (place u v e s) (place u v e t) with c | c | c
    · have := level_strict A mono u v e s t tot hs ht (use s gs) c
      omega
    · exact place_inj u v e s t hs ht c
    · have := level_strict A mono u v e t s tot ht hs (use t gt) c
      omega
  · intro t ht g
    have l := top t ht g
    refine ⟨fun lo => (arc_from u v e q t he hq ht).mpr ⟨place_first u v e t he ht (notE t g), ?_⟩,
      fun hi => (arc_to u v e q t he hq ht neq).mpr ?_⟩
    · exact before t q ht hq (by omega)
    · rcases Nat.lt_trichotomy (place u v e t) (place u v e q) with c | c | c
      · have := level_strict A mono u v e t q tot ht hq (use t g) c
        omega
      · exact absurd g ((place_inj u v e t q ht hq c) ▸ qN)
      · exact c
  · intro t a1 a2
    have ht : u ≤ t ∧ t < v := ⟨a1.2.2.2.2.1, a1.2.2.2.2.2.1⟩
    have b1 := (arc_from u v e q t he hq ht).mp a1
    have b2 := (arc_to u v e q t he hq ht neq).mp a2
    omega
  · obtain ⟨i, hi, gi, ri⟩ := hit 0 (by omega)
    obtain ⟨j, hj, gj, rj⟩ := hit 1 (by omega)
    refine ⟨i, j, hi, hj, gi, gj, ri, rj, (arc_from u v e j i he hj hi).mpr
      ⟨place_first u v e i he hi (notE i gi), before i j hi hj ?_⟩⟩
    have li := top i hi gi
    have lj := top j hj gj
    omega

/-- **The order at equality.** Let v - u = 8V + 8 and s = 1, and let m, e and q be as in `OneLevelDoubles`. Besides m and its mate there
are exactly two outward uses of `pairCell b` in [u, v). They have the residues 0 and 1 and lie in this order strictly between e and q
when the window is read forward from e, while m and its mate lie strictly between q and e. -/
theorem eight_equality_outward_order (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q) :
    ∃ i j : Nat, OneLevelOutwardOrder u v b m e q i j := by
  obtain ⟨wX, wY, e0, q2, eN, qN, rm, rr⟩ := eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha
  obtain ⟨⟨m1, m2, r1, r2, mr, par, -, -, -, -, -, -, -, mX, rX, -⟩, ⟨e1, e2, -⟩, ⟨q1, q2', -⟩, -⟩ := ha
  have gm : OutwardUse b m := mX
  have gr : OutwardUse b (mirrorMate u v m) := rX
  obtain ⟨inj, arcs, apart, i, j, hi, hj, gi, gj, ri, rj, ij⟩ :=
    counter_order (fun t => countAt t ⟨pairCell b,pairSide b⟩) (neighbourResidue b) (OutwardUse b) u v e q
      (fun _ _ k => countAt_mono k _) (counter_use b) (counter_rest b) (counter_total u v huv b wX)
      (residue_from_start u v b wY) ⟨e1, e2⟩ ⟨q1, q2'⟩ e0 q2 eN qN
  refine ⟨i, j, ?_⟩
  unfold OneLevelOutwardOrder
  generalize mirrorMate u v m = r at r1 r2 mr par rr gr ⊢
  have am := (arcs m ⟨m1, m2⟩ gm).2 (by omega)
  have ar := (arcs r ⟨r1, r2⟩ gr).2 (by omega)
  have ai := (arcs i hi gi).1 (by omega)
  have aj := (arcs j hj gj).1 (by omega)
  have all : ∀ t, u ≤ t → t < v → OutwardUse b t → t = m ∨ t = r ∨ t = i ∨ t = j := by
    intro t ht htv g
    have lt : neighbourResidue b t < 4 := Nat.mod_lt _ (by decide)
    have c : neighbourResidue b t = neighbourResidue b m ∨ neighbourResidue b t = neighbourResidue b r ∨
        neighbourResidue b t = neighbourResidue b i ∨ neighbourResidue b t = neighbourResidue b j := by omega
    rcases c with c | c | c | c
    · exact Or.inl (inj t m ⟨ht, htv⟩ ⟨m1, m2⟩ g gm c)
    · exact Or.inr (Or.inl (inj t r ⟨ht, htv⟩ ⟨r1, r2⟩ g gr c))
    · exact Or.inr (Or.inr (Or.inl (inj t i ⟨ht, htv⟩ hi g gi c)))
    · exact Or.inr (Or.inr (Or.inr (inj t j ⟨ht, htv⟩ hj g gj c)))
  -- Laps with different residues differ, and so do an outward use and a lap that is not one.
  have ne : ∀ s t, neighbourResidue b s ≠ neighbourResidue b t → s ≠ t := fun s t k c => k (congrArg _ c)
  have off : ∀ s t, OutwardUse b s → ¬ OutwardUse b t → s ≠ t := fun s t g n c => n (c ▸ g)
  have me := off m e gm eN
  have mq := off m q gm qN
  have mi := ne m i (by omega)
  have mj := ne m j (by omega)
  have re := off r e gr eN
  have rq := off r q gr qN
  have ri' := ne r i (by omega)
  have rj' := ne r j (by omega)
  have eq := ne e q (by omega)
  have ei := (off i e gi eN).symm
  have ej := (off j e gj eN).symm
  have qi := (off i q gi qN).symm
  have qj := (off j q gj qN).symm
  have ij' := ne i j (by omega)
  refine ⟨ai, aj, ij, am, ar, by simp [mr, me, mq, mi, mj, re, rq, ri', rj', eq, ei, ej, qi, qj, ij'], ri, rj,
    fun t ht htv => ⟨⟨all t ht htv, ?_⟩, ⟨fun ⟨g, a⟩ => ?_, ?_⟩, ⟨fun ⟨g, a⟩ => ?_, ?_⟩⟩⟩
  · rintro (k | k | k | k) <;> rw [k] <;> assumption
  · rcases all t ht htv g with k | k | k | k
    · exact absurd am (apart m (k ▸ a))
    · exact absurd ar (apart r (k ▸ a))
    · exact Or.inl k
    · exact Or.inr k
  · rintro (k | k) <;> rw [k]
    · exact ⟨gi, ai⟩
    · exact ⟨gj, aj⟩
  · rcases all t ht htv g with k | k | k | k
    · exact Or.inl k
    · exact Or.inr k
    · exact absurd (k ▸ a) (apart i ai)
    · exact absurd (k ▸ a) (apart j aj)
  · rintro (k | k) <;> rw [k]
    · exact ⟨gm, am⟩
    · exact ⟨gr, ar⟩

/-- **The four outward uses.** If v - u = 8V + 8 and s = 1, there are a block b, the four origin doubles m, `mirrorMate u v m`, e and q of
`OneLevelDoubles`, and laps i and j as in `OneLevelOutwardOrder`. These are necessary conditions, and it is not shown that such a pair
u < v exists. -/
theorem eight_equality_one_outward (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1) :
    ∃ b : Rotor, ∃ m e q i j : Nat,
      OneLevelDoubles u v b m e q ∧ OneLevelOutwardOrder u v b m e q i j := by
  obtain ⟨b, m, e, q, ha⟩ := eight_equality_one_doubles u v hu hv huv h heq hs
  obtain ⟨i, j, ho⟩ := eight_equality_outward_order u v hu hv huv h heq hs b m e q ha
  exact ⟨b, m, e, q, i, j, ha, ho⟩

end TurmiteLean.Highways.PlateauBoundary
