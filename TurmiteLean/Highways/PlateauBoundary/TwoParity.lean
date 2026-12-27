import TurmiteLean.Highways.PlateauBoundary.TightSquare

/-!
# Both parities at a tight selected interface

**Setting.** Laps are those of a window [u, v) of the blank LLRR history, in their actual order, and their parity is that of the
lap number t. For an interface (i, z) the side m = `linkSide i z` points from z to i. Put H = (z, 1) and U = (i, 1). They share the
edge f, which is the side m of H and the side opposite to m of U. The *free* sides are the side opposite to m of H and the side m
of U.

**Results.**
* `odd_free_square_south_bound` is local. It has no return-pair hypothesis. Let q be an odd lap at which (z, 0) and (i, 0) pair
  north with their common link. Assume that U uses south at q and not before, that H uses south exactly at q, that H uses its free
  side only on odd laps, and that U uses its free side without south only on odd laps. If the rotors of H and of U at v are those
  at u, the south weight of U is at most 6. The number of laps using a free side is not bounded in the hypotheses.
* `tight_interface_two_parities`: let u < v be odd returns with equal return data and (i, z) a selected interface with |z| ≥ 3 and
  2z - i not large. If the south weight of (z, 0) is twice the level of i and the outward weight of (i - z, 0) is zero, then for
  each parity some lap of that parity crosses row zero at i - z, is not a reflected loop, and visits the origin twice in the
  block `rayBlock (z-i)`.

**Local roles.** At each upper cell the rotor K pairs south with f and north with the free side. The rotor G pairs south with the
free side and north with f. K₀, K₁ and G₀, G₁ are the first and the second symbols of the blocks. A single visit is one unit and a
double visit two units, in the block of the rotor before the lap.

**Route.** A use of an edge on an odd lap needs an odd counter before the lap and leaves it even. So an edge with odd uses only is
used at most once. If H is in G at q, its free side is used only at q. Then H has no unit in K and at most one in G, f is unused,
and the north uses of U are single visits in K on odd laps. There is at most one, and balance bounds the south weight of U by two.
If H is in K at q, the square gives a double of U in G at q. An earlier visit to U would end with an odd north use at K₁, which
contradicts the odd north use at q. After q, H can spend at most one more unit in K and use f at most twice.
The shifted correction for U equals 1 at q and v, so the endpoint terms cancel. The K units at U are at most twice its south
uses in K. This gives at most four K units, five G units and south weight at most 2 + 5 - 1 = 6.

For the second result, an odd lap that uses the link without the south side of (z, 0) exists by the exact charges. If all even
crossings at i - z were reflected loops, there would be no such even lap. The level would be one, the south weight of U would be
seven, and the corner tests would give the hypotheses of the first result.

The outward weight at i - z is used only to turn a crossing there that is not a reflected loop into a double of the origin.

**Scope.** No particular separation, sum of level rises or number of origin doubles is assumed. With c = i - z, the
zero outward weight at (c, 0) is equivalent to level zero at 2c by directional_outward_weight. We do not require zero
outward weight at (-c, 0). The conclusion leaves open whether the even witness visits i or uses the link. No existence claim is made
for returns with equal data or tight interfaces.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## Tallies, weights and one lap at a cell

The declarations in this section up to `adj_horizontal` are copies of the private declarations of these names in
TightSquare.lean. -/

open Classical in
/-- The contribution of the lap at t to a tally. -/
private noncomputable def bit (P : Nat → Prop) (t : Nat) : Nat := if P t then 1 else 0

private theorem tally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + bit P (u+n) := rfl

private theorem bit_one {P : Nat → Prop} {t : Nat} (h : P t) : bit P t = 1 := ite_eq_left h

private theorem bit_zero {P : Nat → Prop} {t : Nat} (h : ¬ P t) : bit P t = 0 := ite_eq_right h

private theorem tally_zero (u : Nat) (P : Nat → Prop) : ∀ n, (∀ t, u ≤ t → t < u + n → ¬ P t) → lapTally u P n = 0
  | 0, _ => rfl
  | n+1, h => by
    rw [tally_step, tally_zero u P n fun t h1 h2 => h t h1 (by omega), bit_zero (h (u+n) (by omega) (by omega))]

private theorem tally_pos (u : Nat) (P : Nat → Prop) (t : Nat) (ht : u ≤ t) (hP : P t) :
    ∀ n, t < u + n → 0 < lapTally u P n
  | 0, h => by omega
  | n+1, h => by
    rw [tally_step]
    by_cases e : t = u + n
    · rw [← e, bit_one hP]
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
        rw [← e, bit_one hP] at h1
        omega
    · by_cases e' : q = u + n
      · have := tally_pos u P p hp hP n (by omega)
        rw [← e', bit_one hQ] at h1
        omega
      · exact tally_unique u P p q hp hq hP hQ n (by omega) (by omega) (by omega)

/-- A half-edge of weight zero is not used on any lap of [u, v). -/
private theorem unused_of_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

/-- Half-edges used on the same laps have the same weight. -/
private theorem weight_congr (u v : Nat) (hle : u ≤ v) (p q : LatticeHalfEdge)
    (h : ∀ t, OnGamma (lapIter t Parity.blank) p ↔ OnGamma (lapIter t Parity.blank) q) :
    edgeWeight u v p = edgeWeight u v q := by
  rw [edgeWeight_eq u v hle, edgeWeight_eq u v hle]
  have e : ∀ n, indSum u p n = indSum u q n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show indSum u p n + ind u n p = indSum u q n + ind u n q
      have a := (ind_one_iff u n p).trans ((h (u+n)).trans (ind_one_iff u n q).symm)
      have b := ind_le_one u n p
      have c := ind_le_one u n q
      omega
  exact e _

/-! ## One lap at a cell -/

/-- The rotor before a lap decides which horizontal side is used as often as south. The other one is used as often as north. The
table is adapted from the private `side_table` in LocalBounds.lean. -/
private theorem lap_profile (u k : Nat) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    (rotorOf (lapIter (u+k) Parity.blank x) = rS (oddColour x) m ∧
      rotorOf (lapIter (u+k) Parity.blank x) ≠ rS (oddColour x) m.opposite ∧
      (tiling (lapIter (u+k) Parity.blank) x).mate Side.south = m ∧
      ind u k ⟨x,m⟩ = ind u k ⟨x,Side.south⟩ ∧ ind u k ⟨x,m.opposite⟩ + ind u k ⟨x,Side.south⟩ = vis u k x) ∨
    (rotorOf (lapIter (u+k) Parity.blank x) = rS (oddColour x) m.opposite ∧
      rotorOf (lapIter (u+k) Parity.blank x) ≠ rS (oddColour x) m ∧
      (tiling (lapIter (u+k) Parity.blank) x).mate Side.south = m.opposite ∧
      ind u k ⟨x,m.opposite⟩ = ind u k ⟨x,Side.south⟩ ∧ ind u k ⟨x,m⟩ + ind u k ⟨x,Side.south⟩ = vis u k x) := by
  have table : ∀ (col : Bool) (r : Rotor) (m : Side), (m = Side.east ∨ m = Side.west) →
      (r = rS col m ∧ r ≠ rS col m.opposite ∧ (Tile.ofRotor col r).mate Side.south = m) ∨
      (r = rS col m.opposite ∧ r ≠ rS col m ∧ (Tile.ofRotor col r).mate Side.south = m.opposite) := by
    intro col r m hm
    rcases hm with rfl | rfl <;> cases col <;> cases r <;> decide
  have hv := ind_opp u k x m
  have hS : ind u k ⟨x,(tiling (lapIter (u+k) Parity.blank) x).mate Side.south⟩ = ind u k ⟨x,Side.south⟩ :=
    gammaIndicator_mate _ x Side.south
  rcases table (oddColour x) (rotorOf (lapIter (u+k) Parity.blank x)) m hm with ⟨r1, r2, s⟩ | ⟨r1, r2, s⟩
  · have s' : (tiling (lapIter (u+k) Parity.blank) x).mate Side.south = m := s
    rw [s'] at hS
    exact Or.inl ⟨r1, r2, s', hS.symm ▸ rfl, by omega⟩
  · have s' : (tiling (lapIter (u+k) Parity.blank) x).mate Side.south = m.opposite := s
    rw [s'] at hS
    exact Or.inr ⟨r1, r2, s', hS.symm ▸ rfl, by omega⟩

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

/-- The units of the two blocks at m differ by at most one if the rotors at the two ends agree. Copied from the private
declaration of this name in LocalBounds.lean. -/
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

/-- The side f joins the two upper cells. -/
private theorem upper_link {i z : Int} {m : Side} (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west)) (t : Nat) :
    OnGamma (lapIter t Parity.blank) ⟨(i,1),m.opposite⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩ := by
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact onGamma_cross (lapIter t Parity.blank) ⟨(z,1),Side.east⟩
  · exact onGamma_cross (lapIter t Parity.blank) ⟨(z,1),Side.west⟩

private theorem adj_horizontal {i z : Int} {m : Side} (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west)) :
    m = Side.east ∨ m = Side.west := hadj.elim (fun e => Or.inl e.2) fun e => Or.inr e.2

/-! ## Counters and lap parity -/

/-- One lap adds its use to the counter. -/
private theorem count_next (u n : Nat) (p : LatticeHalfEdge) : countAt (u+(n+1)) p = countAt (u+n) p + ind u n p :=
  countAt_step (u+n) p

/-- Before a use the counter has the parity of the lap. -/
private theorem count_used (u n : Nat) (p : LatticeHalfEdge) (h : ind u n p = 1) : countAt (u+n) p % 2 = (u+n) % 2 :=
  countAt_mod_two_on_gamma (u+n) p ((ind_one_iff u n p).mp h)

/-- The tally of the uses of p is its weight. Adapted from the private declaration of this name in OddUses.lean. -/
private theorem tally_uses (u : Nat) (p : LatticeHalfEdge) : ∀ n,
    lapTally u (fun t => OnGamma (lapIter t Parity.blank) p) n = indSum u p n
  | 0 => rfl
  | n+1 => by
    have l := ind_le_one u n p
    rw [tally_step, tally_uses u p n]
    show _ = indSum u p n + ind u n p
    by_cases hP : OnGamma (lapIter (u+n) Parity.blank) p
    · rw [bit_one hP, (ind_one_iff u n p).mpr hP]
    · rw [bit_zero hP, (ind_zero_iff u n p).mpr hP]

/-- A half-edge used on odd laps only is used at most once. -/
private theorem odd_uses_le_one (u : Nat) (p : LatticeHalfEdge) : ∀ n,
    (∀ t, u ≤ t → t < u + n → OnGamma (lapIter t Parity.blank) p → t % 2 = 1) → indSum u p n + countAt (u+n) p % 2 ≤ 1
  | 0, _ => by
    show 0 + _ ≤ 1
    omega
  | n+1, h => by
    have ih := odd_uses_le_one u p n fun t h1 h2 => h t h1 (by omega)
    have s := count_next u n p
    have l := ind_le_one u n p
    show indSum u p n + ind u n p + _ ≤ 1
    by_cases e : ind u n p = 1
    · have c := count_used u n p e
      have o := h (u+n) (by omega) (by omega) ((ind_one_iff u n p).mp e)
      omega
    · omega

/-! ## Two potentials

K is the rotor b in both tables. -/

/-- The correction for the units in K. It is 1 away from K₁. At K₁ it is 2 if the north counter is even and 0 if it is odd. -/
private def corr (b : Rotor) (a : Symbol) (c : Nat) : Nat :=
  if rotorOf a = b ∧ parity a = 1 then (if c = 0 then 2 else 0) else 1

private theorem corr_table : ∀ (b : Rotor) (a : Symbol) (c N S : Fin 2), (N.val + S.val = 2 → parity a = 0) →
    (rotorOf a = b → N.val = 1 → S.val = 0 → c.val = 1) →
    (if rotorOf a = b then N.val + S.val else 0) + corr b a c.val ≤
      2 * (if rotorOf a = b then S.val else 0) + corr b (a + increment (N.val + S.val)) ((c.val + N.val) % 2) := by
  intro b
  cases b <;> decide

/-- On one lap the units in K, with the correction, are at most twice the south uses in K, if a north use in K without south
occurs only on odd laps. -/
private theorem corr_lap (u n : Nat) (x : Cell) (b : Rotor)
    (ho : rotorOf (lapIter (u+n) Parity.blank x) = b → ind u n ⟨x,Side.north⟩ = 1 → ind u n ⟨x,Side.south⟩ = 0 →
      (u+n) % 2 = 1) :
    (if rotorOf (lapIter (u+n) Parity.blank x) = b then vis u n x else 0) +
        corr b (lapIter (u+n) Parity.blank x) (countAt (u+n) ⟨x,Side.north⟩ % 2) ≤
      2 * (if rotorOf (lapIter (u+n) Parity.blank x) = b then ind u n ⟨x,Side.south⟩ else 0) +
        corr b (lapIter (u+(n+1)) Parity.blank x) (countAt (u+(n+1)) ⟨x,Side.north⟩ % 2) := by
  have ns := ind_ns u n x
  have l1 := ind_le_one u n ⟨x,Side.north⟩
  have l2 := ind_le_one u n ⟨x,Side.south⟩
  have k := corr_table b (lapIter (u+n) Parity.blank x) ⟨countAt (u+n) ⟨x,Side.north⟩ % 2, Nat.mod_lt _ Nat.two_pos⟩
    ⟨ind u n ⟨x,Side.north⟩, Nat.lt_succ_of_le l1⟩ ⟨ind u n ⟨x,Side.south⟩, Nat.lt_succ_of_le l2⟩
    (fun e => stageH1 Parity.blank blank_blockAligned (u+n) x (ns.symm.trans e))
    (fun e1 e2 e3 => (count_used u n _ e2).trans (ho e1 e2 e3))
  have e : (countAt (u+n) ⟨x,Side.north⟩ % 2 + ind u n ⟨x,Side.north⟩) % 2 = countAt (u+(n+1)) ⟨x,Side.north⟩ % 2 := by
    rw [count_next]
    omega
  rw [symbol_step, ← e, ← ns]
  exact k

/-- A bound for the uses of f that a cell without south uses can still have, given the parity c of the counter of its free side. -/
private def rest (b : Rotor) (a : Symbol) (c : Nat) : Nat :=
  if rotorOf a = b then (if parity a = 1 ∧ c = 1 then 2 else 0) else (if parity a = 0 then 2 else 1)

private theorem rest_le (b : Rotor) (a : Symbol) (c : Nat) : rest b a c ≤ 2 := by
  unfold rest
  split <;> split <;> omega

private theorem rest_table : ∀ (b : Rotor) (a : Symbol) (c N : Fin 2), (rotorOf a = b → N.val = 1 → c.val = 1) →
    (if rotorOf a = b then 0 else N.val) +
      rest b (a + increment N.val) ((c.val + (if rotorOf a = b then N.val else 0)) % 2) ≤ rest b a c.val := by
  intro b
  cases b <;> decide

/-- A lap without a south use at x lowers `rest` by its use of f, if the free side is used on odd laps only. -/
private theorem rest_lap (u n : Nat) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hs : ind u n ⟨x,Side.south⟩ = 0) (ho : ind u n ⟨x,m.opposite⟩ = 1 → (u+n) % 2 = 1) :
    ind u n ⟨x,m⟩ + rest (rS (oddColour x) m) (lapIter (u+(n+1)) Parity.blank x) (countAt (u+(n+1)) ⟨x,m.opposite⟩ % 2) ≤
      rest (rS (oddColour x) m) (lapIter (u+n) Parity.blank x) (countAt (u+n) ⟨x,m.opposite⟩ % 2) := by
  have ns := ind_ns u n x
  have l1 := ind_le_one u n ⟨x,Side.north⟩
  have key : ∀ r : (rotorOf (lapIter (u+n) Parity.blank x) = rS (oddColour x) m → ind u n ⟨x,Side.north⟩ = 1 →
      ind u n ⟨x,m.opposite⟩ = 1), _ := fun r =>
    rest_table (rS (oddColour x) m) (lapIter (u+n) Parity.blank x)
      ⟨countAt (u+n) ⟨x,m.opposite⟩ % 2, Nat.mod_lt _ Nat.two_pos⟩ ⟨ind u n ⟨x,Side.north⟩, Nat.lt_succ_of_le l1⟩
      (fun e1 e2 => (count_used u n _ (r e1 e2)).trans (ho (r e1 e2)))
  have c := count_next u n ⟨x,m.opposite⟩
  have v1 : vis u n x = ind u n ⟨x,Side.north⟩ := by omega
  rw [symbol_step, v1]
  rcases lap_profile u n x m hm with ⟨r, -, -, a, b⟩ | ⟨-, r, -, a, b⟩
  · have k := key fun _ _ => by omega
    rw [ite_eq_left r, ite_eq_left r] at k
    have e : (countAt (u+n) ⟨x,m.opposite⟩ % 2 + ind u n ⟨x,Side.north⟩) % 2 = countAt (u+(n+1)) ⟨x,m.opposite⟩ % 2 := by omega
    have f : ind u n ⟨x,m⟩ = 0 := by omega
    rw [← e, f]
    exact k
  · have k := key fun e _ => absurd e r
    rw [ite_eq_right r, ite_eq_right r] at k
    have e : (countAt (u+n) ⟨x,m.opposite⟩ % 2 + 0) % 2 = countAt (u+(n+1)) ⟨x,m.opposite⟩ % 2 := by omega
    have f : ind u n ⟨x,m⟩ = ind u n ⟨x,Side.north⟩ := by omega
    rw [← e, f]
    exact k

/-! ## The local bound -/

/-- Copied from the private declaration of this name in RowOneTransitions.lean. -/
private theorem side_ne (m : Side) : m ≠ m.opposite := by cases m <;> decide

/-- The case that H pairs south with its free side at q. Adapted from the first part of `tight_square_forces_double` in
TightSquare.lean. -/
private theorem bound_of_free_pair (u v q : Nat) (i z : Int) (m : Side)
    (hl : u ≤ q) (hr : q < v)
    (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west))
    (hU : rotorOf (lapIter v Parity.blank (i,1)) = rotorOf (lapIter u Parity.blank (i,1)))
    (hH : rotorOf (lapIter v Parity.blank (z,1)) = rotorOf (lapIter u Parity.blank (z,1)))
    (hS : ∀ t, u ≤ t → t < v → (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = q))
    (hF : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t % 2 = 1)
    (hG : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(i,1),m⟩ →
      ¬ OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩ → t % 2 = 1)
    (e : (tiling (lapIter q Parity.blank) (z,1)).mate Side.south = m.opposite)
    (hne : rotorOf (lapIter q Parity.blank (z,1)) ≠ rS (oddColour (z,1)) m) :
    edgeWeight u v ⟨(i,1),Side.south⟩ ≤ 2 := by
  have hm := adj_horizontal hadj
  have hle : u ≤ v := by omega
  have gF : OnGamma (lapIter q Parity.blank) ⟨(z,1),m.opposite⟩ := by
    have k := onGamma_mate (lapIter q Parity.blank) (z,1) Side.south
    rw [e] at k
    exact k.mpr ((hS q hl hr).mpr rfl)
  -- the free side of H is used only at q
  have only : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t = q := by
    intro t h1 h2 g
    have b := odd_uses_le_one u ⟨(z,1),m.opposite⟩ (v-u) fun t h1 h2 => hF t h1 (by omega)
    rw [← tally_uses] at b
    exact tally_unique u (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩) t q h1 hl g gF (v-u)
      (by omega) (by omega) (by omega)
  -- H has no visit in K
  have quiet : ∀ t, u ≤ t → t < u + (v-u) → rotorOf (lapIter t Parity.blank (z,1)) = rS (oddColour (z,1)) m →
      visitCount (lapIter t Parity.blank) (z,1) = 0 := by
    intro t h1 h2 hrot
    have htv : t < v := by omega
    have hne' : t ≠ q := fun g => hne (by rw [← g]; exact hrot)
    have a := (ind_zero_iff t 0 ⟨(z,1),Side.south⟩).mpr fun g => hne' ((hS t h1 htv).mp g)
    have b := (ind_zero_iff t 0 ⟨(z,1),m.opposite⟩).mpr fun g => hne' (only t h1 htv g)
    rcases lap_profile t 0 (z,1) m hm with ⟨-, -, -, -, c⟩ | ⟨-, r, -⟩
    · have c : _ = visitCount (lapIter t Parity.blank) (z,1) := c
      omega
    · exact absurd hrot r
  have K0 : blockUnits u v (z,1) (rS (oddColour (z,1)) m) = 0 := by
    unfold blockUnits
    rw [tally_zero u _ (v-u) fun t h1 h2 g => Nat.ne_of_gt g.2 (quiet t h1 h2 g.1),
      tally_zero u _ (v-u) fun t h1 h2 g => by have := (quiet t h1 h2 g.1).symm.trans g.2; omega]
  -- so f is unused
  have free : edgeWeight u v ⟨(z,1),m.opposite⟩ ≠ 0 := fun g => unused_of_zero u v _ g q hl hr gF
  have bH := side_balance u v hle (z,1) m hm hH
  obtain ⟨_, cH, -⟩ := cell_block_counts u v hle (z,1) m hm
  have f0 : edgeWeight u v ⟨(i,1),m.opposite⟩ = 0 := by
    rw [weight_congr u v hle _ _ (upper_link hadj)]
    omega
  -- the north uses of U are odd
  have north : ∀ t, u ≤ t → t < u + (v-u) → OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.north⟩ → t % 2 = 1 := by
    intro t h1 h2 g
    have htv : t < v := by omega
    have a := (ind_zero_iff t 0 ⟨(i,1),m.opposite⟩).mpr (unused_of_zero u v _ f0 t h1 htv)
    have b := (ind_one_iff t 0 ⟨(i,1),Side.north⟩).mpr g
    have ns := ind_ns t 0 (i,1)
    rcases lap_profile t 0 (i,1) m hm with ⟨-, -, -, c, d⟩ | ⟨-, -, -, c, d⟩
    · omega
    · exact hG t h1 htv ((ind_one_iff t 0 ⟨(i,1),m⟩).mp (by omega)) ((ind_zero_iff t 0 ⟨(i,1),Side.south⟩).mp (by omega))
  have n1 := odd_uses_le_one u ⟨(i,1),Side.north⟩ (v-u) north
  rw [← edgeWeight_eq u v hle] at n1
  have bU := side_balance u v hle (i,1) m hm hU
  obtain ⟨C, c1, c2, c3, -⟩ := cell_block_counts u v hle (i,1) m hm
  have w : edgeWeight u v ⟨(i,1),Side.north⟩ + edgeWeight u v ⟨(i,1),Side.south⟩ =
      edgeWeight u v ⟨(i,1),m⟩ + edgeWeight u v ⟨(i,1),m.opposite⟩ := by
    have s := indSum_ns_ew u (i,1) (v-u)
    rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at s
    rcases hm with rfl | rfl
    · exact s
    · exact s.trans (Nat.add_comm _ _)
  omega

/-- A single visit in the block b does not lead to the first symbol of b. -/
private theorem second_table : ∀ (b : Rotor) (a : Symbol), rotorOf a = b → ¬ (rotorOf (a + increment 1) = b ∧
    parity (a + increment 1) = 0) := by
  intro b
  cases b <;> decide

/-- U has no visit before q if it is at G₀ with a north use at q. -/
private theorem unvisited_before (u v q : Nat) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hl : u ≤ q) (hr : q < v) (ho : q % 2 = 1)
    (hbefore : ∀ t, u ≤ t → t < q → ¬ OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩)
    (hG : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨x,m⟩ →
      ¬ OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩ → t % 2 = 1)
    (hrot : rotorOf (lapIter q Parity.blank x) = rS (oddColour x) m)
    (hpar : parity (lapIter q Parity.blank x) = 0)
    (hN : OnGamma (lapIter q Parity.blank) ⟨x,Side.north⟩) :
    ∀ j, j < q - u → vis u j x = 0 := by
  have inv : ∀ n, u + n ≤ q → (∀ j, j < n → vis u j x = 0) ∨
      ¬ (rotorOf (lapIter (u+n) Parity.blank x) = rS (oddColour x) m ∧ parity (lapIter (u+n) Parity.blank x) = 0) ∨
      countAt (u+n) ⟨x,Side.north⟩ % 2 = 0 := by
    intro n
    induction n with
    | zero => exact fun _ => Or.inl fun j hj => absurd hj (Nat.not_lt_zero j)
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      have s0 : ind u n ⟨x,Side.south⟩ = 0 := (ind_zero_iff u n _).mpr (hbefore _ (by omega) (by omega))
      have ns := ind_ns u n x
      have l := ind_le_one u n ⟨x,Side.north⟩
      have c := count_next u n ⟨x,Side.north⟩
      by_cases hv : vis u n x = 0
      · rw [symbol_step, hv, add_increment_zero]
        rcases ih with g | g | g
        · refine Or.inl fun j hj => ?_
          by_cases e : j = n
          · rw [e]; exact hv
          · exact g j (by omega)
        · exact Or.inr (Or.inl g)
        · exact Or.inr (Or.inr (by omega))
      · have one : vis u n x = 1 := by omega
        rcases lap_profile u n x m hm with ⟨r, -⟩ | ⟨-, -, -, a, b⟩
        · rw [symbol_step, one]
          exact Or.inr (Or.inl (second_table _ _ r))
        · have odd := hG (u+n) (by omega) (by omega) ((ind_one_iff u n ⟨x,m⟩).mp (by omega)) ((ind_zero_iff u n _).mp s0)
          have k := count_used u n ⟨x,Side.north⟩ (by omega)
          exact Or.inr (Or.inr (by omega))
  have k := inv (q-u) (by omega)
  rw [Nat.add_sub_cancel' hl] at k
  rcases k with g | g | g
  · exact g
  · exact absurd ⟨hrot, hpar⟩ g
  · have := countAt_mod_two_on_gamma q _ hN
    omega

/-- The case that U has its first visit at q, a double in G. The window starts at q. -/
private theorem bound_from_double (v q : Nat) (i z : Int) (m : Side) (hr : q < v)
    (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west))
    (hU : rotorOf (lapIter v Parity.blank (i,1)) = rotorOf (lapIter q Parity.blank (i,1)))
    (hrot : rotorOf (lapIter q Parity.blank (i,1)) ≠ rS (oddColour (i,1)) m.opposite)
    (hd : visitCount (lapIter q Parity.blank) (i,1) = 2)
    (hS : ∀ t, q < t → t < v → ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩)
    (hF : ∀ t, q ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t % 2 = 1)
    (hG : ∀ t, q ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(i,1),m⟩ →
      ¬ OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩ → t % 2 = 1) :
    edgeWeight q v ⟨(i,1),Side.south⟩ ≤ 6 := by
  have hm := adj_horizontal hadj
  have hle : q ≤ v := by omega
  let P : Nat → Prop := fun t => rotorOf (lapIter t Parity.blank (i,1)) = rS (oddColour (i,1)) m.opposite ∧
    OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩
  have corr_G : ∀ (a : Symbol) (c : Nat), rotorOf a ≠ rS (oddColour (i,1)) m.opposite →
      corr (rS (oddColour (i,1)) m.opposite) a c = 1 := fun a c g => ite_eq_right fun k => g k.1
  -- the units in K, the south uses, and the south uses in K
  have count : ∀ n, q + n ≤ v →
      lapTally q (blockVisit (i,1) (rS (oddColour (i,1)) m.opposite)) n +
          lapTally q (blockDouble (i,1) (rS (oddColour (i,1)) m.opposite)) n + 1 ≤
        2 * lapTally q P n + corr (rS (oddColour (i,1)) m.opposite) (lapIter (q+n) Parity.blank (i,1))
          (countAt (q+n) ⟨(i,1),Side.north⟩ % 2) ∧
      indSum q ⟨(i,1),Side.south⟩ n + min n 1 ≤
        lapTally q (blockVisit (i,1) (rS (oddColour (i,1)) m)) n +
          lapTally q (blockDouble (i,1) (rS (oddColour (i,1)) m)) n + lapTally q P n ∧
      (n = 0 → lapTally q P n = 0) ∧
      (0 < n → lapTally q P n + rest (rS (oddColour (z,1)) m) (lapIter (q+n) Parity.blank (z,1))
        (countAt (q+n) ⟨(z,1),m.opposite⟩ % 2) ≤ 2) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨?_, Nat.le_refl _, fun _ => rfl, fun g => absurd g (Nat.lt_irrefl 0)⟩
      rw [corr_G (lapIter (q+0) Parity.blank (i,1)) _ hrot]
      exact Nat.le_refl _
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      have h0 : q ≤ q + n := by omega
      have h0' : q + n < v := by omega
      have hc := corr_lap q n (i,1) (rS (oddColour (i,1)) m.opposite) (by
        intro r e1 e2
        have ns := ind_ns q n (i,1)
        rcases lap_profile q n (i,1) m hm with ⟨-, r', -⟩ | ⟨-, -, -, a, b⟩
        · exact absurd r r'
        · exact hG _ h0 h0' ((ind_one_iff q n ⟨(i,1),m⟩).mp (by omega)) ((ind_zero_iff q n _).mp e2))
      have uK := lap_units q n (i,1) (rS (oddColour (i,1)) m.opposite)
      have uG := lap_units q n (i,1) (rS (oddColour (i,1)) m)
      have s : indSum q ⟨(i,1),Side.south⟩ (n+1) = indSum q ⟨(i,1),Side.south⟩ n + ind q n ⟨(i,1),Side.south⟩ := rfl
      have hs1 := ind_le_one q n ⟨(i,1),Side.south⟩
      have cap := rest_le (rS (oddColour (z,1)) m) (lapIter (q+(n+1)) Parity.blank (z,1))
        (countAt (q+(n+1)) ⟨(z,1),m.opposite⟩ % 2)
      -- after q the lap at H
      have stepH : 0 < n → ind q n ⟨(z,1),m⟩ +
          rest (rS (oddColour (z,1)) m) (lapIter (q+(n+1)) Parity.blank (z,1)) (countAt (q+(n+1)) ⟨(z,1),m.opposite⟩ % 2) ≤
            rest (rS (oddColour (z,1)) m) (lapIter (q+n) Parity.blank (z,1)) (countAt (q+n) ⟨(z,1),m.opposite⟩ % 2) :=
        fun g => rest_lap q n (z,1) m hm ((ind_zero_iff q n _).mpr (hS _ (by omega) h0'))
          fun e => hF _ h0 h0' ((ind_one_iff q n _).mp e)
      have link : ind q n ⟨(i,1),m.opposite⟩ = 1 → ind q n ⟨(z,1),m⟩ = 1 := fun k =>
        (ind_one_iff q n _).mpr ((upper_link hadj _).mp ((ind_one_iff q n _).mp k))
      have first : n = 0 → vis q n (i,1) = 2 := fun g => by rw [g]; exact hd
      have first' : n = 0 → rotorOf (lapIter (q+n) Parity.blank (i,1)) ≠ rS (oddColour (i,1)) m.opposite := fun g => by
        rw [g]; exact hrot
      simp only [tally_step, s]
      rcases lap_profile q n (i,1) m hm with ⟨r1, r2, -, c, d⟩ | ⟨r1, r2, -, c, d⟩
      · have k1 := uK.2 r2
        have k2 := uG.1 r1
        have k3 : bit P (q+n) = 0 := bit_zero fun g => r2 g.1
        rw [ite_eq_right r2, ite_eq_right r2] at hc
        clear uK uG
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      · have k1 := uK.1 r1
        have k2 := uG.2 r2
        have k3 : bit P (q+n) = ind q n ⟨(i,1),Side.south⟩ := by
          by_cases g : OnGamma (lapIter (q+n) Parity.blank) ⟨(i,1),Side.south⟩
          · rw [bit_one ⟨r1, g⟩, (ind_one_iff q n _).mpr g]
          · rw [bit_zero fun k => g k.2, (ind_zero_iff q n _).mpr g]
        have pos : 0 < n := Nat.pos_of_ne_zero fun g => first' g r1
        rw [ite_eq_left r1, ite_eq_left r1] at hc
        clear uK uG
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨h1, h2, -, h4⟩ := count (v-q) (by omega)
  have h4 := h4 (by omega)
  rw [Nat.add_sub_cancel' hle, corr_G _ _ (by rw [hU]; exact hrot)] at h1
  have b := (side_balance q v hle (i,1) m hm hU).1
  unfold blockUnits at b
  rw [edgeWeight_eq q v hle]
  omega

/-- **The south bound with odd free uses.** Let q be an odd lap of [u, v) at which the lower tiles pair north with the link. Let
H = (z, 1) use south exactly at q and let U = (i, 1) use south at q and not before. If H uses its free side only on odd laps, U uses
its free side without south only on odd laps, and the rotors of H and U at v are those at u, then the south weight of U is at most
6. No return data are assumed. -/
theorem odd_free_square_south_bound (u v q : Nat) (i z : Int) (m : Side)
    (hl : u ≤ q) (hr : q < v) (ho : q % 2 = 1)
    (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west))
    (hU : rotorOf (lapIter v Parity.blank (i,1)) = rotorOf (lapIter u Parity.blank (i,1)))
    (hH : rotorOf (lapIter v Parity.blank (z,1)) = rotorOf (lapIter u Parity.blank (z,1)))
    (hZ : (tiling (lapIter q Parity.blank) (z,0)).mate Side.north = m)
    (hI : (tiling (lapIter q Parity.blank) (i,0)).mate Side.north = m.opposite)
    (hq : OnGamma (lapIter q Parity.blank) ⟨(i,1),Side.south⟩)
    (hbefore : ∀ t, u ≤ t → t < q → ¬ OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩)
    (hS : ∀ t, u ≤ t → t < v → (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = q))
    (hF : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t % 2 = 1)
    (hG : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(i,1),m⟩ →
      ¬ OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩ → t % 2 = 1) :
    edgeWeight u v ⟨(i,1),Side.south⟩ ≤ 6 := by
  have hm := adj_horizontal hadj
  rcases lap_profile q 0 (z,1) m hm with ⟨-, -, e, -⟩ | ⟨-, hne, e, -⟩
  · -- H is in K at q, and the square gives the double of U
    obtain ⟨d1, d2⟩ := upper_square_double q z i m hadj hZ hI e ((hS q hl hr).mpr rfl) hq
    obtain ⟨r1, r2⟩ : rotorOf (lapIter q Parity.blank (i,1)) = rS (oddColour (i,1)) m ∧
        rotorOf (lapIter q Parity.blank (i,1)) ≠ rS (oddColour (i,1)) m.opposite := by
      rcases lap_profile q 0 (i,1) m hm with ⟨r1, r2, -⟩ | ⟨-, -, e', -⟩
      · exact ⟨r1, r2⟩
      · exact absurd (d1.symm.trans e') (side_ne m)
    have hN : OnGamma (lapIter q Parity.blank) ⟨(i,1),Side.north⟩ := by
      have ns : _ = visitCount (lapIter q Parity.blank) (i,1) := ind_ns q 0 (i,1)
      have l := ind_le_one q 0 ⟨(i,1),Side.south⟩
      have l' := ind_le_one q 0 ⟨(i,1),Side.north⟩
      exact (ind_one_iff q 0 ⟨(i,1),Side.north⟩).mp (by omega)
    have quiet := unvisited_before u v q (i,1) m hm hl hr ho hbefore hG r1
      (stageH1 Parity.blank blank_blockAligned q (i,1) d2) hN
    have same := symbol_const u (i,1) (q-u) quiet
    rw [Nat.add_sub_cancel' hl] at same
    have late := bound_from_double v q i z m hr hadj (by rw [hU, same]) r2 d2
      (fun t h1 h2 g => by have := (hS t (by omega) h2).mp g; omega) (fun t h1 => hF t (by omega)) fun t h1 => hG t (by omega)
    have early : edgeWeight u q ⟨(i,1),Side.south⟩ = 0 := by
      rw [edgeWeight_eq u q hl]
      exact indSum_zero u _ (q-u) fun k hk => (ind_zero_iff u k _).mpr (hbefore _ (by omega) (by omega))
    have a := countAt_mono hl ⟨(i,1),Side.south⟩
    have b := countAt_mono (Nat.le_of_lt hr) ⟨(i,1),Side.south⟩
    unfold edgeWeight at early late ⊢
    omega
  · have := bound_of_free_pair u v q i z m hl hr hadj hU hH hS hF hG e hne
    omega

/-! ## The free sides

The declarations in this section are copies of the private declarations of these names in TightSquare.lean. -/

private theorem upper_south (t : Nat) (x : Int) :
    OnGamma (lapIter t Parity.blank) ⟨(x,1),Side.south⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(x,0),Side.north⟩ :=
  (onGamma_cross (lapIter t Parity.blank) ⟨(x,1),Side.south⟩).symm

/-- A nonzero even column i without a north use has no horizontal use. A south use at z comes with a horizontal use. -/
private theorem lower_facts (t : Nat) (i z : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ →
      ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩ ∧ ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.east⟩ ∨ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.west⟩) := by
  have s := even_south_zero t 0 i hi hne
  have a := ind_ns t 0 (i,0)
  have b := ind_ew t 0 (i,0)
  have c := ind_ns t 0 (z,0)
  have d := ind_ew t 0 (z,0)
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have k := (ind_zero_iff t 0 ⟨(i,0),Side.north⟩).mpr g
    exact ⟨(ind_zero_iff t 0 ⟨(i,0),Side.east⟩).mp (by omega), (ind_zero_iff t 0 ⟨(i,0),Side.west⟩).mp (by omega)⟩
  · have k := (ind_one_iff t 0 ⟨(z,0),Side.south⟩).mpr g
    have l := ind_le_one t 0 ⟨(z,0),Side.east⟩
    by_cases e : ind t 0 ⟨(z,0),Side.east⟩ = 1
    · exact Or.inl ((ind_one_iff t 0 ⟨(z,0),Side.east⟩).mp e)
    · have l' := ind_le_one t 0 ⟨(z,0),Side.west⟩
      exact Or.inr ((ind_one_iff t 0 ⟨(z,0),Side.west⟩).mp (by omega))

/-- The free sides for i = z + 1 on a lap whose crossing passes the corner test at z - 1, and at i unless it is z. -/
private theorem free_east (t : Nat) (a z : Int) (ha : a % 2 = 1)
    (hc : ∀ k : Int, OnGamma (lapIter t Parity.blank) (axisHalfEdge k) ↔ k = 0 ∨ k = a)
    (hz : z % 2 = 1) (h1 : z - 1 ≠ 0) (h2 : z + 1 ≠ 0) (e1 : EastOK a (z-1)) (e2 : EastOK a (z+1) ∨ a = z)
    (hb : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.west⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.west⟩ ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z+1,1),Side.east⟩ → OnGamma (lapIter t Parity.blank) ⟨(z+1,1),Side.south⟩) := by
  refine ⟨fun g => ?_, fun g => Classical.byContradiction fun hs => ?_⟩
  · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z-1) (by omega) h1).2 e1
      (fun k => hb ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.west⟩).mp k))
      ((onGamma_cross (lapIter t Parity.blank) ⟨(z,1),Side.west⟩).mpr g)
  · have f := lower_facts t (z+1) z (by omega) h2
    obtain ⟨nE, nW⟩ := f.1 fun k => hs ((upper_south t (z+1)).mpr k)
    rcases e2 with e | e
    · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z+1) (by omega) h2).2 e nE g
    · rcases f.2 ((hc z).mpr (Or.inr e.symm)) with k | k
      · exact nW ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.east⟩).mpr k)
      · exact hb k

/-- The free sides for i = z - 1. -/
private theorem free_west (t : Nat) (a z : Int) (ha : a % 2 = 1)
    (hc : ∀ k : Int, OnGamma (lapIter t Parity.blank) (axisHalfEdge k) ↔ k = 0 ∨ k = a)
    (hz : z % 2 = 1) (h1 : z + 1 ≠ 0) (h2 : z - 1 ≠ 0) (e1 : WestOK a (z+1)) (e2 : WestOK a (z-1) ∨ a = z)
    (hb : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.east⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.east⟩ ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z-1,1),Side.west⟩ → OnGamma (lapIter t Parity.blank) ⟨(z-1,1),Side.south⟩) := by
  refine ⟨fun g => ?_, fun g => Classical.byContradiction fun hs => ?_⟩
  · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z+1) (by omega) h1).1 e1
      (fun k => hb ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.east⟩).mp k))
      ((onGamma_cross (lapIter t Parity.blank) ⟨(z,1),Side.east⟩).mpr g)
  · have f := lower_facts t (z-1) z (by omega) h2
    obtain ⟨nE, nW⟩ := f.1 fun k => hs ((upper_south t (z-1)).mpr k)
    rcases e2 with e | e
    · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z-1) (by omega) h2).1 e nW g
    · rcases f.2 ((hc z).mpr (Or.inr e.symm)) with k | k
      · exact hb k
      · exact nE ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.west⟩).mpr k)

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

/-- A lap crossing at 1 without the outward side of (1, 0) is a reflected loop or visits the origin twice in the block `left`. -/
private theorem east_loop_or_double (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩) : EastLoopAt t ∨ blockDouble (0,0) .left t := by
  have m := onGamma_mate (lapIter t Parity.blank) (1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.east⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
    onGamma_cross (lapIter t Parity.blank) ⟨(1,0),Side.west⟩
  rcases horizontal_table (tiling (lapIter t Parity.blank) (1,0)) with ⟨-, e2⟩ | ⟨e1, e2⟩
  · rw [e2] at m
    exact absurd (m.mpr hs) hw
  · rw [e2] at m
    have hE := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨r, r'⟩ | ⟨-, r⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.west := r'
      rw [r2] at o
      have hW := o.mpr (onGamma_axis _)
      refine Or.inr ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
    · exact Or.inl ⟨r, e1⟩

/-- A lap crossing at -1 without the outward side of (-1, 0) is a reflected loop or visits the origin twice in the block
`right`. -/
private theorem west_loop_or_double (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩) : WestLoopAt t ∨ blockDouble (0,0) .right t := by
  have m := onGamma_mate (lapIter t Parity.blank) (-1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.west⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
    (onGamma_cross (lapIter t Parity.blank) ⟨(0,0),Side.west⟩).symm
  rcases horizontal_table (tiling (lapIter t Parity.blank) (-1,0)) with ⟨e1, e2⟩ | ⟨-, e2⟩
  · rw [e2] at m
    have hW := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨-, r⟩ | ⟨r, r'⟩
    · exact Or.inl ⟨r, e1⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.east := r'
      rw [r2] at o
      have hE := o.mpr (onGamma_axis _)
      refine Or.inr ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
  · rw [e2] at m
    exact absurd (m.mpr hs) hw

private theorem ray_sign {k i : Int} (h : rayBlock k = rayBlock i) (hk : k ≠ 0) (hi : i ≠ 0) : k < 0 ↔ i < 0 := by
  by_cases a : k < 0 <;> by_cases b : i < 0
  · exact ⟨fun _ => b, fun _ => a⟩
  · rw [rayBlock_neg a, rayBlock_pos (by omega)] at h
    cases h
  · rw [rayBlock_pos (by omega), rayBlock_neg b] at h
    cases h
  · exact ⟨fun g => absurd g a, fun g => absurd g b⟩

/-- The corner tests at a selected interface. A crossing other than i - z passes the test at 2z - i, and at i unless it is z. Near
and outer ends are both covered, with large columns on one ray or on both. -/
private theorem selected_corner_tests (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hsel : SelectedInterface u v i z) (hfar : z ≤ -3 ∨ 3 ≤ z)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (a : Int) (ha : a % 2 = 1)
    (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) :
    (z = i-1 → a ≠ 1 → EastOK a (z-1) ∧ (EastOK a i ∨ a = z)) ∧
    (z = i+1 → a ≠ -1 → WestOK a (z+1) ∧ (WestOK a i ∨ a = z)) := by
  have adj := fun g => active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨g, hc⟩
  unfold EastOK WestOK
  rcases hsel with ⟨hl, hside⟩ | ⟨⟨hl, hside⟩, hone⟩
  · have hi := hl.2.1
    rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · refine ⟨fun e' => by omega, fun _ hne => ?_⟩
      have key : 0 < a ∨ a ≤ z := by
        by_cases f : a ≤ -3
        · rcases adj (Or.inl f) with l | l
          · have := hm _ l (by omega); omega
          · have := hm _ l (by omega); omega
        · omega
      omega
    · refine ⟨fun _ hne => ?_, fun e' => by omega⟩
      have key : a < 0 ∨ z ≤ a := by
        by_cases f : 3 ≤ a
        · rcases adj (Or.inr f) with l | l
          · have := hm _ l (by omega); omega
          · have := hm _ l (by omega); omega
        · omega
      omega
  · have hi := hl.2.1
    have sign := fun k (l : LargeColumn u v k) => ray_sign (hone k l) l.1 hl.1
    rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · refine ⟨fun _ hne => ?_, fun e' => by omega⟩
      have key : a < 0 ∧ z ≤ a := by
        by_cases f : a ≤ -3 ∨ 3 ≤ a
        · rcases adj f with l | l
          · have := hm _ l; have := sign _ l; omega
          · have := hm _ l; have := sign _ l; omega
        · omega
      omega
    · refine ⟨fun e' => by omega, fun _ hne => ?_⟩
      have key : 0 < a ∧ a ≤ z := by
        by_cases f : a ≤ -3 ∨ 3 ≤ a
        · rcases adj f with l | l
          · have := hm _ l; have := sign _ l; omega
          · have := hm _ l; have := sign _ l; omega
        · omega
      omega

/-! ## The weights and the first visit in row zero

The next declarations up to `tile_const` are copies of the private declarations of these names in
TightInterface.lean, with a small change in `tally_witness`. -/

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

/-- The vertical and the horizontal weights of a cell have the same sum. -/
private theorem weights_ns_ew (u v : Nat) (hle : u ≤ v) (x : Cell) :
    edgeWeight u v ⟨x,Side.north⟩ + edgeWeight u v ⟨x,Side.south⟩ =
      edgeWeight u v ⟨x,Side.east⟩ + edgeWeight u v ⟨x,Side.west⟩ := by
  have e := indSum_ns_ew u x (v-u)
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at e
  exact e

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

private theorem tally_witness (u : Nat) (P : Nat → Prop) :
    ∀ n, 0 < lapTally u P n → ∃ t, u ≤ t ∧ t < u + n ∧ P t
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n+1, h => by
    by_cases hP : P (u+n)
    · exact ⟨u+n, by omega, by omega, hP⟩
    · rw [tally_step, bit_zero hP] at h
      obtain ⟨t, h1, h2, h3⟩ := tally_witness u P n h
      exact ⟨t, h1, by omega, h3⟩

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

/-- At a selected interface i is large and z is adjacent to it. -/
private theorem selected_geometry {u v : Nat} {i z : Int} (hsel : SelectedInterface u v i z) :
    LargeColumn u v i ∧ (z = i-1 ∨ z = i+1) := by
  rcases hsel with ⟨hl, hside⟩ | ⟨⟨hl, hside⟩, -⟩
  · exact ⟨hl, by omega⟩
  · exact ⟨hl, by omega⟩

/-- The link joins (z, 0) and (i, 0). -/
private theorem lower_link {i z : Int} (hz : z = i-1 ∨ z = i+1) (t : Nat) :
    OnGamma (lapIter t Parity.blank) ⟨(i,0),(linkSide i z).opposite⟩ ↔
      OnGamma (lapIter t Parity.blank) ⟨(z,0),linkSide i z⟩ := by
  have x := onGamma_cross (lapIter t Parity.blank) ⟨(z,0),linkSide i z⟩
  have e : cross ⟨(z,0),linkSide i z⟩ = ⟨(i,0),(linkSide i z).opposite⟩ := by
    rcases link_cases i z hz with ⟨-, r, c⟩ | ⟨-, r, c⟩
    · rw [c, r]; rfl
    · rw [c, r]; rfl
  rw [e] at x
  exact x

section Interface
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (i z : Int) (hsel : SelectedInterface u v i z) (hfar : z ≤ -3 ∨ 3 ≤ z)
include hu hv huv h hsel hfar

/-- A lap that uses the link without south at z crosses at i - z, visits i, and is not a reflected loop. -/
private theorem link_alone_crossing (t : Nat) (ht : u ≤ t) (htv : t < v) (hla : linkAlone i z t) :
    OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) ∧ ¬ (WestLoopAt t ∨ EastLoopAt t) := by
  obtain ⟨a, ha, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have hc := (hiff a).mpr (Or.inr rfl)
  have key : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ ∧ a = i - z := by
    rcases hsel with hn | ⟨ho, hone⟩
    · have hside := hn.2
      have hi := hn.1.2.1
      obtain ⟨hN, hs⟩ := (near_link_iff u v hu hv huv h i z hn (by omega) t ht htv a ha hc).mp hla
      exact ⟨hN, by omega⟩
    · obtain ⟨hN, hs⟩ := (outer_link_iff u v hu hv huv h i z ho t ht htv a ha hc).mp hla
      refine ⟨hN, ?_⟩
      have sign := fun k (l : LargeColumn u v k) => ray_sign (hone k l) l.1 ho.1.1
      have hside := ho.2
      have near : ¬ (a ≤ -3 ∨ 3 ≤ a) := fun g => by
        rcases active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨g, hc⟩ with l | l
        · have := sign _ l; omega
        · have := sign _ l; omega
      omega
  refine ⟨key.2 ▸ hc, fun g => ?_⟩
  exact (visitCount_zero_iff _ _).mp (reflected_loop_above_zero t g (i,1) (Int.le_refl 1)) _ ((upper_south t i).mpr key.1)

omit hu hv huv h hfar in
/-- If the outward weight at i - z is zero, a crossing there is a reflected loop or a double of the origin in the block
`rayBlock (z-i)`. -/
private theorem crossing_loop_or_double (hout : edgeWeight u v ⟨(i-z,0),linkSide i z⟩ = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z))) :
    (WestLoopAt t ∨ EastLoopAt t) ∨ blockDouble (0,0) (rayBlock (z-i)) t := by
  have out := unused_of_zero u v _ hout t ht htv
  rcases link_cases i z (selected_geometry hsel).2 with ⟨e, r, -⟩ | ⟨e, r, -⟩
  · rw [r, show i - z = 1 by omega] at out
    rw [show i - z = 1 by omega] at hc
    rw [show z - i = -1 by omega]
    exact (east_loop_or_double t hc out).imp_left Or.inr
  · rw [r, show i - z = -1 by omega] at out
    rw [show i - z = -1 by omega] at hc
    rw [show z - i = 1 by omega]
    exact (west_loop_or_double t hc out).imp_left Or.inl

/-- If a lap crossing at i - z is a reflected loop and the side of (z, 0) away from i is unused, then H does not use its free
side, and U uses its free side only together with south. -/
private theorem free_sides_of_loop (t : Nat) (ht : u ≤ t) (htv : t < v)
    (away : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),(linkSide i z).opposite⟩)
    (hloop : OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) → WestLoopAt t ∨ EastLoopAt t) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),(linkSide i z).opposite⟩ ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i,1),linkSide i z⟩ → OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩) := by
  obtain ⟨hl, hz⟩ := selected_geometry hsel
  have hi := hl.2.1
  have hi0 := hl.1
  obtain ⟨a, hodd, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have hca := (hc a).mpr (Or.inr rfl)
  by_cases ha : a = i - z
  · have g := hloop (ha ▸ hca)
    exact ⟨(visitCount_zero_iff _ _).mp (reflected_loop_above_zero t g (z,1) (Int.le_refl 1)) _,
      fun k => absurd k ((visitCount_zero_iff _ _).mp (reflected_loop_above_zero t g (i,1) (Int.le_refl 1)) _)⟩
  have tests := selected_corner_tests u v hu hv huv h i z hsel hfar t ht htv a hodd hca
  rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
  · obtain ⟨e1, e2⟩ := tests.1 e (by omega)
    obtain rfl : i = z+1 := by omega
    rw [r] at away ⊢
    exact free_east t a z hodd hc (by omega) (by omega) (by omega) e1 e2 away
  · obtain ⟨e1, e2⟩ := tests.2 e (by omega)
    obtain rfl : i = z-1 := by omega
    rw [r] at away ⊢
    exact free_west t a z hodd hc (by omega) (by omega) (by omega) e1 e2 away

/-- **The lower row.** At a tight interface without even link laps the level is one. The weights below follow, and exactly one lap
uses the link without south at z. It is odd. Adapted from `six_tight_interface_visits` in TightInterface.lean, without its use of
the separation. -/
private theorem no_even_links_weights (hsmall : ¬ LargeColumn u v (2*z-i))
    (ht : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i) (h0 : evenLinks u v i z = 0) :
    linkCount u v i z = 1 ∧ oddLinks u v i z = 1 ∧
    edgeWeight u v ⟨(i,0),Side.north⟩ = 7 ∧ edgeWeight u v ⟨(i,0),Side.south⟩ = 0 ∧
    edgeWeight u v ⟨(i,0),(linkSide i z).opposite⟩ = 3 ∧
    edgeWeight u v ⟨(z,0),linkSide i z⟩ = 3 ∧ edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ = 0 := by
  have hle := Nat.le_of_lt huv
  obtain ⟨hl, hz⟩ := selected_geometry hsel
  obtain ⟨c1, c2, c3⟩ := interface_exact_charges u v hu hv huv h i z hl hz hfar hsmall ht
  have hN := hl.2.2
  have bal := even_side_balance u v huv h i hl.2.1 hl.1
  have res := north_weight_mod_eight u v hu hv huv h i hl.2.1 hl.1
  have level : columnLevel u v i = (edgeWeight u v ⟨(i,0),Side.north⟩ + 1) / 8 := rfl
  have sumI := weights_ns_ew u v hle (i,0)
  have hm := linkSide_horizontal i z
  have B1 := away_weight_le_one u v hu hv huv h i z hl.2.1 hz hfar hsmall
  have S : edgeWeight u v ⟨(z,0),Side.south⟩ = 2 * columnLevel u v i := ht
  obtain ⟨C, k1, k2, -⟩ := cell_block_counts u v hle (z,0) (linkSide i z) hm
  have b := side_balance u v hle (z,0) (linkSide i z) hm (h.2.1 (z,0))
  have link : edgeWeight u v ⟨(i,0),(linkSide i z).opposite⟩ = edgeWeight u v ⟨(z,0),linkSide i z⟩ :=
    weight_congr u v hle _ _ (lower_link hz)
  have sides : edgeWeight u v ⟨(i,0),(linkSide i z).opposite⟩ = edgeWeight u v ⟨(i,0),Side.west⟩ ∨
      edgeWeight u v ⟨(i,0),(linkSide i z).opposite⟩ = edgeWeight u v ⟨(i,0),Side.east⟩ := by
    rcases hm with r | r <;> rw [r]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have J1 : columnLevel u v i = 1 := by
    clear k1 k2 b
    omega
  have A3 : edgeWeight u v ⟨(z,0),linkSide i z⟩ = 3 := by omega
  have B0 : edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ = 0 := by omega
  clear k1 k2 b
  refine ⟨?_, ?_, ?_, ?_, ?_, A3, B0⟩ <;> omega

/-- **The first visit.** At a tight interface without even link laps the only link lap q is odd. It uses north at both ends, which
pair north with the link, and i has no visit before q. Adapted from `six_tight_interface_first_lap` in TightInterface.lean. -/
private theorem no_even_links_first_lap (hsmall : ¬ LargeColumn u v (2*z-i))
    (ht : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i) (h0 : evenLinks u v i z = 0) :
    ∃ q : Nat, u ≤ q ∧ q < v ∧ q % 2 = 1 ∧
      (∀ t, u ≤ t → t < q → visitCount (lapIter t Parity.blank) (i,0) = 0) ∧
      (∀ t, u ≤ t → t < v → linkAlone i z t → t = q) ∧
      OnGamma (lapIter q Parity.blank) ⟨(i,0),Side.north⟩ ∧ OnGamma (lapIter q Parity.blank) ⟨(z,0),Side.north⟩ ∧
      (tiling (lapIter q Parity.blank) (i,0)).mate Side.north = (linkSide i z).opposite ∧
      (tiling (lapIter q Parity.blank) (z,0)).mate Side.north = linkSide i z := by
  obtain ⟨L1, O1, -, SI, AI, AZ, BZ⟩ := no_even_links_weights u v hu hv huv h i z hsel hfar hsmall ht h0
  have hz := (selected_geometry hsel).2
  have hm := linkSide_horizontal i z
  have hm' : (linkSide i z).opposite = Side.east ∨ (linkSide i z).opposite = Side.west := by
    rcases hm with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl rfl
  have link := lower_link hz
  have visI := fun t (h1 : u ≤ t) (h2 : t < v) => visits_of_unused t (i,0) Side.north (unused_of_zero u v _ SI t h1 h2)
  have visZ := fun t (h1 : u ≤ t) (h2 : t < v) => visits_of_unused t (z,0) (linkSide i z) (unused_of_zero u v _ BZ t h1 h2)
  obtain ⟨w, w1, w2, w3, w4⟩ := tally_witness u (fun t => t % 2 = 1 ∧ linkAlone i z t) (v-u) (Nat.lt_of_lt_of_eq Nat.one_pos O1.symm)
  have wv : w < v := by omega
  obtain ⟨k, k1, k2, k3⟩ := exists_first
    (fun k => 0 < visitCount (lapIter (u+k) Parity.blank) (i,0) ∨ 0 < visitCount (lapIter (u+k) Parity.blank) (z,0))
    (w-u) ⟨w-u, Nat.le_refl _, by
      rw [Nat.add_sub_cancel' w1]
      exact Or.inr ((visZ w w1 wv).2.mpr w4.1)⟩
  have before : ∀ j, j < k → visitCount (lapIter (u+j) Parity.blank) (i,0) = 0 ∧
      visitCount (lapIter (u+j) Parity.blank) (z,0) = 0 := by
    intro j hj
    have := k3 j hj
    omega
  have qu : u ≤ u + k := by omega
  have qv : u + k < v := by omega
  obtain ⟨pI, pI'⟩ := odd_side_north u v hu hv huv h i (linkSide i z).opposite hm' (congrArg (· % 2) AI)
  obtain ⟨pZ, pZ'⟩ := odd_side_north u v hu hv huv h z (linkSide i z) hm (congrArg (· % 2) AZ)
  rw [← tile_const u k (i,0) fun j hj => (before j hj).1] at pI pI'
  rw [← tile_const u k (z,0) fun j hj => (before j hj).2] at pZ pZ'
  have nI := onGamma_mate (lapIter (u+k) Parity.blank) (i,0) (linkSide i z).opposite
  have nZ := onGamma_mate (lapIter (u+k) Parity.blank) (z,0) (linkSide i z)
  rw [pI] at nI
  rw [pZ] at nZ
  have used : OnGamma (lapIter (u+k) Parity.blank) ⟨(z,0),linkSide i z⟩ := by
    rcases k2 with g | g
    · exact (link _).mp (nI.mp ((visI _ qu qv).2.mp g))
    · exact (visZ _ qu qv).2.mp g
  have hNI := nI.mpr ((link _).mpr used)
  have hNZ := nZ.mpr used
  have alone : linkAlone i z (u+k) := by
    refine ⟨used, fun g => ?_⟩
    have e : _ = visitCount (lapIter (u+k) Parity.blank) (z,0) := ind_ns (u+k) 0 (z,0)
    rw [(ind_one_iff (u+k) 0 ⟨(z,0),Side.north⟩).mpr hNZ, (ind_one_iff (u+k) 0 ⟨(z,0),Side.south⟩).mpr g] at e
    have := (visZ _ qu qv).1
    omega
  have unique : ∀ t, u ≤ t → t < v → linkAlone i z t → t = u + k := fun t h1 h2 g =>
    tally_unique u (linkAlone i z) t (u+k) h1 qu g alone (v-u) (Nat.le_of_eq L1) (by omega) (by omega)
  have odd : (u+k) % 2 = 1 := by
    rw [← unique w w1 wv w4]
    exact w3
  refine ⟨u+k, qu, qv, odd, fun t h1 h2 => ?_, unique, hNI, hNZ, pI', pZ'⟩
  have b := (before (t-u) (by omega)).1
  rw [Nat.add_sub_cancel' h1] at b
  exact b

/-- **The even crossing.** At a tight interface some even lap crosses at i - z and is not a reflected loop. The outward weight at
i - z is not used. -/
private theorem even_crossing (hsmall : ¬ LargeColumn u v (2*z-i))
    (ht : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i) :
    ∃ t : Nat, u ≤ t ∧ t < v ∧ t % 2 = 0 ∧
      OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) ∧ ¬ (WestLoopAt t ∨ EastLoopAt t) := by
  apply Classical.byContradiction
  intro hno
  have hloop : ∀ t, u ≤ t → t < v → t % 2 = 0 → OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) →
      WestLoopAt t ∨ EastLoopAt t :=
    fun t h1 h2 h3 h4 => Classical.byContradiction fun g => hno ⟨t, h1, h2, h3, h4, g⟩
  have h0 : evenLinks u v i z = 0 := tally_zero u _ (v-u) fun t h1 h2 g => by
    obtain ⟨c, n⟩ := link_alone_crossing u v hu hv huv h i z hsel hfar t h1 (by omega) g.2
    exact n (hloop t h1 (by omega) g.1 c)
  obtain ⟨-, -, N7, -, -, -, BZ⟩ := no_even_links_weights u v hu hv huv h i z hsel hfar hsmall ht h0
  obtain ⟨q, qu, qv, qo, before, unique, NI, NZ, pI, pZ⟩ :=
    no_even_links_first_lap u v hu hv huv h i z hsel hfar hsmall ht h0
  have hz := (selected_geometry hsel).2
  have hadj : (i = z+1 ∧ linkSide i z = Side.east) ∨ (i = z-1 ∧ linkSide i z = Side.west) := by
    rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
    · exact Or.inl ⟨by omega, r⟩
    · exact Or.inr ⟨by omega, r⟩
  have key := fun t (h1 : u ≤ t) (h2 : t < v) (h3 : t % 2 = 0) =>
    free_sides_of_loop u v hu hv huv h i z hsel hfar t h1 h2 (unused_of_zero u v _ BZ t h1 h2) (hloop t h1 h2 h3)
  have bound := odd_free_square_south_bound u v q i z (linkSide i z) qu qv qo hadj (h.2.1 (i,1)) (h.2.1 (z,1)) pZ pI
    ((upper_south q i).mpr NI)
    (fun t h1 h2 g => (visitCount_zero_iff _ _).mp (before t h1 h2) _ ((upper_south t i).mp g))
    (fun t h1 h2 => ⟨fun g => by
      -- a north use at z uses the link and not south
      have n := (ind_one_iff t 0 ⟨(z,0),Side.north⟩).mpr ((upper_south t z).mp g)
      have ns := ind_ns t 0 (z,0)
      have away := unused_of_zero u v _ BZ t h1 h2
      have w := (ind_zero_iff t 0 ⟨(z,0),(linkSide i z).opposite⟩).mpr away
      have op := ind_opp t 0 (z,0) (linkSide i z)
      have one : vis t 0 (z,0) ≤ 1 := (visits_of_unused t (z,0) (linkSide i z) away).1
      exact unique t h1 h2 ⟨(ind_one_iff t 0 ⟨(z,0),linkSide i z⟩).mp (by omega),
        (ind_zero_iff t 0 ⟨(z,0),Side.south⟩).mp (by omega)⟩, fun e => by
      rw [e]
      exact (upper_south q z).mpr NZ⟩)
    (fun t h1 h2 g => by
      apply Classical.byContradiction
      intro e
      exact (key t h1 h2 (by omega)).1 g)
    (fun t h1 h2 g g' => by
      apply Classical.byContradiction
      intro e
      exact g' ((key t h1 h2 (by omega)).2 g))
  rw [weight_congr u v (Nat.le_of_lt huv) _ _ fun t => upper_south t i] at bound
  omega

end Interface

/-- **Both parities.** Let u < v be odd returns with equal return data and (i, z) a selected interface with |z| ≥ 3 and 2z - i not
large. If the south weight of (z, 0) is twice the level of i and the outward weight of (i - z, 0) is zero, then for each parity
some lap of [u, v) of that parity crosses row zero at i - z, is not a reflected loop, and visits the origin twice in the block
`rayBlock (z-i)`. -/
theorem tight_interface_two_parities (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hsel : SelectedInterface u v i z) (hfar : z ≤ -3 ∨ 3 ≤ z)
    (hsmall : ¬ LargeColumn u v (2*z-i))
    (ht : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i)
    (hout : edgeWeight u v ⟨(i-z,0),linkSide i z⟩ = 0) :
    ∀ p : Nat, p < 2 → ∃ t : Nat, u ≤ t ∧ t < v ∧ t % 2 = p ∧
      OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) ∧
      ¬ (WestLoopAt t ∨ EastLoopAt t) ∧ blockDouble (0,0) (rayBlock (z-i)) t := by
  intro p hp
  obtain ⟨t, h1, h2, h3, h4, h5⟩ : ∃ t : Nat, u ≤ t ∧ t < v ∧ t % 2 = p ∧
      OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) ∧ ¬ (WestLoopAt t ∨ EastLoopAt t) := by
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · exact even_crossing u v hu hv huv h i z hsel hfar hsmall ht
    · -- an odd link lap
      obtain ⟨hl, hz⟩ := selected_geometry hsel
      have pos : 0 < oddLinks u v i z := by
        rw [(interface_exact_charges u v hu hv huv h i z hl hz hfar hsmall ht).1]
        have := hl.2.2
        unfold columnLevel
        omega
      obtain ⟨t, h1, h2, h3, h4⟩ := tally_witness u _ (v-u) pos
      obtain ⟨c, n⟩ := link_alone_crossing u v hu hv huv h i z hsel hfar t h1 (by omega) h4
      exact ⟨t, h1, by omega, h3, c, n⟩
  exact ⟨t, h1, h2, h3, h4, h5,
    (crossing_loop_or_double u v i z hsel hout t h1 h2 h4).resolve_left h5⟩

end TurmiteLean.Highways.PlateauBoundary
