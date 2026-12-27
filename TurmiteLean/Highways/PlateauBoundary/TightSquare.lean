import TurmiteLean.Highways.PlateauBoundary.TightInterface
import TurmiteLean.Highways.PlateauSixteenLap.RowOneTransitions

/-!
# The square above a tight interface, and the bound D ≥ 8V + 8

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, D = v - u, and
V = `rayRises u v true + rayRises u v false`. All laps are those of [u, v), in their actual order. For a selected interface
(i, z) the side m = `linkSide i z` points from z to i. Put H = (z, 1) and U = (i, 1). They share the edge f, which is the side m
of H and the side opposite to m of U. The *free* sides are the side opposite to m of H and the side m of U. The edge f is not
the link between (z, 0) and (i, 0) in row zero.

**Results.**
* `six_tight_free_sides`: if D = 8V + 6 and (i, z) is tight, then with q the only lap with `linkAlone i z`, U has south weight 7,
  H uses south only at q, H uses its free side at most at q, and U uses its free side only together with south.
* `tight_square_forces_double`: such restrictions, equal rotors of H and of U at u and v, the two lower tiles at q and two south
  uses of U force H and U to pair south with m at q, with a double visit to U.
* `tight_square_south_bound`: such restrictions, equal rotors of U at u and v, no south use of U before q and that double visit
  bound the south weight of U by 6.
* `six_equality_excluded`: D ≠ 8V + 6.
* `eight_general_rise_bound`: D ≥ 8V + 8.

**Local roles.** At each upper cell one rotor, K, pairs south with f, and the other, G, pairs south with the free side. These
names are relative to the cell. A single visit is one unit and a double visit two units, in the block of the rotor before the
lap. At U, K is `rS (oddColour U) m.opposite` and G is `rS (oddColour U) m`. At H, K is `rS (oddColour H) m` and G is `rS (oddColour H) m.opposite`. Because the colours are opposite, the K rotor is the same at H and U, and likewise for G.

**Route.** The corner test in row zero and the reflected loops at the neighbours of the origin give the free sides. If H were in
G at q, that visit would be its only unit. Then f is unused, so all visits to U are in G, and balance allows one unit against two
south uses. So H is in K at q, and the square puts U in G with a double. For the bound, a visit to U in K uses south and f, hence
comes after q. After q each use of f is a unit of H in G, and there are at most two such units. So U has at most two visits and
four units in K, hence at most five units in G. The double at q has two units but one south use. The south weight is therefore at
most 2 + 5 - 1 = 6.

**Scope.** The first result assumes D = 8V + 6, which the fourth excludes. The second and third results use local hypotheses
only. It is not shown that returns with equal data exist or that 8V + 8 is attained.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## Tallies and weights

`bit`, `tally_step` and `lap_units` are adapted from private declarations in LocalBounds.lean, and `tally_pos`, `tally_unique` and
`unused_of_zero` from TightInterface.lean. -/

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

/-! ## The double at q -/

/-- **The double.** Let H = (z, 1) use south exactly at q and its free side at most at q, and let U = (i, 1) use its free side only
together with south. If the rotors of H and U at v are those at u, the lower tiles pair north with the link at q, and U uses south
at q and on at least two laps, then H and U pair south with m at q and U has a double visit. -/
theorem tight_square_forces_double (u v q : Nat) (i z : Int) (m : Side)
    (hl : u ≤ q) (hr : q < v)
    (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west))
    (hU : rotorOf (lapIter v Parity.blank (i,1)) = rotorOf (lapIter u Parity.blank (i,1)))
    (hH : rotorOf (lapIter v Parity.blank (z,1)) = rotorOf (lapIter u Parity.blank (z,1)))
    (hZ : (tiling (lapIter q Parity.blank) (z,0)).mate Side.north = m)
    (hI : (tiling (lapIter q Parity.blank) (i,0)).mate Side.north = m.opposite)
    (hw : 2 ≤ edgeWeight u v ⟨(i,1),Side.south⟩)
    (hq : OnGamma (lapIter q Parity.blank) ⟨(i,1),Side.south⟩)
    (hS : ∀ t, u ≤ t → t < v → (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = q))
    (hF : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t = q)
    (hG : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(i,1),m⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩) :
    (tiling (lapIter q Parity.blank) (z,1)).mate Side.south = m ∧
    (tiling (lapIter q Parity.blank) (i,1)).mate Side.south = m ∧
    visitCount (lapIter q Parity.blank) (i,1) = 2 := by
  have hm := adj_horizontal hadj
  have hle : u ≤ v := by omega
  have gS := (hS q hl hr).mpr rfl
  suffices k : (tiling (lapIter q Parity.blank) (z,1)).mate Side.south = m from
    ⟨k, upper_square_double q z i m hadj hZ hI k gS hq⟩
  rcases lap_profile q 0 (z,1) m hm with ⟨-, -, e, -⟩ | ⟨-, hne, e, -⟩
  · exact e
  exfalso
  have e : (tiling (lapIter q Parity.blank) (z,1)).mate Side.south = m.opposite := e
  -- H has no visit in K
  have quiet : ∀ t, u ≤ t → t < u + (v-u) → rotorOf (lapIter t Parity.blank (z,1)) = rS (oddColour (z,1)) m →
      visitCount (lapIter t Parity.blank) (z,1) = 0 := by
    intro t h1 h2 hrot
    have htv : t < v := by omega
    have hne' : t ≠ q := fun g => hne (by rw [← g]; exact hrot)
    have a := (ind_zero_iff t 0 ⟨(z,1),Side.south⟩).mpr fun g => hne' ((hS t h1 htv).mp g)
    have b := (ind_zero_iff t 0 ⟨(z,1),m.opposite⟩).mpr fun g => hne' (hF t h1 htv g)
    rcases lap_profile t 0 (z,1) m hm with ⟨-, -, -, -, c⟩ | ⟨-, r, -⟩
    · have c : _ = visitCount (lapIter t Parity.blank) (z,1) := c
      omega
    · exact absurd hrot r
  have K0 : blockUnits u v (z,1) (rS (oddColour (z,1)) m) = 0 := by
    unfold blockUnits
    rw [tally_zero u _ (v-u) fun t h1 h2 g => Nat.ne_of_gt g.2 (quiet t h1 h2 g.1),
      tally_zero u _ (v-u) fun t h1 h2 g => by have := (quiet t h1 h2 g.1).symm.trans g.2; omega]
  -- the only unit of H is spent on its free side, so f is unused
  have free : edgeWeight u v ⟨(z,1),m.opposite⟩ ≠ 0 := fun g => by
    have k := onGamma_mate (lapIter q Parity.blank) (z,1) Side.south
    rw [e] at k
    exact unused_of_zero u v _ g q hl hr (k.mpr gS)
  have bH := side_balance u v hle (z,1) m hm hH
  obtain ⟨_, cH, -⟩ := cell_block_counts u v hle (z,1) m hm
  have f0 : edgeWeight u v ⟨(i,1),m.opposite⟩ = 0 := by
    rw [weight_congr u v hle _ _ (upper_link hadj)]
    omega
  -- all visits to U are in G, and there is at most one unit
  have alone : lapTally u (fun t => OnGamma (lapIter t Parity.blank) ⟨(i,1),m⟩ ∧
      ¬ OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩) (v-u) = 0 :=
    tally_zero u _ (v-u) fun t h1 h2 g => g.2 (hG t h1 (by omega) g.1)
  have bU := side_balance u v hle (i,1) m hm hU
  obtain ⟨C, -, c2, c3, -, -, c6⟩ := cell_block_counts u v hle (i,1) m hm
  rw [alone] at c6
  omega

/-! ## The south bound -/

/-- The potential 0, 1 at the two symbols of the block b and 2, 1 at the two symbols of the other block. It is adapted from the
private potential `pot` in BalanceAndClosure.lean. -/
private def rise (b : Rotor) (a : Symbol) : Nat :=
  match b with
  | .left => if a = 0 then 0 else if a = 2 then 2 else 1
  | .right => if a = 2 then 0 else if a = 0 then 2 else 1

private theorem rise_table : ∀ (b : Rotor) (a : Symbol), rise b a ≤ 2 ∧ ∀ k : Fin 3, (k.val = 2 → parity a = 0) →
    rotorOf a = b → rise b (a + increment k.val) = rise b a + k.val := by
  intro b
  cases b <;> decide

/-- A visit in the block b raises the potential by its units, and a lap without a visit leaves it unchanged. -/
private theorem rise_step (u k : Nat) (x : Cell) (b : Rotor)
    (h : rotorOf (lapIter (u+k) Parity.blank x) = b ∨ vis u k x = 0) :
    rise b (lapIter (u+(k+1)) Parity.blank x) = rise b (lapIter (u+k) Parity.blank x) + vis u k x := by
  rw [symbol_step]
  rcases h with h | h
  · exact (rise_table b _).2 ⟨vis u k x, Nat.lt_succ_of_le (visitCount_le_two _ x)⟩
      (stageH1 Parity.blank blank_blockAligned (u+k) x) h
  · rw [h]
    have z : ∀ a : Symbol, a + increment 0 = a := by decide
    rw [z]
    rfl

/-- **The south bound.** Under the same restrictions on H and U, if U does not use south before q, and at q it pairs south with m
and has a double visit, then its south weight is at most 6. No row-zero tile and no rotor equality at H are assumed. -/
theorem tight_square_south_bound (u v q : Nat) (i z : Int) (m : Side)
    (hl : u ≤ q) (hr : q < v)
    (hadj : (i = z+1 ∧ m = Side.east) ∨ (i = z-1 ∧ m = Side.west))
    (hU : rotorOf (lapIter v Parity.blank (i,1)) = rotorOf (lapIter u Parity.blank (i,1)))
    (hbefore : ∀ t, u ≤ t → t < q → ¬ OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩)
    (hS : ∀ t, u ≤ t → t < v → (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = q))
    (hF : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t = q)
    (hG : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(i,1),m⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩)
    (hpair : (tiling (lapIter q Parity.blank) (i,1)).mate Side.south = m)
    (hd : visitCount (lapIter q Parity.blank) (i,1) = 2) :
    edgeWeight u v ⟨(i,1),Side.south⟩ ≤ 6 := by
  have hm := adj_horizontal hadj
  have hle : u ≤ v := by omega
  -- the first line bounds the uses of f after q, the second the units of U in K, the third its south uses
  have count : ∀ n, u + n ≤ v →
      (lapTally u (fun t => q < t ∧ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩) n ≤
          rise (rS (oddColour (z,1)) m.opposite) (lapIter (u+n) Parity.blank (z,1)) ∧
        (u + n ≤ q + 1 → lapTally u (fun t => q < t ∧ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩) n = 0)) ∧
      lapTally u (blockVisit (i,1) (rS (oddColour (i,1)) m.opposite)) n +
          lapTally u (blockDouble (i,1) (rS (oddColour (i,1)) m.opposite)) n ≤
        2 * lapTally u (fun t => q < t ∧ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩) n ∧
      indSum u ⟨(i,1),Side.south⟩ n ≤
        lapTally u (blockVisit (i,1) (rS (oddColour (i,1)) m)) n +
          lapTally u (blockDouble (i,1) (rS (oddColour (i,1)) m)) n +
          lapTally u (fun t => q < t ∧ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩) n ∧
      (q < u + n → indSum u ⟨(i,1),Side.south⟩ n + 1 ≤
        lapTally u (blockVisit (i,1) (rS (oddColour (i,1)) m)) n +
          lapTally u (blockDouble (i,1) (rS (oddColour (i,1)) m)) n +
          lapTally u (fun t => q < t ∧ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩) n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨⟨Nat.zero_le _, fun _ => rfl⟩, Nat.le_refl _, Nat.le_refl _, fun g => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := ih (by omega)
      have h0 : u ≤ u + n := by omega
      have h0' : u + n < v := by omega
      -- the lap at H
      have stepH : bit (fun t => q < t ∧ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩) (u+n) +
            rise (rS (oddColour (z,1)) m.opposite) (lapIter (u+n) Parity.blank (z,1)) ≤
              rise (rS (oddColour (z,1)) m.opposite) (lapIter (u+(n+1)) Parity.blank (z,1)) ∨ u + n ≤ q := by
        by_cases g : u + n ≤ q
        · exact Or.inr g
        left
        have a := (ind_zero_iff u n ⟨(z,1),Side.south⟩).mpr fun k => by have := (hS _ h0 h0').mp k; omega
        have b := (ind_zero_iff u n ⟨(z,1),m.opposite⟩).mpr fun k => by have := hF _ h0 h0' k; omega
        have hv := ind_opp u n (z,1) m
        have hs := rise_step u n (z,1) (rS (oddColour (z,1)) m.opposite) (by
          rcases lap_profile u n (z,1) m hm with ⟨-, -, -, -, c⟩ | ⟨r, -⟩
          · exact Or.inr (by omega)
          · exact Or.inl r)
        have hb : bit (fun t => q < t ∧ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩) (u+n) ≤ ind u n ⟨(z,1),m⟩ := by
          by_cases k : OnGamma (lapIter (u+n) Parity.blank) ⟨(z,1),m⟩
          · rw [bit_one ⟨by omega, k⟩, (ind_one_iff u n _).mpr k]
            exact Nat.le_refl _
          · rw [bit_zero fun g => k g.2]
            exact Nat.zero_le _
        omega
      have early : u + n ≤ q → bit (fun t => q < t ∧ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩) (u+n) = 0 :=
        fun g => bit_zero fun k => by have := k.1; omega
      -- the lap at U
      have hs1 := ind_le_one u n ⟨(i,1),Side.south⟩
      have before : u + n < q → ind u n ⟨(i,1),Side.south⟩ = 0 := fun g => (ind_zero_iff u n _).mpr (hbefore _ h0 g)
      have free : ind u n ⟨(i,1),m⟩ = 1 → ind u n ⟨(i,1),Side.south⟩ = 1 := fun g =>
        (ind_one_iff u n _).mpr (hG _ h0 h0' ((ind_one_iff u n _).mp g))
      have f1 := ind_le_one u n ⟨(i,1),m⟩
      have shared : q < u + n → ind u n ⟨(i,1),m.opposite⟩ = 1 →
          bit (fun t => q < t ∧ OnGamma (lapIter t Parity.blank) ⟨(z,1),m⟩) (u+n) = 1 := fun g k =>
        bit_one ⟨g, (upper_link hadj _).mp ((ind_one_iff u n _).mp k)⟩
      have double : u + n = q → vis u n (i,1) = 2 := fun g => by
        show visitCount (lapIter (u+n) Parity.blank) (i,1) = 2
        rw [g]; exact hd
      have uK := lap_units u n (i,1) (rS (oddColour (i,1)) m.opposite)
      have uG := lap_units u n (i,1) (rS (oddColour (i,1)) m)
      have side_ne : m ≠ m.opposite := by cases m <;> decide
      have s : indSum u ⟨(i,1),Side.south⟩ (n+1) = indSum u ⟨(i,1),Side.south⟩ n + ind u n ⟨(i,1),Side.south⟩ := rfl
      simp only [tally_step, s]
      rcases lap_profile u n (i,1) m hm with ⟨r1, r2, -, c, d⟩ | ⟨r1, r2, e, c, d⟩
      · have k1 := uK.2 r2
        have k2 := uG.1 r1
        clear uK uG
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
      · have k1 := uK.1 r1
        have k2 := uG.2 r2
        have nq : u + n ≠ q := fun g => side_ne (by rw [g] at e; exact hpair.symm.trans e)
        clear uK uG
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨⟨h1, -⟩, h3, -, h5⟩ := count (v-u) (by omega)
  have h5 := h5 (by omega)
  have cap := (rise_table (rS (oddColour (z,1)) m.opposite) (lapIter (u+(v-u)) Parity.blank (z,1))).1
  have b := (side_balance u v hle (i,1) m hm hU).1
  unfold blockUnits at b
  rw [edgeWeight_eq u v hle]
  omega

/-! ## The free sides -/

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

/-! ### Crossings at the neighbours of the origin

`origin_table`, `horizontal_table`, `east_loop_or_double` and `west_loop_or_double` are adapted from `origin_table`,
`horizontal_table`, `east_charge` and `west_charge`, private in TightInterface.lean. -/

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

/-- **The free sides.** Let v - u = 8V + 6 and let (i, z) be a tight selected interface. With q the only lap with `linkAlone i z`,
the cell (i, 1) has south weight 7 and no south use before q, the cell (z, 1) uses south exactly at q and the side away from i at
most at q, and (i, 1) uses the side away from z only together with south. The case v - u = 8V + 6 is excluded below by
`six_equality_excluded`. -/
theorem six_tight_free_sides (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 6)
    (i z : Int) (hsel : SelectedInterface u v i z)
    (ht : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i) :
    let m := linkSide i z
    ∃ q : Nat, u ≤ q ∧ q < v ∧ q % 2 = 1 ∧ linkAlone i z q ∧
      (tiling (lapIter q Parity.blank) (z,0)).mate Side.north = m ∧
      (tiling (lapIter q Parity.blank) (i,0)).mate Side.north = m.opposite ∧
      edgeWeight u v ⟨(i,1),Side.south⟩ = 7 ∧
      OnGamma (lapIter q Parity.blank) ⟨(i,1),Side.south⟩ ∧
      (∀ t, u ≤ t → t < q → ¬ OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩) ∧
      (∀ t, u ≤ t → t < v → (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = q)) ∧
      (∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ → t = q) ∧
      (∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(i,1),m⟩ →
        OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩) := by
  intro m
  have hle := Nat.le_of_lt huv
  obtain ⟨-, -, dL, dR, ha, hb, -⟩ := six_equality_zero_profile u v hu hv huv h heq
  have hs : columnLevel u v (-2) + columnLevel u v 2 = 0 := by omega
  obtain ⟨hl, hz, hfar, -⟩ := zero_selected_geometry u v hs i z hsel
  have hi := hl.2.1
  obtain ⟨-, -, -, N7, -, -, -, -, -, -, B0, -, -, cap⟩ := six_tight_interface_visits u v hu hv huv h heq i z hsel ht
  obtain ⟨q, qu, qv, qo, before, -, -, alone, unique, NI, NZ, pI, pZ, -, dq⟩ :=
    six_tight_interface_first_lap u v hu hv huv h heq i z hsel ht
  -- the outward sides of the neighbours of the origin are unused
  have small : ∀ k : Int, columnLevel u v k = 0 → ¬ LargeColumn u v k := by
    intro k e l
    have := l.2.2
    unfold columnLevel at e
    omega
  have out := neighbour_outward_zero u v hu hv huv h
  -- off q neither free side is used without the south side of U
  have key : ∀ t, u ≤ t → t < v → t ≠ q → ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ ∧
      (OnGamma (lapIter t Parity.blank) ⟨(i,1),m⟩ → OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩) := by
    intro t h1 h2 hne
    obtain ⟨a, hodd, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
    have hca := (hc a).mpr (Or.inr rfl)
    have tests := selected_corner_tests u v hu hv huv h i z hsel hfar t h1 h2 a hodd hca
    have away := unused_of_zero u v _ B0 t h1 h2
    have loop : (WestLoopAt t ∨ EastLoopAt t) → ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),m.opposite⟩ ∧
        (OnGamma (lapIter t Parity.blank) ⟨(i,1),m⟩ → OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩) := fun g =>
      ⟨(visitCount_zero_iff _ _).mp (reflected_loop_above_zero t g (z,1) (Int.le_refl 1)) _,
        fun k => absurd k ((visitCount_zero_iff _ _).mp (reflected_loop_above_zero t g (i,1) (Int.le_refl 1)) _)⟩
    rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
    · by_cases a1 : a = 1
      · rw [a1] at hca
        rcases east_loop_or_double t hca (unused_of_zero u v _ (out.2 (small 2 (by omega))) t h1 h2) with g | g
        · exact loop (Or.inr g)
        · rw [show z - i = -1 by omega] at dq
          exact absurd (tally_unique u _ t q h1 qu g dq (v-u) (Nat.le_of_eq dL) (by omega) (by omega)) hne
      · obtain ⟨e1, e2⟩ := tests.1 e a1
        obtain rfl : i = z+1 := by omega
        show ¬ OnGamma _ ⟨_, (linkSide (z+1) z).opposite⟩ ∧ (OnGamma _ ⟨_, linkSide (z+1) z⟩ → _)
        rw [r] at away ⊢
        exact free_east t a z hodd hc (by omega) (by omega) (by omega) e1 e2 away
    · by_cases a1 : a = -1
      · rw [a1] at hca
        rcases west_loop_or_double t hca (unused_of_zero u v _ (out.1 (small (-2) (by omega))) t h1 h2) with g | g
        · exact loop (Or.inl g)
        · rw [show z - i = 1 by omega] at dq
          exact absurd (tally_unique u _ t q h1 qu g dq (v-u) (Nat.le_of_eq dR) (by omega) (by omega)) hne
      · obtain ⟨e1, e2⟩ := tests.2 e a1
        obtain rfl : i = z-1 := by omega
        show ¬ OnGamma _ ⟨_, (linkSide (z-1) z).opposite⟩ ∧ (OnGamma _ ⟨_, linkSide (z-1) z⟩ → _)
        rw [r] at away ⊢
        exact free_west t a z hodd hc (by omega) (by omega) (by omega) e1 e2 away
  refine ⟨q, qu, qv, qo, alone, pZ, pI, ?_, (upper_south q i).mpr NI, fun t h1 h2 g => ?_, fun t h1 h2 => ⟨fun g => ?_, ?_⟩,
    fun t h1 h2 g => Classical.byContradiction fun hne => (key t h1 h2 hne).1 g, fun t h1 h2 g => ?_⟩
  · rw [weight_congr u v hle _ _ fun t => upper_south t i]
    exact N7
  · exact (visitCount_zero_iff _ _).mp (before t h1 h2).1 _ ((upper_south t i).mp g)
  · -- a north use at z uses the link and not south
    have n := (ind_one_iff t 0 ⟨(z,0),Side.north⟩).mpr ((upper_south t z).mp g)
    have w := (ind_zero_iff t 0 ⟨(z,0),(linkSide i z).opposite⟩).mpr (unused_of_zero u v _ B0 t h1 h2)
    have ns := ind_ns t 0 (z,0)
    have op := ind_opp t 0 (z,0) (linkSide i z)
    have one : vis t 0 (z,0) ≤ 1 := (cap t h1 h2).2
    exact (unique t h1 h2).mp ⟨(ind_one_iff t 0 ⟨(z,0),linkSide i z⟩).mp (by omega),
      (ind_zero_iff t 0 ⟨(z,0),Side.south⟩).mp (by omega)⟩
  · rintro rfl
    exact (upper_south t z).mpr NZ
  · by_cases e : t = q
    · rw [e]
      exact (upper_south q i).mpr NI
    · exact (key t h1 h2 e).2 g

/-! ## The equality is excluded -/

/-- **Exclusion.** Odd returns u < v with equal data do not satisfy v - u = 8V + 6. At a tight interface the south weight of
(i, 1) would be 7, and the square bounds it by 6. -/
theorem six_equality_excluded (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    v - u ≠ 8 * (rayRises u v true + rayRises u v false) + 6 := by
  intro heq
  obtain ⟨i, z, hsel, ht⟩ := six_equality_tight_interface u v hu hv huv h heq
  obtain ⟨-, -, -, -, ha, hb, -⟩ := six_equality_zero_profile u v hu hv huv h heq
  have hz := (zero_selected_geometry u v (by omega) i z hsel).2.1
  obtain ⟨q, qu, qv, -, -, pZ, pI, W, hq, before, hS, hF, hG⟩ := six_tight_free_sides u v hu hv huv h heq i z hsel ht
  have hadj : (i = z+1 ∧ linkSide i z = Side.east) ∨ (i = z-1 ∧ linkSide i z = Side.west) := by
    rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
    · exact Or.inl ⟨by omega, r⟩
    · exact Or.inr ⟨by omega, r⟩
  obtain ⟨-, d1, d2⟩ := tight_square_forces_double u v q i z (linkSide i z) qu qv hadj (h.2.1 (i,1)) (h.2.1 (z,1)) pZ pI
    (by omega) hq hS hF hG
  have := tight_square_south_bound u v q i z (linkSide i z) qu qv hadj (h.2.1 (i,1)) before hS hF hG d1 d2
  omega

/-- **The separation bound.** Odd returns u < v with equal data have separation at least 8V + 8, where V is the sum of the level
rises on the two rays. -/
theorem eight_general_rise_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    8 * (rayRises u v true + rayRises u v false) + 8 ≤ v - u := by
  have a := strengthened_general_rise_bound u v hu hv huv h
  have b := six_equality_excluded u v hu hv huv h
  omega

end TurmiteLean.Highways.PlateauBoundary
