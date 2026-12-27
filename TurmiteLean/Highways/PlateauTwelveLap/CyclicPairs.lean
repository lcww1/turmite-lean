import TurmiteLean.Highways.PlateauTwelveLap.LargeColumns

/-!
# Cyclic pairs of south crossings at a neighbour without outward use

**Conventions.** The window is `[u, v)` with `v = u + 12`. Its laps are the twelve slots `u + k` with `k < 12`; symbols,
tiles, loops and curves are read before the lap in question. Cyclic neighbours of a slot are taken on the offset, as
`u + (k+1) % 12` and `u + (k+11) % 12`, so every index stays in the window. The slot 11 is followed by the slot 0.

* `TwelveUnusedOutward u v i L`: either `i = -1`, `L` is the west loop and the west side of `(-1, 0)` has weight zero, or
  `i = 1`, `L` is the east loop and the east side of `(1, 0)` has weight zero. `L` is the loop on the side of `(i, 0)`.
* `TwelveSouthPairs u i a b`: the south side of `(i, 0)` is used exactly on the slots `a`, `a + 1`, `b`, `b + 1`, read
  cyclically, with `a < b` odd and `4 ≤ b - a ≤ 8`. The pair that starts at 11 consists of the last and the first slot.
* `TwelveLoopIsolated u k`: neither cyclic neighbour of the slot `k` has a loop of either orientation.
* `TwelveLoopPair u L a`: both slots of the pair at `a` have the loop `L`, or exactly one has it and that slot is isolated.

**Scope.** `twelve_pair_neighbourhoods_disjoint` is arithmetic of the offsets. The other three theorems are conditional on
two odd stages `u < v` with equal return data and `v = u + 12`. The first two of these hold for every neighbour without
outward use; the last one states that such a neighbour exists. It is not shown that a pair of returns of this kind occurs,
and a separation of twelve is not excluded. Nothing is said about which of the alternatives of `TwelveLoopPair` holds: a
pair may carry two consecutive loops, and only a sole loop of a pair is shown to be isolated.

**Route.** Let B be the direction of `(i, 0)` from the origin O. The symbols of O and `(i, 0)` are shifted by 0 (west) or 2
(east), so that in both cases the residues 0 and 1 are the block in which O pairs south with B and `(i, 0)` pairs south with
its inward side. The two cases are read separately from the tile table, without any symmetry of the history. The symbols of
these two cells agree at `u` and `v`, since they are off the return mask, and so do all tiles; this gives the one-step
updates and the mirror pairing across the join from slot 11 to slot 0. No lap after `v` is used.

The south side of `(i, 0)` is used exactly when the cell is visited in its block B, once per lap at most, so three cyclically
consecutive uses are impossible and two used pairs are not adjacent. In a used pair a slot without the loop `L` has a double
visit to O facing away from B, which starts at the residue 2. If it comes first, the loop follows at the residue 0 and O
still faces B one lap later. If it comes second, the loop was at the residue 1 and O faced B one lap earlier. At that outer
lap the opposite loop is excluded by the direction of O, and `L` by the bound on consecutive south uses.
-/

namespace TurmiteLean.Highways.PlateauTwelveLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauSeparation

/-- `(i, 0)` is a neighbour of the origin whose outward side is not used in `[u, v)`, and `L` is the loop on its side. -/
def TwelveUnusedOutward (u v : Nat) (i : Int) (L : Nat → Prop) : Prop :=
  (i = -1 ∧ L = WestLoopAt ∧ edgeWeight u v ⟨(-1,0),Side.west⟩ = 0) ∨
  (i = 1 ∧ L = EastLoopAt ∧ edgeWeight u v ⟨(1,0),Side.east⟩ = 0)

/-- Among the slots `u, …, u + 11` the south side of `(i, 0)` is used exactly on the two cyclic pairs that start at the odd
offsets `a < b`, and these starts are at cyclic distance at least four. -/
def TwelveSouthPairs (u : Nat) (i : Int) (a b : Nat) : Prop :=
  a < b ∧ b < 12 ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ a + 4 ≤ b ∧ b ≤ a + 8 ∧
  ∀ k : Nat, k < 12 →
    (OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.south⟩ ↔
      k = a ∨ k = (a+1) % 12 ∨ k = b ∨ k = (b+1) % 12)

/-- No loop of either orientation at the two cyclic neighbours of the slot `k`. -/
def TwelveLoopIsolated (u k : Nat) : Prop :=
  ¬ (WestLoopAt (u + (k+11) % 12) ∨ EastLoopAt (u + (k+11) % 12)) ∧
  ¬ (WestLoopAt (u + (k+1) % 12) ∨ EastLoopAt (u + (k+1) % 12))

/-- The cyclic pair at `a` has the loop `L` on both slots, or on exactly one slot, which is then isolated. -/
def TwelveLoopPair (u : Nat) (L : Nat → Prop) (a : Nat) : Prop :=
  (L (u+a) ∧ L (u + (a+1) % 12)) ∨
  (L (u+a) ∧ ¬ L (u + (a+1) % 12) ∧ TwelveLoopIsolated u a) ∨
  (¬ L (u+a) ∧ L (u + (a+1) % 12) ∧ TwelveLoopIsolated u ((a+1) % 12))

/-! ## Tile and symbol tables -/

private theorem origin_low : ∀ a : Symbol, a.val < 2 →
    (Tile.ofRotor (oddColour (0,0)) (rotorOf a)).mate Side.south = Side.west := by decide

private theorem origin_high : ∀ a : Symbol, 2 ≤ a.val →
    (Tile.ofRotor (oddColour (0,0)) (rotorOf a)).mate Side.south = Side.east := by decide

private theorem west_low : ∀ a : Symbol, a.val < 2 →
    (Tile.ofRotor (oddColour (-1,0)) (rotorOf a)).mate Side.south = Side.east := by decide

private theorem west_high : ∀ a : Symbol, 2 ≤ a.val →
    (Tile.ofRotor (oddColour (-1,0)) (rotorOf a)).mate Side.south = Side.west := by decide

private theorem east_low : ∀ a : Symbol, a.val < 2 →
    (Tile.ofRotor (oddColour (1,0)) (rotorOf a)).mate Side.south = Side.east := by decide

private theorem east_high : ∀ a : Symbol, 2 ≤ a.val →
    (Tile.ofRotor (oddColour (1,0)) (rotorOf a)).mate Side.south = Side.west := by decide

private theorem west_loop_table : ∀ a b : Symbol,
    ((Tile.ofRotor (oddColour (0,0)) (rotorOf a)).mate Side.south = Side.west ∧
     (Tile.ofRotor (oddColour (-1,0)) (rotorOf b)).mate Side.east = Side.south) ↔ a.val < 2 ∧ b.val < 2 := by decide

private theorem east_loop_table : ∀ a b : Symbol,
    ((Tile.ofRotor (oddColour (0,0)) (rotorOf a)).mate Side.south = Side.east ∧
     (Tile.ofRotor (oddColour (1,0)) (rotorOf b)).mate Side.west = Side.south) ↔ 2 ≤ a.val ∧ 2 ≤ b.val := by decide

private theorem west_loop_iff (t : Nat) : WestLoopAt t ↔
    (lapIter t Parity.blank (0,0)).val < 2 ∧ (lapIter t Parity.blank (-1,0)).val < 2 :=
  west_loop_table _ _

private theorem east_loop_iff (t : Nat) : EastLoopAt t ↔
    2 ≤ (lapIter t Parity.blank (0,0)).val ∧ 2 ≤ (lapIter t Parity.blank (1,0)).val :=
  east_loop_table _ _

private theorem val_step (a : Symbol) (n : Nat) : (a + increment n).val = (a.val + n) % 4 := by
  have h : (a + increment n).val = (a.val + n % 4) % 4 := Fin.val_add a (increment n)
  omega

/-! ## One lap -/

/-- The local relations of one lap in the shifted symbols: `p`, `q` are the residues at the origin and at `(i, 0)`, `m`, `w`
their visit counts and `s` the south use at `(i, 0)`. `L` is the loop on the side of `(i, 0)` and `M` the opposite one. -/
private def LapFacts (p q m w s : Nat) (L M : Prop) : Prop :=
  ((m = 1 ∨ m = 2) ∧ w ≤ 1 ∧ (m = 2 → p % 2 = 0) ∧ (p < 2 → w = 1) ∧ (2 ≤ p → m = w + 1) ∧
    (q < 2 → s = w) ∧ (2 ≤ q → s = 0) ∧ (p < 2 → q < 2 → m = 1)) ∧
  (L ↔ p < 2 ∧ q < 2) ∧ (M → 2 ≤ p ∧ m = 1)

/-- Paired sides are used on the same laps. -/
private theorem ind_paired (u k : Nat) (x : Cell) {s s' : Side}
    (h : (tiling (lapIter (u+k) Parity.blank) x).mate s = s') : ind u k ⟨x,s'⟩ = ind u k ⟨x,s⟩ := by
  subst h
  exact gammaIndicator_mate _ x s

private theorem loop_single (u k : Nat) (h : WestLoopAt (u+k) ∨ EastLoopAt (u+k)) : vis u k (0,0) = 1 := by
  have hn : ind u k ⟨(0,0),Side.north⟩ = 0 := (ind_zero_iff u k _).mpr
    (reflected_loop_no_north _ (lapIter_reflect (u+k) _ blank_reflInvariant) h 0)
  have hs := origin_south_one u k
  have ns := ind_ns u k (0,0)
  omega

/-- A double visit to the origin starts at an even symbol. -/
private theorem origin_double_even (u k : Nat) (h : vis u k (0,0) = 2) :
    (lapIter (u+k) Parity.blank (0,0)).val % 2 = 0 :=
  congrArg Fin.val (stageH1 Parity.blank blank_blockAligned (u+k) (0,0) h)

private theorem west_lap (u k : Nat) (h0 : ind u k ⟨(-1,0),Side.west⟩ = 0) :
    LapFacts (((lapIter (u+k) Parity.blank (0,0)).val + 0) % 4) (((lapIter (u+k) Parity.blank (-1,0)).val + 0) % 4)
      (vis u k (0,0)) (vis u k (-1,0)) (ind u k ⟨(-1,0),Side.south⟩) (WestLoopAt (u+k)) (EastLoopAt (u+k)) := by
  have oS := origin_south_one u k
  have oew := ind_ew u k (0,0)
  have yew := ind_ew u k (-1,0)
  have cr : ind u k ⟨(-1,0),Side.east⟩ = ind u k ⟨(0,0),Side.west⟩ := ind_cross u k ⟨(0,0),Side.west⟩
  have l1 := ind_le_one u k ⟨(0,0),Side.west⟩
  have l2 := ind_le_one u k ⟨(0,0),Side.east⟩
  have oL := fun g => ind_paired u k (0,0) (origin_low (lapIter (u+k) Parity.blank (0,0)) g)
  have oR := fun g => ind_paired u k (0,0) (origin_high (lapIter (u+k) Parity.blank (0,0)) g)
  have yL := fun g => ind_paired u k (-1,0) (west_low (lapIter (u+k) Parity.blank (-1,0)) g)
  have yR := fun g => ind_paired u k (-1,0) (west_high (lapIter (u+k) Parity.blank (-1,0)) g)
  have ev := origin_double_even u k
  have hw := west_loop_iff (u+k)
  have he := east_loop_iff (u+k)
  have sw := fun g => loop_single u k (Or.inl (hw.mpr g))
  have se := fun g => loop_single u k (Or.inr g)
  have b1 := (lapIter (u+k) Parity.blank (0,0)).isLt
  have b2 := (lapIter (u+k) Parity.blank (-1,0)).isLt
  refine ⟨by omega, hw.trans (by omega), fun g => ?_⟩
  have := se g
  have := (he.mp g).1
  omega

private theorem east_lap (u k : Nat) (h0 : ind u k ⟨(1,0),Side.east⟩ = 0) :
    LapFacts (((lapIter (u+k) Parity.blank (0,0)).val + 2) % 4) (((lapIter (u+k) Parity.blank (1,0)).val + 2) % 4)
      (vis u k (0,0)) (vis u k (1,0)) (ind u k ⟨(1,0),Side.south⟩) (EastLoopAt (u+k)) (WestLoopAt (u+k)) := by
  have oS := origin_south_one u k
  have oew := ind_ew u k (0,0)
  have yew := ind_ew u k (1,0)
  have cr : ind u k ⟨(1,0),Side.west⟩ = ind u k ⟨(0,0),Side.east⟩ := ind_cross u k ⟨(0,0),Side.east⟩
  have l1 := ind_le_one u k ⟨(0,0),Side.west⟩
  have l2 := ind_le_one u k ⟨(0,0),Side.east⟩
  have oL := fun g => ind_paired u k (0,0) (origin_low (lapIter (u+k) Parity.blank (0,0)) g)
  have oR := fun g => ind_paired u k (0,0) (origin_high (lapIter (u+k) Parity.blank (0,0)) g)
  have yL := fun g => ind_paired u k (1,0) (east_low (lapIter (u+k) Parity.blank (1,0)) g)
  have yR := fun g => ind_paired u k (1,0) (east_high (lapIter (u+k) Parity.blank (1,0)) g)
  have ev := origin_double_even u k
  have hw := west_loop_iff (u+k)
  have he := east_loop_iff (u+k)
  have se := fun g => loop_single u k (Or.inr (he.mpr g))
  have sw := fun g => loop_single u k (Or.inl g)
  have b1 := (lapIter (u+k) Parity.blank (0,0)).isLt
  have b2 := (lapIter (u+k) Parity.blank (1,0)).isLt
  refine ⟨by omega, he.trans (by omega), fun g => ?_⟩
  have := sw g
  have := (hw.mp g).1
  omega

/-! ## The cyclic frame -/

/-- The shifted symbol of a cell before the slot `n % 12`. -/
private noncomputable def res (c u : Nat) (x : Cell) (n : Nat) : Nat := ((lapIter (u + n % 12) Parity.blank x).val + c) % 4

/-- The south use of `(i, 0)` on the slot `n % 12`. -/
private noncomputable def sth (u : Nat) (i : Int) (n : Nat) : Nat := ind u (n % 12) ⟨(i,0),Side.south⟩

/-- The relations used below. All indices are reduced to a slot of the window. -/
private structure Frame (c u : Nat) (i : Int) (L M : Nat → Prop) : Prop where
  lap : ∀ n, LapFacts (res c u (0,0) n) (res c u (i,0) n) (vis u (n % 12) (0,0)) (vis u (n % 12) (i,0)) (sth u i n)
    (L (u + n % 12)) (M (u + n % 12))
  stepO : ∀ n, res c u (0,0) (n+1) = (res c u (0,0) n + vis u (n % 12) (0,0)) % 4
  stepY : ∀ n, res c u (i,0) (n+1) = (res c u (i,0) n + vis u (n % 12) (i,0)) % 4
  pair : ∀ n, n % 2 = 1 → sth u i (n+1) = sth u i n
  loops : ∀ t, (WestLoopAt t ∨ EastLoopAt t) → L t ∨ M t

private theorem res_period (c u : Nat) (x : Cell) (n : Nat) : res c u x (n+12) = res c u x n := by
  unfold res
  rw [Nat.add_mod_right]

private theorem sth_period (u : Nat) (i : Int) (n : Nat) : sth u i (n+12) = sth u i n := by
  unfold sth
  rw [Nat.add_mod_right]

/-- The update of a cell whose symbol after twelve laps is the initial one, including the join. -/
private theorem res_step (c u : Nat) (x : Cell)
    (hx : lapIter (u+12) Parity.blank x = lapIter u Parity.blank x) (n : Nat) :
    res c u x (n+1) = (res c u x n + vis u (n % 12) x) % 4 := by
  have key : (lapIter (u + (n+1) % 12) Parity.blank x).val =
      ((lapIter (u + n % 12) Parity.blank x).val + vis u (n % 12) x) % 4 := by
    have st := congrArg Fin.val (symbol_step u (n % 12) x)
    rw [val_step] at st
    rw [← st]
    by_cases h : n % 12 = 11
    · rw [h, show (n+1) % 12 = 0 by omega]
      exact congrArg Fin.val hx.symm
    · rw [show (n+1) % 12 = n % 12 + 1 by omega]
  unfold res
  omega

/-- The mirror pairs of the window that starts at an odd stage; the pair at 11 is closed by the tiling at `u + 12`. -/
private theorem sth_pair (u : Nat) (hu : u % 2 = 1) (i : Int)
    (ht : tiling (lapIter (u+12) Parity.blank) = tiling (lapIter u Parity.blank)) (n : Nat) (hn : n % 2 = 1) :
    sth u i (n+1) = sth u i n := by
  have hm : OnGamma (lapIter (u + n % 12) Parity.blank) ⟨(i,0),Side.south⟩ ↔
      OnGamma (lapIter (u + (n % 12 + 1)) Parity.blank) ⟨(i,0),Side.south⟩ :=
    mirror_pairing (u + n % 12) (by omega) i
  have he : ind u (n % 12 + 1) ⟨(i,0),Side.south⟩ = ind u (n % 12) ⟨(i,0),Side.south⟩ := by
    have h1 := ind_one_iff u (n % 12) ⟨(i,0),Side.south⟩
    have h2 := ind_one_iff u (n % 12 + 1) ⟨(i,0),Side.south⟩
    have l1 := ind_le_one u (n % 12) ⟨(i,0),Side.south⟩
    have l2 := ind_le_one u (n % 12 + 1) ⟨(i,0),Side.south⟩
    have h3 := h1.trans (hm.trans h2.symm)
    omega
  unfold sth
  rw [← he]
  by_cases h : n % 12 = 11
  · rw [h, show (n+1) % 12 = 0 by omega]
    show gammaIndicator (lapIter u Parity.blank) _ = gammaIndicator (lapIter (u+12) Parity.blank) _
    unfold gammaIndicator OnGamma
    rw [ht]
  · rw [show (n+1) % 12 = n % 12 + 1 by omega]

/-- The frame of a neighbour without outward use, with its visit total and its south weight. -/
private theorem frame_exists (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i : Int) (L : Nat → Prop) (hz : TwelveUnusedOutward u v i L) :
    (∃ (c : Nat) (M : Nat → Prop), Frame c u i L M) ∧
    visitTotal u v (i,0) = 8 ∧ edgeWeight u v ⟨(i,0),Side.south⟩ = 4 := by
  have hle := Nat.le_of_lt huv
  obtain ⟨cw, ce, -⟩ := twelve_lap_origin_counts u v hu hv huv h12 h
  have ht : tiling (lapIter v Parity.blank) = tiling (lapIter u Parity.blank) := by
    funext x
    rw [tiling_apply, tiling_apply, h.2.1 x]
  have off : ∀ j : Int, ¬ returnMask u v (j,0) → lapIter v Parity.blank (j,0) = lapIter u Parity.blank (j,0) := by
    intro j hj
    rw [field_eq_toggle u v hu hv h]
    exact toggleOn_of_not _ hj
  have fO := off 0 fun hx => (mask_ne u v hu hv h 0 hx).1 rfl
  have fW := off (-1) fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl
  have fE := off 1 fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl
  have vt := visitTotal_eq_east_add_west hle (i,0)
  rcases hz with ⟨rfl, rfl, h0⟩ | ⟨rfl, rfl, h0⟩
  · have hc := west_neighbour_counts u v hle fW
    have hp := west_paired_outward_bound u v hu hv huv h
    have hs : edgeWeight u v ⟨(-1,0),Side.east⟩ = edgeWeight u v ⟨(0,0),Side.west⟩ := edgeWeight_east_west u v (-1)
    refine ⟨⟨0, EastLoopAt, ?_⟩, by omega, by omega⟩
    rw [edgeWeight_eq u v hle] at h0
    have hi := indSum_zero_terms u _ (v-u) h0
    subst h12
    exact ⟨fun n => west_lap u (n % 12) (hi _ (by omega)), res_step 0 u _ fO, res_step 0 u _ fW,
      sth_pair u hu (-1) ht, fun _ g => g⟩
  · have hc := east_neighbour_counts u v hle fE
    have hp := east_paired_outward_bound u v hu hv huv h
    have hs : edgeWeight u v ⟨(0,0),Side.east⟩ = edgeWeight u v ⟨(1,0),Side.west⟩ := edgeWeight_east_west u v 0
    refine ⟨⟨2, WestLoopAt, ?_⟩, by omega, by omega⟩
    rw [edgeWeight_eq u v hle] at h0
    have hi := indSum_zero_terms u _ (v-u) h0
    subst h12
    exact ⟨fun n => east_lap u (n % 12) (hi _ (by omega)), res_step 2 u _ fO, res_step 2 u _ fE,
      sth_pair u hu 1 ht, fun _ g => g.symm⟩

/-- One slot: no south use, or a south use with one visit in the block of B. -/
private theorem use_cases {q w s : Nat} (hw : w ≤ 1) (h1 : q < 2 → s = w) (h2 : 2 ≤ q → s = 0) :
    s = 0 ∨ (s = 1 ∧ q < 2 ∧ w = 1) := by omega

/-- Two single visits that start in the block of B leave it. -/
private theorem three_residues {q0 q1 q2 w0 w1 : Nat} (h0 : q0 < 2) (h2 : q2 < 2) (e0 : w0 = 1) (e1 : w1 = 1)
    (s0 : q1 = (q0 + w0) % 4) (s1 : q2 = (q1 + w1) % 4) : False := by omega

/-- No three cyclically consecutive south uses at `(i, 0)`. -/
private theorem no_three {c u : Nat} {i : Int} {L M : Nat → Prop} (F : Frame c u i L M) (n : Nat) :
    sth u i n + sth u i (n+1) + sth u i (n+2) ≤ 2 := by
  have key : ∀ k, sth u i k = 0 ∨ (sth u i k = 1 ∧ res c u (i,0) k < 2 ∧ vis u (k % 12) (i,0) = 1) := by
    intro k
    obtain ⟨⟨-, hw, -, -, -, h1, h2, -⟩, -, -⟩ := F.lap k
    exact use_cases hw h1 h2
  rcases key n with e0 | ⟨e0, q0, w0⟩ <;> rcases key (n+1) with e1 | ⟨e1, -, w1⟩ <;>
    rcases key (n+2) with e2 | ⟨e2, q2, -⟩ <;> rw [e0, e1, e2] <;> try decide
  exact (three_residues q0 q2 w0 w1 (F.stepY n) (F.stepY (n+1))).elim

/-! ## Two pairs among six -/

/-- Two units on a cycle of six places, never on adjacent ones. -/
private theorem two_of_six {a b c d e f : Nat} (h1 : a + b ≤ 1) (h2 : b + c ≤ 1) (h3 : c + d ≤ 1) (h4 : d + e ≤ 1)
    (h5 : e + f ≤ 1) (h6 : f + a ≤ 1) (hs : a + b + c + d + e + f = 2) :
    (a = 1 ∧ c = 1) ∨ (a = 1 ∧ d = 1) ∨ (a = 1 ∧ e = 1) ∨ (b = 1 ∧ d = 1) ∨ (b = 1 ∧ e = 1) ∨ (b = 1 ∧ f = 1) ∨
    (c = 1 ∧ e = 1) ∨ (c = 1 ∧ f = 1) ∨ (d = 1 ∧ f = 1) := by
  rcases (show a = 0 ∨ a = 1 by omega) with ha | ha <;> rcases (show b = 0 ∨ b = 1 by omega) with hb | hb <;>
    rcases (show c = 0 ∨ c = 1 by omega) with hc | hc <;> rcases (show d = 0 ∨ d = 1 by omega) with hd | hd <;>
    rcases (show e = 0 ∨ e = 1 by omega) with he | he <;> subst ha hb hc hd he <;> omega

/-- The twelve slots, sorted into the four of the two pairs and the other eight. -/
private theorem cover (s : Nat → Nat) (a b : Nat)
    (hz : ∀ k : Nat, k < 12 → s k = if k = a ∨ k = (a+1) % 12 ∨ k = b ∨ k = (b+1) % 12 then 1 else 0) :
    ∀ k : Nat, k < 12 → (s k = 1 ↔ k = a ∨ k = (a+1) % 12 ∨ k = b ∨ k = (b+1) % 12) := by
  intro k hk
  have h := hz k hk
  split at h
  · next g => exact ⟨fun _ => g, fun _ => h⟩
  · next g => exact ⟨fun e => by omega, fun e => absurd e g⟩

private theorem slot_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
    (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) : ∀ k : Nat, k < 12 → P k
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6 | 7, _ => h7
  | 8, _ => h8 | 9, _ => h9 | 10, _ => h10 | 11, _ => h11
  | n + 12, h => absurd h (by omega)

/-- Six cyclic pairs with total weight four and no three consecutive uses: the starts of the two used pairs. -/
private theorem two_pairs (s : Nat → Nat) (h1 : ∀ n, s n ≤ 1) (hp : ∀ n, n % 2 = 1 → s (n+1) = s n)
    (hc : ∀ n, s (n+12) = s n) (h3 : ∀ n, s n + s (n+1) + s (n+2) ≤ 2)
    (hs : s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 + s 10 + s 11 = 4) :
    ∃ a b : Nat, a < b ∧ b < 12 ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ a + 4 ≤ b ∧ b ≤ a + 8 ∧
      ∀ k : Nat, k < 12 → (s k = 1 ↔ k = a ∨ k = (a+1) % 12 ∨ k = b ∨ k = (b+1) % 12) := by
  have p2 : s 2 = s 1 := hp 1 (by decide)
  have p4 : s 4 = s 3 := hp 3 (by decide)
  have p6 : s 6 = s 5 := hp 5 (by decide)
  have p8 : s 8 = s 7 := hp 7 (by decide)
  have p10 : s 10 = s 9 := hp 9 (by decide)
  have p0 : s 0 = s 11 := (hc 0).symm.trans (hp 11 (by decide))
  have adj : ∀ n, n % 2 = 1 → s n + s (n+2) ≤ 1 := fun n hn => by
    have := h3 n
    have := hp n hn
    have := h1 (n+2)
    omega
  have t1 : s 1 + s 3 ≤ 1 := adj 1 (by decide)
  have t3 : s 3 + s 5 ≤ 1 := adj 3 (by decide)
  have t5 : s 5 + s 7 ≤ 1 := adj 5 (by decide)
  have t7 : s 7 + s 9 ≤ 1 := adj 7 (by decide)
  have t9 : s 9 + s 11 ≤ 1 := adj 9 (by decide)
  have t11 : s 11 + s 1 ≤ 1 := by
    have e : s 13 = s 1 := hc 1
    have g : s 11 + s 13 ≤ 1 := adj 11 (by decide)
    omega
  have ht := two_of_six t1 t3 t5 t7 t9 t11 (by omega)
  clear h1 hp hc h3 adj
  rcases ht with ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩
  · refine ⟨1, 5, by decide, by decide, by decide, by decide, by decide, by decide,
      cover s 1 5 (slot_cases ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, or_false, or_true, ite_true, ite_false] <;> omega
  · refine ⟨1, 7, by decide, by decide, by decide, by decide, by decide, by decide,
      cover s 1 7 (slot_cases ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, or_false, or_true, ite_true, ite_false] <;> omega
  · refine ⟨1, 9, by decide, by decide, by decide, by decide, by decide, by decide,
      cover s 1 9 (slot_cases ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, or_false, or_true, ite_true, ite_false] <;> omega
  · refine ⟨3, 7, by decide, by decide, by decide, by decide, by decide, by decide,
      cover s 3 7 (slot_cases ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, or_false, or_true, ite_true, ite_false] <;> omega
  · refine ⟨3, 9, by decide, by decide, by decide, by decide, by decide, by decide,
      cover s 3 9 (slot_cases ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, or_false, or_true, ite_true, ite_false] <;> omega
  · refine ⟨3, 11, by decide, by decide, by decide, by decide, by decide, by decide,
      cover s 3 11 (slot_cases ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, or_false, or_true, ite_true, ite_false] <;> omega
  · refine ⟨5, 9, by decide, by decide, by decide, by decide, by decide, by decide,
      cover s 5 9 (slot_cases ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, or_false, or_true, ite_true, ite_false] <;> omega
  · refine ⟨5, 11, by decide, by decide, by decide, by decide, by decide, by decide,
      cover s 5 11 (slot_cases ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, or_false, or_true, ite_true, ite_false] <;> omega
  · refine ⟨7, 11, by decide, by decide, by decide, by decide, by decide, by decide,
      cover s 7 11 (slot_cases ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, or_false, or_true, ite_true, ite_false] <;> omega

/-! ## Residues around a used pair -/

/-- Two consecutive south uses at `(i, 0)` start at its residue 0. -/
private theorem pair_residues {q0 q1 q2 w0 w1 : Nat} (h0 : q0 < 2) (h1 : q1 < 2) (e0 : w0 = 1) (e1 : w1 = 1)
    (s0 : q1 = (q0 + w0) % 4) (s1 : q2 = (q1 + w1) % 4) : q0 = 0 ∧ q2 = 2 := by omega

/-- A double visit to the origin facing away, then a single visit: the origin still faces B afterwards. -/
private theorem double_first {p0 p1 p2 m0 m1 : Nat} (h0 : 2 ≤ p0) (b0 : p0 < 4) (d0 : m0 = 2) (ev : m0 = 2 → p0 % 2 = 0)
    (s0 : p1 = (p0 + m0) % 4) (l1 : p1 < 2 → m1 = 1) (s1 : p2 = (p1 + m1) % 4) : p1 < 2 ∧ p2 < 2 := by omega

/-- A single visit to the origin facing B, then a double one facing away: the origin faced B before, and `(i, 0)` did not have
its residue in the block of B. -/
private theorem double_second {p0 p1 p3 q3 m0 m3 w3 : Nat} (h0 : p0 < 2) (d0 : m0 = 1) (s0 : p1 = (p0 + m0) % 4)
    (h1 : 2 ≤ p1) (b3 : p3 < 4) (m : m3 = 1 ∨ m3 = 2) (ev : m3 = 2 → p3 % 2 = 0) (s3 : p0 = (p3 + m3) % 4)
    (w : p3 < 2 → w3 = 1) (c3 : q3 < 4) (t3 : 0 = (q3 + w3) % 4) : p3 < 2 ∧ 2 ≤ q3 := by omega

/-! ## The four results -/

/-- **South pairs.** A neighbour of the origin without outward use has eight visits, at most one per lap, and four south uses.
Each loop on its side uses its south side, and the four uses form two cyclic mirror pairs that are not adjacent. -/
theorem twelve_lap_south_pairs (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i : Int) (L : Nat → Prop) (hz : TwelveUnusedOutward u v i L) :
    visitTotal u v (i,0) = 8 ∧
    (∀ k : Nat, k < 12 → visitCount (lapIter (u+k) Parity.blank) (i,0) ≤ 1) ∧
    edgeWeight u v ⟨(i,0),Side.south⟩ = 4 ∧
    (∀ k : Nat, k < 12 → L (u+k) →
      OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.south⟩) ∧
    ∃ a b : Nat, TwelveSouthPairs u i a b := by
  obtain ⟨⟨c, M, F⟩, hvis, hsouth⟩ := frame_exists u v hu hv huv h12 h i L hz
  have use : ∀ k, k < 12 → (sth u i k = 1 ↔ OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.south⟩) := by
    intro k hk
    unfold sth
    rw [Nat.mod_eq_of_lt hk]
    exact ind_one_iff u k _
  refine ⟨hvis, fun k hk => ?_, hsouth, fun k hk hl => ?_, ?_⟩
  · have a := (F.lap k).1.2.1
    rw [Nat.mod_eq_of_lt hk] at a
    exact a
  · obtain ⟨a, hL, -⟩ := F.lap k
    rw [Nat.mod_eq_of_lt hk] at hL
    have := hL.mp hl
    exact (use k hk).mp (by omega)
  · rw [edgeWeight_eq u v (Nat.le_of_lt huv), show v - u = 12 by omega] at hsouth
    have hsum : 0 + sth u i 0 + sth u i 1 + sth u i 2 + sth u i 3 + sth u i 4 + sth u i 5 + sth u i 6 + sth u i 7 +
        sth u i 8 + sth u i 9 + sth u i 10 + sth u i 11 = 4 := hsouth
    obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩ := two_pairs (sth u i) (fun n => ind_le_one u (n % 12) _) F.pair
      (sth_period u i) (no_three F) (by omega)
    exact ⟨a, b, h1, h2, h3, h4, h5, h6, fun k hk => (use k hk).symm.trans (h7 k hk)⟩

/-- **Loop isolation.** At a neighbour of the origin without outward use, every used cyclic pair has the loop of that side on
both of its slots, or on exactly one slot whose two cyclic neighbours have no loop of either orientation. -/
theorem twelve_lap_loop_isolation (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i : Int) (L : Nat → Prop) (hz : TwelveUnusedOutward u v i L)
    (a : Nat) (ha : a < 12) (hodd : a % 2 = 1)
    (hs : OnGamma (lapIter (u+a) Parity.blank) ⟨(i,0),Side.south⟩) :
    TwelveLoopPair u L a := by
  obtain ⟨⟨c, M, F⟩, -, -⟩ := frame_exists u v hu hv huv h12 h i L hz
  have s0 : sth u i a = 1 := by
    unfold sth
    rw [Nat.mod_eq_of_lt ha]
    exact (ind_one_iff u a _).mpr hs
  have s1 := (F.pair a hodd).trans s0
  -- A slot at which O is double, or at which O faces B and `(i, 0)` does not, has no loop.
  have none : ∀ n, ¬ (res c u (0,0) n < 2 ∧ res c u (i,0) n < 2) →
      (res c u (0,0) n < 2 ∨ vis u (n % 12) (0,0) = 2) →
      ¬ (WestLoopAt (u + n % 12) ∨ EastLoopAt (u + n % 12)) := by
    intro n h1 h2 g
    obtain ⟨-, hL, hM⟩ := F.lap n
    rcases F.loops _ g with g | g
    · exact h1 (hL.mp g)
    · have := hM g
      omega
  obtain ⟨⟨-, -, ev0, -, dm0, sw0, sz0, sl0⟩, L0, -⟩ := F.lap a
  obtain ⟨⟨-, -, -, -, dm1, sw1, sz1, sl1⟩, L1, -⟩ := F.lap (a+1)
  obtain ⟨⟨hm3, -, ev3, hw3, -⟩, -, -⟩ := F.lap (a+11)
  have o3 : res c u (0,0) (a+12) = _ := F.stepO (a+11)
  have y3 : res c u (i,0) (a+12) = _ := F.stepY (a+11)
  rw [res_period] at o3 y3
  have lt4 : ∀ x n, res c u x n < 4 := fun _ _ => Nat.mod_lt _ (by decide)
  have q0 : res c u (i,0) a < 2 := Nat.lt_of_not_le fun g => by have := sz0 g; omega
  have q1 : res c u (i,0) (a+1) < 2 := Nat.lt_of_not_le fun g => by have := sz1 g; omega
  have w0 := (sw0 q0).symm.trans s0
  have w1 := (sw1 q1).symm.trans s1
  obtain ⟨z0, z2⟩ := pair_residues q0 q1 w0 w1 (F.stepY a) (F.stepY (a+1))
  have e1 : ((a+1) % 12 + 11) % 12 = a % 12 := by omega
  have e2 : ((a+1) % 12 + 1) % 12 = (a+2) % 12 := by omega
  have e0 : u + a = u + a % 12 := by rw [Nat.mod_eq_of_lt ha]
  unfold TwelveLoopPair TwelveLoopIsolated
  rw [e1, e2, e0]
  by_cases p0 : res c u (0,0) a < 2
  · have l0 := L0.mpr ⟨p0, q0⟩
    by_cases p1 : res c u (0,0) (a+1) < 2
    · exact Or.inl ⟨l0, L1.mpr ⟨p1, q1⟩⟩
    · have p1' := Nat.le_of_not_lt p1
      have d1 := dm1 p1'
      rw [w1] at d1
      obtain ⟨p3, q3⟩ := double_second p0 (sl0 p0 q0) (F.stepO a) p1' (lt4 _ _) hm3 ev3 o3 hw3 (lt4 _ _) (z0.symm.trans y3)
      exact Or.inr (Or.inl ⟨l0, fun g => p1 (L1.mp g).1, none (a+11) (fun g => Nat.not_lt_of_le q3 g.2) (Or.inl p3),
        none (a+1) (fun g => p1 g.1) (Or.inr d1)⟩)
  · have p0' := Nat.le_of_not_lt p0
    have d0 := dm0 p0'
    rw [w0] at d0
    obtain ⟨p1, p2⟩ := double_first p0' (lt4 _ _) d0 ev0 (F.stepO a) (fun g => sl1 g q1) (F.stepO (a+1))
    exact Or.inr (Or.inr ⟨fun g => p0 (L0.mp g).1, L1.mpr ⟨p1, q1⟩, none a (fun g => p0 g.1) (Or.inr d0),
      none (a+2) (fun g => Nat.not_lt_of_le (Nat.le_of_eq z2.symm) g.2) (Or.inl p2)⟩)

/-- **Disjoint neighbourhoods.** The four cyclic slots from one before to two after the start of a pair are disjoint for the
two pairs. This uses only the spacing of the starts. -/
theorem twelve_pair_neighbourhoods_disjoint (u : Nat) (i : Int) (a b : Nat) (hp : TwelveSouthPairs u i a b)
    (r s : Nat) (hr : r < 4) (hs : s < 4) :
    (a+11+r) % 12 ≠ (b+11+s) % 12 := by
  obtain ⟨h1, h2, -, -, h5, h6, -⟩ := hp
  omega

/-- **Cyclic pairs.** At separation twelve some neighbour of the origin has no outward use. Its south uses form two cyclic
pairs, they include every loop on its side, and both pairs satisfy the alternative of `TwelveLoopPair`. -/
theorem twelve_lap_cyclic_pairs (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v) :
    ∃ (i : Int) (L : Nat → Prop) (a b : Nat),
      TwelveUnusedOutward u v i L ∧ TwelveSouthPairs u i a b ∧
      (∀ k : Nat, k < 12 → L (u+k) →
        OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.south⟩) ∧
      TwelveLoopPair u L a ∧ TwelveLoopPair u L b := by
  have key : ∀ (i : Int) (L : Nat → Prop), TwelveUnusedOutward u v i L →
      ∃ (i : Int) (L : Nat → Prop) (a b : Nat),
        TwelveUnusedOutward u v i L ∧ TwelveSouthPairs u i a b ∧
        (∀ k : Nat, k < 12 → L (u+k) →
          OnGamma (lapIter (u+k) Parity.blank) ⟨(i,0),Side.south⟩) ∧
        TwelveLoopPair u L a ∧ TwelveLoopPair u L b := by
    intro i L hz
    obtain ⟨-, -, -, hl, a, b, hp⟩ := twelve_lap_south_pairs u v hu hv huv h12 h i L hz
    have hp' := hp
    obtain ⟨hab, hb, oa, ob, -, -, hiff⟩ := hp'
    have ha : a < 12 := by omega
    exact ⟨i, L, a, b, hz, hp, hl,
      twelve_lap_loop_isolation u v hu hv huv h12 h i L hz a ha oa ((hiff a ha).mpr (Or.inl rfl)),
      twelve_lap_loop_isolation u v hu hv huv h12 h i L hz b hb ob ((hiff b hb).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩
  rcases (twelve_lap_neighbour_bound u v hu hv huv h12 h).2 with h0 | h0
  · exact key (-1) WestLoopAt (Or.inl ⟨rfl, rfl, h0⟩)
  · exact key 1 EastLoopAt (Or.inr ⟨rfl, rfl, h0⟩)

end TurmiteLean.Highways.PlateauTwelveLap
