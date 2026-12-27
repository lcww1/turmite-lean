import TurmiteLean.Highways.PlateauSixteenLap.BoundaryOrder

/-!
# Eight single visits at the first large neighbour and the order A A B B A A B B

**Conventions.** Tallies count laps t of half-open intervals. The boundaries L < R of `CrossingBoundaries` are ordered as
integers, on either ray. A is the boundary crossed by the first two active laps and B is the other one. The large column i
is adjacent to A on the side of B, and m is the side pointing from A to i. The rank of a lap s of [u, v) is the number of
active laps in [u, s).

**Results.** Let u < v be odd returns with equal data, v = u + 16 and origin weights of sum 16.
* `eight_active_slots`: the ranks of the active laps are 0, ..., 7. Each occurs, and ranks strictly increase in time.
* `first_column_visits`: (i, 0) has a single visit on each of the eight active laps and none on the other laps. At u its
  symbol is even and its tile pairs north with the side facing A.
* `first_column_phase`: the rank of a lap s, active or not, is the number of visits to (i, 0) during [u, s). The rank modulo
  four fixes the north mate at s.
* `forced_crossing_order` places the unique active crossing at A on ranks 0, 1, 4, 5 and at B on ranks 2, 3, 6, 7.
* `first_boundary_order` derives the first active pair, its orientation, the eight visits and the active crossing order.

**Scope.** The results are necessary conditions on a hypothetical pair of returns; it is not shown that such a pair exists,
nor that none exists. L + 1 = R - 1 is allowed. It is not claimed which of L and R is crossed first, nor that active laps are
consecutive in time. Only the large column next to A is treated. No stage is evaluated.

**Route.** The first two active laps are single visits to (i, 0) with equal rotors, so the symbol before them, which is the
symbol at u, is even. Seven visits from an even symbol would change the rotor between u and v. Hence there are eight visits,
at most one on each of the eight active laps. The rotor then changes after every second active lap.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- A is one boundary and B the other. The column i is adjacent to A towards B, and m points from A to i. -/
def BoundaryLayout (L R A B i : Int) (m : Side) : Prop :=
  (A = L ∧ B = R ∧ i = L+1 ∧ m = Side.east) ∨
  (A = R ∧ B = L ∧ i = R-1 ∧ m = Side.west)

/-- The large column i has eight single visits in [u, v), exactly on the active laps, all through north. At u the symbol of
(i, 0) is even and north is paired with the side opposite to m. -/
def FirstColumnVisits (u v : Nat) (i : Int) (m : Side) : Prop :=
  LargeColumn u v i ∧
  (lapIter u Parity.blank (i,0)).val % 2 = 0 ∧
  (tiling (lapIter u Parity.blank) (i,0)).mate Side.north = m.opposite ∧
  visitTotal u v (i,0) = 8 ∧ edgeWeight u v ⟨(i,0),Side.north⟩ = 8 ∧
  ∀ s : Nat, u ≤ s → s < v →
    (visitCount (lapIter s Parity.blank) (i,0) = 1 ↔ ActiveLap s) ∧
    (visitCount (lapIter s Parity.blank) (i,0) = 0 ↔ ¬ ActiveLap s) ∧
    (OnGamma (lapIter s Parity.blank) ⟨(i,0),Side.north⟩ ↔ ActiveLap s)

/-- The window [u, v) has eight active laps. Their ranks are exactly 0, ..., 7 and strictly increase in time. -/
def EightActiveSlots (u v : Nat) : Prop :=
  lapTally u ActiveLap (v-u) = 8 ∧
  (∀ k : Nat, k < 8 → ∃ s : Nat, u ≤ s ∧ s < v ∧ ActiveLap s ∧ lapTally u ActiveLap (s-u) = k) ∧
  (∀ s : Nat, u ≤ s → s < v → ActiveLap s → lapTally u ActiveLap (s-u) < 8) ∧
  ∀ s r : Nat, u ≤ s → s < r → r < v → ActiveLap s →
    lapTally u ActiveLap (s-u) < lapTally u ActiveLap (r-u)

/-- The active crossing columns in [u, v) are A A B B A A B B. Every lap also crosses at column zero. -/
def AABBAABB (u v : Nat) (A B : Int) : Prop :=
  A ≠ B ∧ EightActiveSlots u v ∧
  ∀ s : Nat, u ≤ s → s < v → ActiveLap s →
    ∀ z : Int, ActiveCrossing s z ↔
      z = (if lapTally u ActiveLap (s-u) % 4 < 2 then A else B)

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

private theorem lapTally_none (u : Nat) (P : Nat → Prop) : ∀ n, (∀ k, k < n → ¬ P (u+k)) → lapTally u P n = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [lapTally_step, bit_zero (h n (Nat.lt_succ_self n)), ih fun k hk => h k (Nat.lt_succ_of_lt hk)]

private theorem lapTally_grow (u : Nat) (P : Nat → Prop) (n : Nat) : ∀ j, lapTally u P n ≤ lapTally u P (n+j) := by
  intro j
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have e := lapTally_step u P (n+j)
    rw [← Nat.add_assoc]
    omega

/-- A lap of the tally raises every later prefix. -/
private theorem lapTally_strict (u : Nat) (P : Nat → Prop) (n k : Nat) (hnk : n < k) (hP : P (u+n)) :
    lapTally u P n < lapTally u P k := by
  have h1 := lapTally_step u P n
  have h2 := lapTally_grow u P (n+1) (k-(n+1))
  rw [bit_one hP] at h1
  rw [Nat.add_sub_cancel' (show n + 1 ≤ k from hnk)] at h2
  omega

/-- Every value below the tally is the rank of a lap of the tally. -/
private theorem lapTally_index (u : Nat) (P : Nat → Prop) : ∀ n k, k < lapTally u P n →
    ∃ j, j < n ∧ P (u+j) ∧ lapTally u P j = k := by
  intro n
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro k hk
    by_cases hlt : k < lapTally u P n
    · obtain ⟨j, hj, hP, e⟩ := ih k hlt
      exact ⟨j, Nat.lt_succ_of_lt hj, hP, e⟩
    · rw [lapTally_step] at hk
      by_cases hP : P (u+n)
      · rw [bit_one hP] at hk
        exact ⟨n, Nat.lt_succ_self n, hP, by omega⟩
      · rw [bit_zero hP] at hk
        omega

/-- **Ranks.** The ranks of the eight active laps are 0, ..., 7 and strictly increase in time. -/
theorem eight_active_slots (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16) :
    EightActiveSlots u v := by
  have h8 := (eight_active_laps u v hu hv huv h16 h hW).1
  have strict : ∀ s r : Nat, u ≤ s → s < r → ActiveLap s →
      lapTally u ActiveLap (s-u) < lapTally u ActiveLap (r-u) := by
    intro s r hs hsr ha
    exact lapTally_strict u ActiveLap (s-u) (r-u) (by omega) (by rw [Nat.add_sub_cancel' hs]; exact ha)
  refine ⟨h8, fun k hk => ?_, fun s hs hsv ha => ?_, fun s r hs hsr _ ha => strict s r hs hsr ha⟩
  · obtain ⟨j, hj, ha, e⟩ := lapTally_index u ActiveLap (v-u) k (by omega)
    exact ⟨u+j, by omega, by omega, ha, by rw [Nat.add_sub_cancel_left]; exact e⟩
  · have := strict s v hs hsv ha
    omega

/-! ## Rotors and tiles -/

private theorem rotor_block {a b : Symbol} (h : rotorOf a = rotorOf b) : a.val < 2 ↔ b.val < 2 := by
  revert a b; decide

private theorem tile_split (T : Tile) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    T.mate Side.north = m.opposite ∨ (T.mate Side.north = m ∧ T.mate Side.south = m.opposite) := by
  rcases hm with rfl | rfl <;> cases T <;> decide

private theorem north_mate_rotor (col : Bool) (r r' : Rotor)
    (h : (Tile.ofRotor col r).mate Side.north = (Tile.ofRotor col r').mate Side.north) : r = r' := by
  revert h
  cases col <;> cases r <;> cases r' <;> decide

private theorem north_mate_switch (col : Bool) (r r' : Rotor) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hne : r' ≠ r) (h : (Tile.ofRotor col r).mate Side.north = m.opposite) :
    (Tile.ofRotor col r').mate Side.north = m := by
  revert hne h
  rcases hm with rfl | rfl <;> cases col <;> cases r <;> cases r' <;> decide

/-! ## Visits at a nonzero even column -/

/-- A lap makes at most one visit to (i, 0), and visits it exactly when it uses north. -/
private theorem even_visit (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) (s : Nat) :
    (visitCount (lapIter s Parity.blank) (i,0) = 0 ∧ ¬ OnGamma (lapIter s Parity.blank) ⟨(i,0),Side.north⟩) ∨
    (visitCount (lapIter s Parity.blank) (i,0) = 1 ∧ OnGamma (lapIter s Parity.blank) ⟨(i,0),Side.north⟩) := by
  have h1 : ind s 0 ⟨(i,0),Side.north⟩ + ind s 0 ⟨(i,0),Side.south⟩ =
      visitCount (lapIter s Parity.blank) (i,0) := ind_ns s 0 (i,0)
  have h2 := even_south_zero s 0 i hi hne
  by_cases g : OnGamma (lapIter s Parity.blank) ⟨(i,0),Side.north⟩
  · have := (ind_one_iff s 0 ⟨(i,0),Side.north⟩).mpr g
    exact Or.inr ⟨by omega, g⟩
  · have := (ind_zero_iff s 0 ⟨(i,0),Side.north⟩).mpr g
    exact Or.inl ⟨by omega, g⟩

/-- A lap using the side opposite to m at (i, 0) pairs it with north. -/
private theorem even_mate (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (s : Nat) (hg : OnGamma (lapIter s Parity.blank) ⟨(i,0),m.opposite⟩) :
    (tiling (lapIter s Parity.blank) (i,0)).mate Side.north = m.opposite ∧
    visitCount (lapIter s Parity.blank) (i,0) = 1 := by
  constructor
  · rcases tile_split (tiling (lapIter s Parity.blank) (i,0)) m hm with e | ⟨-, e⟩
    · exact e
    · exfalso
      have hS := onGamma_mate (lapIter s Parity.blank) (i,0) Side.south
      rw [e] at hS
      exact (ind_zero_iff s 0 ⟨(i,0),Side.south⟩).mp (even_south_zero s 0 i hi hne) (hS.mp hg)
  · rcases even_visit i hi hne s with ⟨e, -⟩ | ⟨e, -⟩
    · exact absurd hg ((visitCount_zero_iff _ _).mp e _)
    · exact e

/-- If each visit count is at most the contribution to the tally, the visit total grows at most as fast as the tally. -/
private theorem visit_growth (u N : Nat) (P : Nat → Prop) (x : Cell)
    (hle : ∀ k, k < N → visitCount (lapIter (u+k) Parity.blank) x ≤ bit P (u+k)) (n : Nat) :
    ∀ j, n + j ≤ N → blankVisitTotal (u+(n+j)) x + lapTally u P n ≤ blankVisitTotal (u+n) x + lapTally u P (n+j) := by
  intro j
  induction j with
  | zero => intro _; exact Nat.le_refl _
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hle (n+j) (by omega)
    have h3 := TurmiteLean.Parity.blankVisitTotal_succ (u+(n+j)) x
    have h4 := lapTally_step u P (n+j)
    show blankVisitTotal (u+(n+j)+1) x + _ ≤ _ + lapTally u P (n+j+1)
    omega

/-! ## The first large neighbour -/

private theorem layout_site {L R A B i : Int} {m : Side} (hl : BoundaryLayout L R A B i m) :
    BoundarySite L R A m ∧ (m = Side.east ∨ m = Side.west) := by
  rcases hl with ⟨e, -, -, e'⟩ | ⟨e, -, -, e'⟩
  · exact ⟨Or.inl ⟨e, e'⟩, Or.inl e'⟩
  · exact ⟨Or.inr ⟨e, e'⟩, Or.inr e'⟩

private theorem layout_large {u v : Nat} {L R A B i : Int} {m : Side} (hb : CrossingBoundaries u v L R)
    (hl : BoundaryLayout L R A B i m) : LargeColumn u v i := by
  obtain ⟨-, -, -, -, lL, lR, -⟩ := hb
  rcases hl with ⟨-, -, e, -⟩ | ⟨-, -, e, -⟩
  · rw [e]; exact lL
  · rw [e]; exact lR

/-- The side m of A and the side of i facing A are the two halves of one lattice edge. -/
private theorem layout_cross {L R A B i : Int} {m : Side} (hl : BoundaryLayout L R A B i m) (σ : SymbolField)
    (hg : OnGamma σ ⟨(A,0),m⟩) : OnGamma σ ⟨(i,0),m.opposite⟩ := by
  rcases hl with ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩
  · exact (onGamma_cross σ ⟨(A,0),Side.east⟩).mpr hg
  · exact (onGamma_cross σ ⟨(A,0),Side.west⟩).mpr hg

/-- The state at u, the eight visits, and the visit total at every prefix of the window. -/
private theorem column_prefix (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (t : Nat) (A B i : Int) (m : Side)
    (hf : FirstActivePair u v t A) (hl : BoundaryLayout L R A B i m) :
    (lapIter u Parity.blank (i,0)).val % 2 = 0 ∧
    (tiling (lapIter u Parity.blank) (i,0)).mate Side.north = m.opposite ∧
    visitTotal u v (i,0) = 8 ∧ edgeWeight u v ⟨(i,0),Side.north⟩ = 8 ∧
    ∀ n, n ≤ v - u → blankVisitTotal (u+n) (i,0) = blankVisitTotal u (i,0) + lapTally u ActiveLap n := by
  obtain ⟨hz, hm⟩ := layout_site hl
  obtain ⟨hne, hi, h7⟩ := layout_large hb hl
  obtain ⟨hut, -, htv, hmin, a0, a1, -, -⟩ := hf
  obtain ⟨d, -, -, -, -, -, hp⟩ := boundary_unique_double u v hu hv huv h16 h hW L R hb A m hz
  have hle := Nat.le_of_lt huv
  have h8 := (eight_active_laps u v hu hv huv h16 h hW).1
  -- a visit occurs only on an active lap
  have hbit : ∀ k, k < v - u → visitCount (lapIter (u+k) Parity.blank) (i,0) ≤ bit ActiveLap (u+k) := by
    intro k hk
    by_cases ha : ActiveLap (u+k)
    · rw [bit_one ha]
      rcases even_visit i hi hne (u+k) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    · have e := (sixteen_inactive_loops u v hu hv huv h16 h hW (u+k) (by omega) (by omega)).2.2.2 ha (i,0)
        (Or.inr ⟨rfl, show i ≤ -2 ∨ 2 ≤ i by omega⟩)
      rw [e]; exact Nat.zero_le _
  have grow := visit_growth u (v-u) ActiveLap (i,0) hbit
  -- the first two active laps are single visits with the same tile
  obtain ⟨m0, c0⟩ := even_mate i hi hne m hm t (layout_cross hl _ ((hp t (by omega) (by omega)).1.mpr a0))
  obtain ⟨m1, -⟩ := even_mate i hi hne m hm (t+1) (layout_cross hl _ ((hp (t+1) (by omega) htv).1.mpr a1))
  have hrot : rotorOf (lapIter t Parity.blank (i,0)) = rotorOf (lapIter (t+1) Parity.blank (i,0)) :=
    north_mate_rotor (oddColour (i,0)) _ _ (m0.trans m1.symm)
  have b0 := rotor_block hrot
  have s0 := blank_symbol_val_eq_visitTotal_mod_four t (i,0)
  have s1 := blank_symbol_val_eq_visitTotal_mod_four (t+1) (i,0)
  have hstep := TurmiteLean.Parity.blankVisitTotal_succ t (i,0)
  -- no visit precedes them
  have hpre : blankVisitTotal t (i,0) = blankVisitTotal u (i,0) := by
    have g := grow 0 (t-u) (by omega)
    have z := lapTally_none u ActiveLap (t-u) fun k hk => hmin (u+k) (by omega) (by omega)
    have z0 : lapTally u ActiveLap 0 = 0 := rfl
    have mono := blankVisitTotal_mono (show u ≤ t by omega) (i,0)
    rw [Nat.zero_add, z, z0, Nat.add_sub_cancel' (show u ≤ t by omega)] at g
    have g' : blankVisitTotal t (i,0) + 0 ≤ blankVisitTotal u (i,0) + 0 := g
    omega
  have su := blank_symbol_val_eq_visitTotal_mod_four u (i,0)
  have sv := blank_symbol_val_eq_visitTotal_mod_four v (i,0)
  have es : lapIter u Parity.blank (i,0) = lapIter t Parity.blank (i,0) := Fin.ext (by rw [su, s0, hpre])
  have hev : (lapIter u Parity.blank (i,0)).val % 2 = 0 := by omega
  have hmate : (tiling (lapIter u Parity.blank) (i,0)).mate Side.north = m.opposite := by
    rw [tiling_apply, es, ← tiling_apply]; exact m0
  -- seven visits would change the rotor
  have htot := blankVisitTotal_add_visitTotal hle (i,0)
  have hnorth : visitTotal u v (i,0) = edgeWeight u v ⟨(i,0),Side.north⟩ := by
    have e1 := even_column_total_eq_north u i hi hne
    have e2 := even_column_total_eq_north v i hi hne
    have e3 := countAt_add_edgeWeight hle ⟨(i,0),Side.north⟩
    omega
  have hend : blankVisitTotal v (i,0) ≤ blankVisitTotal u (i,0) + 8 := by
    have g := grow 0 (v-u) (by omega)
    have z0 : lapTally u ActiveLap 0 = 0 := rfl
    rw [Nat.zero_add, h8, z0, Nat.add_sub_cancel' hle] at g
    exact g
  have hrv := rotor_block (h.2.1 (i,0))
  have ht8 : visitTotal u v (i,0) = 8 := by omega
  refine ⟨hev, hmate, ht8, by omega, fun n hn => ?_⟩
  have g1 := grow 0 n (by omega)
  have g2 := grow n (v-u-n) (by omega)
  have z0 : lapTally u ActiveLap 0 = 0 := rfl
  rw [Nat.zero_add, z0] at g1
  have g1' : blankVisitTotal (u+n) (i,0) + 0 ≤ blankVisitTotal u (i,0) + lapTally u ActiveLap n := g1
  rw [Nat.add_sub_cancel' hn, h8, Nat.add_sub_cancel' hle] at g2
  omega

/-- **Eight single visits.** The large column next to A is visited exactly on the eight active laps, once on each. -/
theorem first_column_visits (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (t : Nat) (A B i : Int) (m : Side)
    (hf : FirstActivePair u v t A) (hl : BoundaryLayout L R A B i m) :
    FirstColumnVisits u v i m := by
  obtain ⟨hev, hmate, ht8, hn8, hpre⟩ := column_prefix u v hu hv huv h16 h hW L R hb t A B i m hf hl
  have hlarge := layout_large hb hl
  refine ⟨hlarge, hev, hmate, ht8, hn8, fun s hs hsv => ?_⟩
  have p0 := hpre (s-u) (by omega)
  have p1 : blankVisitTotal (u+(s-u)+1) (i,0) = _ := hpre (s-u+1) (by omega)
  have hstep := TurmiteLean.Parity.blankVisitTotal_succ s (i,0)
  rw [lapTally_step] at p1
  rw [Nat.add_sub_cancel' hs] at p0 p1
  have hc : visitCount (lapIter s Parity.blank) (i,0) = bit ActiveLap s := by omega
  by_cases ha : ActiveLap s
  · rw [bit_one ha] at hc
    rcases even_visit i hlarge.2.1 hlarge.1 s with ⟨e, -⟩ | ⟨-, g⟩
    · omega
    · exact ⟨⟨fun _ => ha, fun _ => hc⟩, ⟨fun e => by omega, fun n => absurd ha n⟩, ⟨fun _ => ha, fun _ => g⟩⟩
  · rw [bit_zero ha] at hc
    rcases even_visit i hlarge.2.1 hlarge.1 s with ⟨-, g⟩ | ⟨e, -⟩
    · exact ⟨⟨fun e => by omega, fun n => absurd n ha⟩, ⟨fun _ => ha, fun _ => hc⟩,
        ⟨fun n => absurd n g, fun n => absurd n ha⟩⟩
    · omega

/-- **The phase.** At every lap of the window the rank counts the earlier visits and fixes the north mate. -/
theorem first_column_phase (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (t : Nat) (A B i : Int) (m : Side)
    (hf : FirstActivePair u v t A) (hl : BoundaryLayout L R A B i m)
    (s : Nat) (hs : u ≤ s) (hsv : s < v) :
    blankVisitTotal s (i,0) = blankVisitTotal u (i,0) + lapTally u ActiveLap (s-u) ∧
    (tiling (lapIter s Parity.blank) (i,0)).mate Side.north =
      (if lapTally u ActiveLap (s-u) % 4 < 2 then m.opposite else m) := by
  obtain ⟨hev, hmate, -, -, hpre⟩ := column_prefix u v hu hv huv h16 h hW L R hb t A B i m hf hl
  have p0 := hpre (s-u) (by omega)
  rw [Nat.add_sub_cancel' hs] at p0
  obtain ⟨same, switched⟩ := rotor_switch s u _ (i,0) p0 hev
  refine ⟨p0, ?_⟩
  by_cases hk : lapTally u ActiveLap (s-u) % 4 < 2
  · rw [ite_eq_left hk, tiling_apply, same hk, ← tiling_apply]
    exact hmate
  · rw [ite_eq_right hk]
    exact north_mate_switch (oddColour (i,0)) _ _ m (layout_site hl).2 (switched (by omega)) hmate

/-! ## The order of the crossings -/

/-- At a large column a used west side forces a crossing at L and a used east side a crossing at R. -/
private theorem large_side_crossing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R) (i : Int) (hi : LargeColumn u v i)
    (s : Nat) (hs : u ≤ s) (hsv : s < v) :
    (OnGamma (lapIter s Parity.blank) ⟨(i,0),Side.west⟩ → ActiveCrossing s L) ∧
    (OnGamma (lapIter s Parity.blank) ⟨(i,0),Side.east⟩ → ActiveCrossing s R) := by
  obtain ⟨hw, he⟩ := sixteen_horizontal_crossings u v hu hv huv h16 h hW i hi.2.1 hi.1 s hs hsv
  obtain ⟨-, -, cp, cn⟩ := boundary_crossing_classes u v L R hb i hi s hs hsv
  constructor
  · intro g
    rcases hw g with ⟨h0, c⟩ | ⟨h0, c⟩
    · exact (cp h0).1.mp c
    · exact (cn h0).2.mp c
  · intro g
    rcases he g with ⟨h0, c⟩ | ⟨h0, c⟩
    · exact (cp h0).2.mp c
    · exact (cn h0).1.mp c

/-- **The forced order.** The active laps cross in the order A A B B A A B B. -/
theorem forced_crossing_order (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (t : Nat) (A B i : Int) (m : Side)
    (hf : FirstActivePair u v t A) (hl : BoundaryLayout L R A B i m) :
    AABBAABB u v A B := by
  have hLR : L ≠ R := by have := hb.2.2.1; omega
  have hlarge := layout_large hb hl
  refine ⟨?_, eight_active_slots u v hu hv huv h16 h hW, fun s hs hsv ha => ?_⟩
  · rcases hl with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
    · rw [e1, e2]; exact hLR
    · rw [e1, e2]; exact hLR.symm
  obtain ⟨-, -, -, -, -, hvis⟩ := first_column_visits u v hu hv huv h16 h hW L R hb t A B i m hf hl
  have hphase := (first_column_phase u v hu hv huv h16 h hW L R hb t A B i m hf hl s hs hsv).2
  have hused := (onGamma_mate (lapIter s Parity.blank) (i,0) Side.north).mpr ((hvis s hs hsv).2.2.mpr ha)
  rw [hphase] at hused
  obtain ⟨hwest, heast⟩ := large_side_crossing u v hu hv huv h16 h hW L R hb i hlarge s hs hsv
  have hexcl := (boundary_crossing_classes u v L R hb i hlarge s hs hsv).2.1
  have hsupp : ∀ z, ActiveCrossing s z → z = L ∨ z = R := fun z hc =>
    (hb.2.2.2.2.2.2.2.2.2.1 z).mp ⟨s, hs, hsv, hc⟩
  have onlyL : ActiveCrossing s L → ∀ z, ActiveCrossing s z ↔ z = L := fun hc z =>
    ⟨fun g => (hsupp z g).elim id fun e => absurd ⟨hc, e ▸ g⟩ hexcl, fun e => e ▸ hc⟩
  have onlyR : ActiveCrossing s R → ∀ z, ActiveCrossing s z ↔ z = R := fun hc z =>
    ⟨fun g => (hsupp z g).elim (fun e => absurd ⟨e ▸ g, hc⟩ hexcl) id, fun e => e ▸ hc⟩
  by_cases hk : lapTally u ActiveLap (s-u) % 4 < 2
  · rw [ite_eq_left hk] at hused ⊢
    rcases hl with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
    · exact onlyL (hwest hused)
    · exact onlyR (heast hused)
  · rw [ite_eq_right hk] at hused ⊢
    rcases hl with ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩
    · exact onlyR (heast hused)
    · exact onlyL (hwest hused)

/-- **Order for given crossing boundaries.** For any witnesses L and R, derive the first active pair, its orientation,
the eight visits at the large column next to A and the active crossing order A A B B A A B B. -/
theorem first_boundary_order (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R) :
    ∃ (t : Nat) (A B i : Int) (m : Side), FirstActivePair u v t A ∧
      BoundaryLayout L R A B i m ∧ FirstColumnVisits u v i m ∧ AABBAABB u v A B := by
  obtain ⟨t, A, m, -, hz, hf, -⟩ := first_active_pair u v hu hv huv h16 h hW L R hb
  have hex : ∃ B i, BoundaryLayout L R A B i m := by
    rcases hz with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact ⟨R, L+1, Or.inl ⟨e, rfl, rfl, e'⟩⟩
    · exact ⟨L, R-1, Or.inr ⟨e, rfl, rfl, e'⟩⟩
  obtain ⟨B, i, hl⟩ := hex
  exact ⟨t, A, B, i, m, hf, hl, first_column_visits u v hu hv huv h16 h hW L R hb t A B i m hf hl,
    forced_crossing_order u v hu hv huv h16 h hW L R hb t A B i m hf hl⟩

end TurmiteLean.Highways.PlateauSixteenLap
