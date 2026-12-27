import TurmiteLean.Highways.PlateauSixteenLap.CrossingBoundaries

/-!
# Side weights, visit units and the unique double at the two boundary columns

**Conventions.** Weights and tallies cover the laps t of the half-open interval [u, v). The boundaries L < R of
`CrossingBoundaries` are ordered as integers, on either ray. At a boundary z the side m points to the adjacent large column:
it is east at L and west at R. The opposite side points to the small even neighbour. A double visit is one visited lap and
two visit units.

**Results.** Let u < v be odd returns with equal data, v = u + 16 and origin weights of sum 16. At each boundary:
* `boundary_link_bounds`: the side m has weight at most four and is used only on laps crossing at z; the opposite side has
  weight at most one.
* `boundary_weights`: the weights are 4 at south, 4 at m, 1 at the opposite side and 1 at north, with visit total five.
* `boundary_unit_counts`: the block pairing south with m has three units, the other block two. There are three laps with a
  single visit and one with a double visit.
* `boundary_unique_double`: the pointwise profile. The double lap pairs south with the side opposite to m and north with m.
  It is the only lap using north or the side opposite to m. Every single visit pairs south with m.
* `both_boundary_doubles`: both profiles together, with distinct double laps.

**Scope.** The results are necessary conditions on a hypothetical pair of returns; it is not shown that such a pair exists,
nor that none exists. L + 1 = R - 1 is allowed. Nothing is said about the order in time of the visits, nor about which
of the four laps crossing at a boundary is the double. No stage is evaluated.

**Route.** In the block pairing south with the side opposite to m, every visited lap uses that side. This gives at most
one visited lap and at most two units in this block. The other block accounts for at least three of the four south uses.
Block balance forces two units on one double lap in the first block and three units in the other block.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- The boundary column z with its side m towards the adjacent large column. -/
def BoundarySite (L R z : Int) (m : Side) : Prop :=
  (z = L ∧ m = Side.east) ∨ (z = R ∧ m = Side.west)

/-- The four side weights and the visit total at a boundary column. -/
def BoundaryWeights (u v : Nat) (z : Int) (m : Side) : Prop :=
  edgeWeight u v ⟨(z,0),Side.south⟩ = 4 ∧
  edgeWeight u v ⟨(z,0),m⟩ = 4 ∧
  edgeWeight u v ⟨(z,0),m.opposite⟩ = 1 ∧
  edgeWeight u v ⟨(z,0),Side.north⟩ = 1 ∧
  visitTotal u v (z,0) = 5

/-- The lap d of [u, v) visits (z, 0) twice with the stated pairings, and the visits of all laps of [u, v) are determined by
the crossing at z and by d. -/
def BoundaryDouble (u v : Nat) (z : Int) (m : Side) (d : Nat) : Prop :=
  u ≤ d ∧ d < v ∧ ActiveCrossing d z ∧
  (tiling (lapIter d Parity.blank) (z,0)).mate Side.south = m.opposite ∧
  (tiling (lapIter d Parity.blank) (z,0)).mate Side.north = m ∧
  ∀ t : Nat, u ≤ t → t < v →
    (OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩ ↔ ActiveCrossing t z) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z,0),m.opposite⟩ ↔ t = d) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.north⟩ ↔ t = d) ∧
    (visitCount (lapIter t Parity.blank) (z,0) = 2 ↔ t = d) ∧
    (visitCount (lapIter t Parity.blank) (z,0) = 1 ↔ ActiveCrossing t z ∧ t ≠ d) ∧
    (visitCount (lapIter t Parity.blank) (z,0) = 0 ↔ ¬ ActiveCrossing t z) ∧
    (visitCount (lapIter t Parity.blank) (z,0) = 1 →
      (tiling (lapIter t Parity.blank) (z,0)).mate Side.south = m)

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

private theorem window_mono (u v : Nat) (P Q : Nat → Prop) (h : ∀ t, u ≤ t → t < v → P t → Q t) :
    lapTally u P (v-u) ≤ lapTally u Q (v-u) :=
  lapTally_mono u P Q (v-u) fun k hk => h (u+k) (by omega) (by omega)

private theorem window_congr (u v : Nat) (P Q : Nat → Prop) (h : ∀ t, u ≤ t → t < v → (P t ↔ Q t)) :
    lapTally u P (v-u) = lapTally u Q (v-u) :=
  Nat.le_antisymm (window_mono u v P Q fun t h1 h2 => (h t h1 h2).mp)
    (window_mono u v Q P fun t h1 h2 => (h t h1 h2).mpr)

private theorem lapTally_split (u : Nat) (P Q : Nat → Prop) : ∀ n,
    lapTally u P n = lapTally u (fun t => P t ∧ Q t) n + lapTally u (fun t => P t ∧ ¬ Q t) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lapTally_step, lapTally_step, lapTally_step, ih]
    by_cases hP : P (u+n)
    · by_cases hQ : Q (u+n)
      · rw [bit_one hP, bit_one (P := fun t => P t ∧ Q t) ⟨hP, hQ⟩,
          bit_zero (P := fun t => P t ∧ ¬ Q t) fun g => g.2 hQ]
        omega
      · rw [bit_one hP, bit_zero (P := fun t => P t ∧ Q t) fun g => hQ g.2,
          bit_one (P := fun t => P t ∧ ¬ Q t) ⟨hP, hQ⟩]
        omega
    · rw [bit_zero hP, bit_zero (P := fun t => P t ∧ Q t) fun g => hP g.1,
        bit_zero (P := fun t => P t ∧ ¬ Q t) fun g => hP g.1]
      omega

private theorem lapTally_witness (u : Nat) (P : Nat → Prop) : ∀ n, 0 < lapTally u P n → ∃ k, k < n ∧ P (u+k) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro h
    by_cases hP : P (u+n)
    · exact ⟨n, Nat.lt_succ_self n, hP⟩
    · rw [lapTally_step, bit_zero hP] at h
      obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩

private theorem window_witness (u v : Nat) (P : Nat → Prop) (h : 0 < lapTally u P (v-u)) :
    ∃ t, u ≤ t ∧ t < v ∧ P t := by
  obtain ⟨k, hk, hP⟩ := lapTally_witness u P (v-u) h
  exact ⟨u+k, by omega, by omega, hP⟩

private theorem lapTally_pos (u : Nat) (P : Nat → Prop) : ∀ n k, k < n → P (u+k) → 0 < lapTally u P n := by
  intro n
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro k hk hP
    rw [lapTally_step]
    by_cases e : k = n
    · subst e; rw [bit_one hP]; omega
    · have := ih k (by omega) hP; omega

private theorem window_pos (u v : Nat) (P : Nat → Prop) (t : Nat) (h1 : u ≤ t) (h2 : t < v) (h : P t) :
    0 < lapTally u P (v-u) :=
  lapTally_pos u P (v-u) (t-u) (by omega) (by rw [Nat.add_sub_cancel' h1]; exact h)

/-- A tally of at most one over [u, v) has at most one lap. -/
private theorem window_unique (u v : Nat) (P : Nat → Prop) (h : lapTally u P (v-u) ≤ 1)
    (s t : Nat) (hs : u ≤ s) (hsv : s < v) (ht : u ≤ t) (htv : t < v) (hPs : P s) (hPt : P t) : t = s := by
  apply Classical.byContradiction
  intro hne
  have h0 := lapTally_split u P (fun r => r = s) (v-u)
  have h1 := window_pos u v (fun r => P r ∧ r = s) s hs hsv ⟨hPs, rfl⟩
  have h2 := window_pos u v (fun r => P r ∧ ¬ r = s) t ht htv ⟨hPt, hne⟩
  omega

/-- The weight of a half-edge is the tally of the laps that use it. -/
private theorem lapTally_weight (u v : Nat) (huv : u ≤ v) (e : LatticeHalfEdge) :
    lapTally u (fun t => OnGamma (lapIter t Parity.blank) e) (v-u) = edgeWeight u v e := by
  rw [edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lapTally_step, ih]
    show _ = indSum u e n + ind u n e
    by_cases g : OnGamma (lapIter (u+n) Parity.blank) e
    · rw [(ind_one_iff u n e).mpr g, bit_one g]
    · rw [(ind_zero_iff u n e).mpr g, bit_zero g]

/-! ## The two pairings of a cell -/

private theorem tile_split (T : Tile) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    (T.mate Side.south = m ∧ T.mate Side.north = m.opposite) ∨
    (T.mate Side.south = m.opposite ∧ T.mate Side.north = m) := by
  rcases hm with rfl | rfl <;> cases T <;> decide

private theorem rotor_of_pairing (col : Bool) (r : Rotor) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (h : (Tile.ofRotor col r).mate Side.south = m) : r = rS col m := by
  revert h
  rcases hm with rfl | rfl <;> cases col <;> cases r <;> decide

/-- The two rotors pairing south with the two horizontal sides are opposite. -/
private theorem rotor_pair (col : Bool) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    (rS col m = .left ∧ rS col m.opposite = .right) ∨ (rS col m = .right ∧ rS col m.opposite = .left) := by
  rcases hm with rfl | rfl <;> cases col <;> decide

private theorem opposite_horizontal {m : Side} (hm : m = Side.east ∨ m = Side.west) :
    m.opposite = Side.east ∨ m.opposite = Side.west := by
  rcases hm with rfl | rfl <;> decide

/-- The rotor, the pairings and the resulting equivalences of side uses at one lap. -/
private theorem lap_sides (σ : SymbolField) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    (rotorOf (σ x) = rS (oddColour x) m ∧ (tiling σ x).mate Side.south = m ∧
      (OnGamma σ ⟨x,Side.south⟩ ↔ OnGamma σ ⟨x,m⟩) ∧ (OnGamma σ ⟨x,Side.north⟩ ↔ OnGamma σ ⟨x,m.opposite⟩)) ∨
    (rotorOf (σ x) = rS (oddColour x) m.opposite ∧ (tiling σ x).mate Side.south = m.opposite ∧
      (tiling σ x).mate Side.north = m ∧
      (OnGamma σ ⟨x,Side.south⟩ ↔ OnGamma σ ⟨x,m.opposite⟩) ∧ (OnGamma σ ⟨x,Side.north⟩ ↔ OnGamma σ ⟨x,m⟩)) := by
  have hS := onGamma_mate σ x Side.south
  have hN := onGamma_mate σ x Side.north
  rcases tile_split (tiling σ x) m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hS
    rw [h2] at hN
    exact Or.inl ⟨rotor_of_pairing _ _ m hm h1, h1, hS.symm, hN.symm⟩
  · rw [h1] at hS
    rw [h2] at hN
    exact Or.inr ⟨rotor_of_pairing _ _ _ (opposite_horizontal hm) h1, h1, h2, hS.symm, hN.symm⟩

private theorem all_sides (P : Side → Prop) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hS : P Side.south) (hN : P Side.north) (h1 : P m) (h2 : P m.opposite) : ∀ s, P s := by
  intro s
  rcases hm with rfl | rfl <;> cases s <;> assumption

private theorem visited_of {σ : SymbolField} {x : Cell} {s : Side} (h : OnGamma σ ⟨x,s⟩) : 0 < visitCount σ x :=
  Nat.pos_of_ne_zero fun e => (visitCount_zero_iff σ x).mp e s h

/-! ## The link to the neighbours -/

private theorem site_horizontal {L R z : Int} {m : Side} (hz : BoundarySite L R z m) :
    m = Side.east ∨ m = Side.west := by
  rcases hz with ⟨-, e⟩ | ⟨-, e⟩
  · exact Or.inl e
  · exact Or.inr e

private theorem site_far {u v : Nat} {L R z : Int} {m : Side} (hb : CrossingBoundaries u v L R)
    (hz : BoundarySite L R z m) : z ≤ -3 ∨ 3 ≤ z := by
  obtain ⟨-, -, hLR, hside, -⟩ := hb
  rcases hz with ⟨e, -⟩ | ⟨e, -⟩ <;> omega

/-- The horizontal weights of a small even column are at most one. -/
private theorem small_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (j : Int) (hj : SmallEvenColumn u v j) :
    edgeWeight u v ⟨(j,0),Side.east⟩ ≤ 1 ∧ edgeWeight u v ⟨(j,0),Side.west⟩ ≤ 1 := by
  obtain ⟨hne, he, h1⟩ := hj
  rcases even_column_dichotomy u v hu hv huv h j he hne with ⟨-, g⟩ | ⟨g, -⟩
  · exact g
  · omega

/-- **Bounds from the neighbours.** The side towards the large column has weight at most four and is used only on laps that
cross at z. The opposite side has weight at most one. -/
theorem boundary_link_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (z : Int) (m : Side) (hz : BoundarySite L R z m) :
    edgeWeight u v ⟨(z,0),Side.south⟩ = 4 ∧
    edgeWeight u v ⟨(z,0),m⟩ ≤ 4 ∧
    edgeWeight u v ⟨(z,0),m.opposite⟩ ≤ 1 ∧
    ∀ t : Nat, u ≤ t → t < v →
      OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩ → ActiveCrossing t z := by
  have hcls := boundary_crossing_classes u v L R hb
  obtain ⟨-, -, -, -, lL, lR, -, sL, sR, -, wL, wR⟩ := hb
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e1 := edgeWeight_east_west u v z
    have e2 := edgeWeight_east_west u v (z-1)
    rw [Int.sub_add_cancel] at e2
    have f1 := (large_column_four_four u v hu hv huv h16 h hW (z+1) lL).2.2.1.2
    have f2 := (small_weights u v hu hv huv h (z-1) sL).1
    refine ⟨wL, by omega, ?_, fun t ht htv hg => ?_⟩
    · show edgeWeight u v ⟨(z,0),Side.west⟩ ≤ 1
      omega
    · have hg' : OnGamma (lapIter t Parity.blank) ⟨(z+1,0),Side.west⟩ := (onGamma_cross _ ⟨(z,0),Side.east⟩).mpr hg
      obtain ⟨-, -, c1, c2⟩ := hcls (z+1) lL t ht htv
      rcases (sixteen_horizontal_crossings u v hu hv huv h16 h hW (z+1) lL.2.1 lL.1 t ht htv).1 hg' with
        ⟨h0, g⟩ | ⟨h0, g⟩
      · exact (c1 h0).1.mp g
      · exact (c2 h0).2.mp g
  · have e1 := edgeWeight_east_west u v (z-1)
    have e2 := edgeWeight_east_west u v z
    rw [Int.sub_add_cancel] at e1
    have f1 := (large_column_four_four u v hu hv huv h16 h hW (z-1) lR).2.2.2.2
    have f2 := (small_weights u v hu hv huv h (z+1) sR).2
    refine ⟨wR, by omega, ?_, fun t ht htv hg => ?_⟩
    · show edgeWeight u v ⟨(z,0),Side.east⟩ ≤ 1
      omega
    · have hg' : OnGamma (lapIter t Parity.blank) ⟨(z-1,0),Side.east⟩ := (onGamma_cross _ ⟨(z,0),Side.west⟩).mpr hg
      obtain ⟨-, -, c1, c2⟩ := hcls (z-1) lR t ht htv
      rcases (sixteen_horizontal_crossings u v hu hv huv h16 h hW (z-1) lR.2.1 lR.1 t ht htv).2 hg' with
        ⟨h0, g⟩ | ⟨h0, g⟩
      · exact (c1 h0).2.mp g
      · exact (c2 h0).1.mp g

/-! ## The count at one boundary -/

/-- The units of the two blocks, and a lap with a double visit in the block pairing south with the side opposite to m. -/
private theorem block_count (u v : Nat) (huv : u ≤ v) (h : BlankReturnDataEq u v) (z : Int) (m : Side)
    (hm : m = Side.east ∨ m = Side.west)
    (hS : edgeWeight u v ⟨(z,0),Side.south⟩ = 4) (hB : edgeWeight u v ⟨(z,0),m.opposite⟩ ≤ 1)
    (hlink : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩) :
    blockUnits u v (z,0) (rS (oddColour (z,0)) m) = 3 ∧
    blockUnits u v (z,0) (rS (oddColour (z,0)) m.opposite) = 2 ∧
    ∃ d, u ≤ d ∧ d < v ∧ blockDouble (z,0) (rS (oddColour (z,0)) m.opposite) d := by
  have hbal := block_balance u v huv (z,0) (h.2.1 (z,0))
  have hpair := rotor_pair (oddColour (z,0)) m hm
  have hne : rS (oddColour (z,0)) m ≠ rS (oddColour (z,0)) m.opposite := by
    rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> decide
  -- a visit in the smaller block uses the side opposite to m
  have hG : lapTally u (blockVisit (z,0) (rS (oddColour (z,0)) m.opposite)) (v-u) ≤ 1 := by
    refine Nat.le_trans (window_mono u v _ (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),m.opposite⟩)
      fun t ht htv ⟨hr, hpos⟩ => ?_) (by rw [lapTally_weight u v huv]; exact hB)
    rcases lap_sides (lapIter t Parity.blank) (z,0) m hm with ⟨hr', -⟩ | ⟨-, -, -, s1, s2⟩
    · exact absurd (hr'.symm.trans hr) hne
    · apply Classical.byContradiction
      intro hn
      have n1 := fun g => hn (s1.mp g)
      have n2 := fun g => n1 (hlink t ht htv g)
      have n3 := fun g => n2 (s2.mp g)
      have := (visitCount_zero_iff (lapIter t Parity.blank) (z,0)).mpr
        (all_sides (fun s => ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),s⟩) m hm n1 n3 n2 hn)
      omega
  have hGd := window_mono u v (blockDouble (z,0) (rS (oddColour (z,0)) m.opposite))
    (blockVisit (z,0) (rS (oddColour (z,0)) m.opposite)) fun t _ _ g => ⟨g.1, by rw [g.2]; decide⟩
  -- a south use lies in one of the two blocks
  have hsplit := lapTally_split u (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩)
    (fun t => rotorOf (lapIter t Parity.blank (z,0)) = rS (oddColour (z,0)) m) (v-u)
  rw [lapTally_weight u v huv, hS] at hsplit
  have h1 := window_mono u v (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩ ∧
      rotorOf (lapIter t Parity.blank (z,0)) = rS (oddColour (z,0)) m)
    (blockVisit (z,0) (rS (oddColour (z,0)) m)) fun t _ _ g => ⟨g.2, visited_of g.1⟩
  have h2 := window_mono u v (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩ ∧
      ¬ rotorOf (lapIter t Parity.blank (z,0)) = rS (oddColour (z,0)) m)
    (blockVisit (z,0) (rS (oddColour (z,0)) m.opposite)) fun t _ _ g => by
      rcases lap_sides (lapIter t Parity.blank) (z,0) m hm with ⟨hr, -⟩ | ⟨hr, -⟩
      · exact absurd hr g.2
      · exact ⟨hr, visited_of g.1⟩
  have hbal' : blockUnits u v (z,0) (rS (oddColour (z,0)) m) ≤
      blockUnits u v (z,0) (rS (oddColour (z,0)) m.opposite) + 1 := by
    rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hbal.1
    · exact hbal.2
  unfold blockUnits at hbal' ⊢
  exact ⟨by omega, by omega, window_witness u v _ (by omega)⟩

/-- All data at one boundary for a common lap d. -/
private theorem boundary_profile (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (z : Int) (m : Side) (hz : BoundarySite L R z m) :
    ∃ d : Nat, BoundaryDouble u v z m d := by
  obtain ⟨hS, -, hB, hlink⟩ := boundary_link_bounds u v hu hv huv h16 h hW L R hb z m hz
  have hm := site_horizontal hz
  have hfar := site_far hb hz
  have hle := Nat.le_of_lt huv
  obtain ⟨-, -, d, hd, hdv, hdr, hd2⟩ := block_count u v hle h z m hm hS hB fun t ht htv g => (hlink t ht htv g).2
  have hall := (visitCount_two_iff _ _).mp hd2
  have hact : ActiveCrossing d z := ⟨hfar, hall Side.south⟩
  have hpair := rotor_pair (oddColour (z,0)) m hm
  have hne : rS (oddColour (z,0)) m ≠ rS (oddColour (z,0)) m.opposite := by
    rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> decide
  have hdT : (tiling (lapIter d Parity.blank) (z,0)).mate Side.south = m.opposite ∧
      (tiling (lapIter d Parity.blank) (z,0)).mate Side.north = m := by
    rcases lap_sides (lapIter d Parity.blank) (z,0) m hm with ⟨hr, -⟩ | ⟨-, t1, t2, -⟩
    · exact absurd (hr.symm.trans hdr) hne
    · exact ⟨t1, t2⟩
  refine ⟨d, hd, hdv, hact, hdT.1, hdT.2, fun t ht htv => ?_⟩
  have iB : OnGamma (lapIter t Parity.blank) ⟨(z,0),m.opposite⟩ ↔ t = d := by
    constructor
    · intro g
      exact window_unique u v (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),m.opposite⟩)
        (by rw [lapTally_weight u v hle]; exact hB) d t hd hdv ht htv (hall _) g
    · intro e; subst e; exact hall _
  have iM : OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩ ↔ ActiveCrossing t z := by
    refine ⟨hlink t ht htv, fun g => ?_⟩
    rcases lap_sides (lapIter t Parity.blank) (z,0) m hm with ⟨-, -, s1, -⟩ | ⟨-, -, -, s1, -⟩
    · exact s1.mp g.2
    · have e := iB.mp (s1.mp g.2)
      subst e; exact hall _
  have iN : OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.north⟩ ↔ t = d := by
    constructor
    · intro g
      rcases lap_sides (lapIter t Parity.blank) (z,0) m hm with ⟨-, -, -, s2⟩ | ⟨-, -, -, s1, s2⟩
      · exact iB.mp (s2.mp g)
      · exact iB.mp (s1.mp (iM.mp (s2.mp g)).2)
    · intro e; subst e; exact hall _
  have i2 : visitCount (lapIter t Parity.blank) (z,0) = 2 ↔ t = d :=
    ⟨fun g => iB.mp ((visitCount_two_iff _ _).mp g _), fun e => by subst e; exact hd2⟩
  have i0 : visitCount (lapIter t Parity.blank) (z,0) = 0 ↔ ¬ ActiveCrossing t z := by
    constructor
    · intro g ha
      exact (visitCount_zero_iff _ _).mp g Side.south ha.2
    · intro ha
      have hnd : ¬ t = d := fun e => ha (by subst e; exact hact)
      exact (visitCount_zero_iff _ _).mpr
        (all_sides (fun s => ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),s⟩) m hm
          (fun g => ha ⟨hfar, g⟩) (fun g => hnd (iN.mp g)) (fun g => ha (iM.mp g)) (fun g => hnd (iB.mp g)))
  have i1 : visitCount (lapIter t Parity.blank) (z,0) = 1 ↔ ActiveCrossing t z ∧ t ≠ d := by
    constructor
    · intro g
      refine ⟨Classical.byContradiction fun ha => ?_, fun e => ?_⟩
      · have := i0.mpr ha; omega
      · have := i2.mpr e; omega
    · intro ⟨ha, hnd⟩
      rcases visitCount_cases (lapIter t Parity.blank) (z,0) with e | e | e
      · exact absurd ha (i0.mp e)
      · exact e
      · exact absurd (i2.mp e) hnd
  refine ⟨iM, iB, iN, i2, i1, i0, fun g => ?_⟩
  obtain ⟨ha, hnd⟩ := i1.mp g
  rcases lap_sides (lapIter t Parity.blank) (z,0) m hm with ⟨-, t1, -⟩ | ⟨-, -, -, s1, -⟩
  · exact t1
  · exact absurd (iB.mp (s1.mp ha.2)) hnd

/-- **Weights.** At a boundary south and the side towards the large column have weight four, north and the opposite side
weight one. The visit total is five. -/
theorem boundary_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (z : Int) (m : Side) (hz : BoundarySite L R z m) :
    BoundaryWeights u v z m := by
  obtain ⟨hS, -, hB, -⟩ := boundary_link_bounds u v hu hv huv h16 h hW L R hb z m hz
  obtain ⟨d, hd, hdv, -, -, -, hp⟩ := boundary_profile u v hu hv huv h16 h hW L R hb z m hz
  have hfar := site_far hb hz
  have hle := Nat.le_of_lt huv
  have wM : edgeWeight u v ⟨(z,0),m⟩ = 4 := by
    rw [← hS, ← lapTally_weight u v hle ⟨(z,0),m⟩, ← lapTally_weight u v hle ⟨(z,0),Side.south⟩]
    exact window_congr u v _ _ fun t ht htv => (hp t ht htv).1.trans ⟨fun g => g.2, fun g => ⟨hfar, g⟩⟩
  have wB : edgeWeight u v ⟨(z,0),m.opposite⟩ = 1 := by
    have hpos := window_pos u v (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),m.opposite⟩) d hd hdv
      ((hp d hd hdv).2.1.mpr rfl)
    rw [lapTally_weight u v hle] at hpos
    omega
  have wN : edgeWeight u v ⟨(z,0),Side.north⟩ = 1 := by
    rw [← wB, ← lapTally_weight u v hle ⟨(z,0),m.opposite⟩, ← lapTally_weight u v hle ⟨(z,0),Side.north⟩]
    exact window_congr u v _ _ fun t ht htv => (hp t ht htv).2.2.1.trans (hp t ht htv).2.1.symm
  refine ⟨hS, wM, wB, wN, ?_⟩
  rw [visitTotal_eq_east_add_west hle]
  rcases site_horizontal hz with e | e
  · subst e
    have wB' : edgeWeight u v ⟨(z,0),Side.west⟩ = 1 := wB
    omega
  · subst e
    have wB' : edgeWeight u v ⟨(z,0),Side.east⟩ = 1 := wB
    omega

/-- **Units.** The block pairing south with the side towards the large column has three units, the other block two. The four
visited laps are three single visits and one double visit. -/
theorem boundary_unit_counts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (z : Int) (m : Side) (hz : BoundarySite L R z m) :
    blockUnits u v (z,0) (rS (oddColour (z,0)) m) = 3 ∧
    blockUnits u v (z,0) (rS (oddColour (z,0)) m.opposite) = 2 ∧
    lapTally u (fun t => visitCount (lapIter t Parity.blank) (z,0) = 1) (v-u) = 3 ∧
    lapTally u (fun t => visitCount (lapIter t Parity.blank) (z,0) = 2) (v-u) = 1 := by
  obtain ⟨hS, -, hB, hlink⟩ := boundary_link_bounds u v hu hv huv h16 h hW L R hb z m hz
  obtain ⟨-, wM, wB, -⟩ := boundary_weights u v hu hv huv h16 h hW L R hb z m hz
  obtain ⟨d, -, -, hact, -, -, hp⟩ := boundary_profile u v hu hv huv h16 h hW L R hb z m hz
  have hle := Nat.le_of_lt huv
  obtain ⟨b1, b2, -⟩ := block_count u v hle h z m (site_horizontal hz) hS hB fun t ht htv g => (hlink t ht htv g).2
  have hsplit := lapTally_split u (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩) (fun t => t = d) (v-u)
  rw [lapTally_weight u v hle, wM] at hsplit
  have c2 : lapTally u (fun t => visitCount (lapIter t Parity.blank) (z,0) = 2) (v-u) = 1 := by
    rw [← wB, ← lapTally_weight u v hle ⟨(z,0),m.opposite⟩]
    exact window_congr u v _ _ fun t ht htv => (hp t ht htv).2.2.2.1.trans (hp t ht htv).2.1.symm
  have k2 := window_congr u v (fun t => visitCount (lapIter t Parity.blank) (z,0) = 2)
    (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩ ∧ t = d) fun t ht htv =>
      (hp t ht htv).2.2.2.1.trans ⟨fun e => ⟨(hp t ht htv).1.mpr (by subst e; exact hact), e⟩, fun g => g.2⟩
  have k1 := window_congr u v (fun t => visitCount (lapIter t Parity.blank) (z,0) = 1)
    (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩ ∧ ¬ t = d) fun t ht htv =>
      (hp t ht htv).2.2.2.2.1.trans ⟨fun g => ⟨(hp t ht htv).1.mpr g.1, g.2⟩, fun g => ⟨(hp t ht htv).1.mp g.1, g.2⟩⟩
  exact ⟨b1, b2, by omega, c2⟩

/-- **The unique double.** Exactly one lap of [u, v) visits the boundary cell twice. It pairs south with the side opposite to
m and north with m, and every other visit is a single one pairing south with m. -/
theorem boundary_unique_double (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R)
    (z : Int) (m : Side) (hz : BoundarySite L R z m) :
    ∃ d : Nat, BoundaryDouble u v z m d :=
  boundary_profile u v hu hv huv h16 h hW L R hb z m hz

/-- **Both boundaries.** The weights and profiles hold at L with the side east and at R with the side west. The two double
laps are distinct. -/
theorem both_boundary_doubles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16)
    (L R : Int) (hb : CrossingBoundaries u v L R) :
    BoundaryWeights u v L Side.east ∧ BoundaryWeights u v R Side.west ∧
    ∃ dL dR : Nat, dL ≠ dR ∧
      BoundaryDouble u v L Side.east dL ∧ BoundaryDouble u v R Side.west dR := by
  have sL : BoundarySite L R L Side.east := Or.inl ⟨rfl, rfl⟩
  have sR : BoundarySite L R R Side.west := Or.inr ⟨rfl, rfl⟩
  obtain ⟨dL, hL⟩ := boundary_unique_double u v hu hv huv h16 h hW L R hb L Side.east sL
  obtain ⟨dR, hR⟩ := boundary_unique_double u v hu hv huv h16 h hW L R hb R Side.west sR
  refine ⟨boundary_weights u v hu hv huv h16 h hW L R hb L Side.east sL,
    boundary_weights u v hu hv huv h16 h hW L R hb R Side.west sR, dL, dR, fun e => ?_, hL, hR⟩
  subst e
  obtain ⟨hd, hdv, aL, -⟩ := hL
  exact (boundary_crossing_classes u v L R hb (L+1) hb.2.2.2.2.1 dL hd hdv).2.1 ⟨aL, hR.2.2.1⟩

end TurmiteLean.Highways.PlateauSixteenLap
