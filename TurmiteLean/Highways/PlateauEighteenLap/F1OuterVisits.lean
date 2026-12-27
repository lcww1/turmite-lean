import TurmiteLean.Highways.PlateauEighteenLap.F1OuterConfinement

/-!
# For large T, the visits at the lower boundary cells W and E

**General local result.** `four_south_boundary` concerns one column z at distance at least three on a window [u, v) of the actual
blank history with equal return data. It assumes that south has weight at least 4, that the side opposite to m has weight at most 1,
and that every use of m comes with a south use. It assumes no window length, parity of u or v, clock, separation or large column.
The conclusion is `BoundaryWeights` together with a lap d satisfying `BoundaryDouble`, both of `PlateauSixteenLap`.

**Conditional scope of the F1 results.** The premises are exactly those of `f1_large_outer_confinement`: odd returns `u` and
`v` = u + 18 of the actual blank history with equal return data, `ZeroOut18`, w = 4, q = 4, the exceptional offset 0, no visit to V
at the offset 0, some double visit to J in [u, v), u at the offset 5, and north weight at least 7 at T. None of them is derived here. The
conclusions are necessary conditions on such a hypothetical pair, for both physical orientations b. It is not shown that such a pair
occurs, or that none does. Equal rotors of the endpoints are used, not equal symbols. No stage is evaluated.

**Notation.** r is the signed column of `f1_large_outer_confinement`. E and W are the cells of row zero at the signed columns r and
r + 1. Outward is `pairSide b`, inward its opposite. At W the parameter m of `BoundaryDouble` is the inward side. Offsets k refer to
`lap18 u p k`, and the index i is the lap u + i, so the offsets 8, 9, 10, 11, 16, 17, 0, 2, 3 are the indices 3, 4, 5, 6, 11, 12, 13,
15, 16.

**Results.**
* `f1_large_outer_W`: W has weights 4 at south, 4 inward, 1 outward, 1 at north. Its three single visits and its double visit are at
  8, 9, 17 and 16. The outward side of E is used exactly at 8, 9, 16, 17.
* `f1_large_outer_lower`: for the same r, in fact r ≥ 6. E has north weight 8, no south use, and inward uses exactly at 10, 11, c, d,
  for some c < d among 0, 2, 3. The residue of E at 16 is 2. The pair c, d is not determined.

**Argument.** At W the block pairing south with outward has at most one visited lap, so at most two units. Block balance leaves at most
three units in the other block. Hence there are four crossings, three of them single and one double. The double starts at the residue 2
and the singles in the block b, so with equal endpoint rotors the double is the third crossing. At E every use is a single north use.
The two pairs of outward uses run from the residue 2 to 0, so 10 and 11 are both used, and the final uses return E from 0 to 2.
Only then `f1_large_north_seven` excludes r = 4, where E is T.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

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

/-! ## The local count at one column -/

/-- At least four south uses, at most one use of the side opposite to m, and south uses with all uses of m leave exactly four
south uses and a double visit in the block pairing south with the opposite side. -/
private theorem four_south_count (u v : Nat) (huv : u ≤ v) (h : BlankReturnDataEq u v) (z : Int) (m : Side)
    (hm : m = Side.east ∨ m = Side.west)
    (hS : 4 ≤ edgeWeight u v ⟨(z,0),Side.south⟩) (hB : edgeWeight u v ⟨(z,0),m.opposite⟩ ≤ 1)
    (hlink : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩) :
    edgeWeight u v ⟨(z,0),Side.south⟩ = 4 ∧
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
  rw [lapTally_weight u v huv] at hsplit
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
  unfold blockUnits at hbal'
  exact ⟨by omega, window_witness u v _ (by omega)⟩

/-- **Four south uses at one column.** If south has weight at least four, the side opposite to m weight at most one, and every use of
m comes with a south use, then the weights and the visits at z are those of `BoundaryWeights` and `BoundaryDouble`. -/
theorem four_south_boundary (u v : Nat) (huv : u ≤ v) (h : BlankReturnDataEq u v)
    (z : Int) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hfar : z ≤ -3 ∨ 3 ≤ z)
    (hs : 4 ≤ edgeWeight u v ⟨(z,0),Side.south⟩)
    (ho : edgeWeight u v ⟨(z,0),m.opposite⟩ ≤ 1)
    (hlink : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩) :
    BoundaryWeights u v z m ∧ ∃ d, BoundaryDouble u v z m d := by
  obtain ⟨hS, d, hd, hdv, hdr, hd2⟩ := four_south_count u v huv h z m hm hs ho hlink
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
  have hp : BoundaryDouble u v z m d := by
    refine ⟨hd, hdv, hact, hdT.1, hdT.2, fun t ht htv => ?_⟩
    have iB : OnGamma (lapIter t Parity.blank) ⟨(z,0),m.opposite⟩ ↔ t = d := by
      constructor
      · intro g
        exact window_unique u v (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),m.opposite⟩)
          (by rw [lapTally_weight u v huv]; exact ho) d t hd hdv ht htv (hall _) g
      · intro e; subst e; exact hall _
    have iM : OnGamma (lapIter t Parity.blank) ⟨(z,0),m⟩ ↔ ActiveCrossing t z := by
      refine ⟨fun g => ⟨hfar, hlink t ht htv g⟩, fun g => ?_⟩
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
  refine ⟨?_, d, hp⟩
  obtain ⟨-, -, -, -, -, hp⟩ := hp
  have wM : edgeWeight u v ⟨(z,0),m⟩ = 4 := by
    rw [← hS, ← lapTally_weight u v huv ⟨(z,0),m⟩, ← lapTally_weight u v huv ⟨(z,0),Side.south⟩]
    exact window_congr u v _ _ fun t ht htv => (hp t ht htv).1.trans ⟨fun g => g.2, fun g => ⟨hfar, g⟩⟩
  have wB : edgeWeight u v ⟨(z,0),m.opposite⟩ = 1 := by
    have hpos := window_pos u v (fun t => OnGamma (lapIter t Parity.blank) ⟨(z,0),m.opposite⟩) d hd hdv
      ((hp d hd hdv).2.1.mpr rfl)
    rw [lapTally_weight u v huv] at hpos
    omega
  have wN : edgeWeight u v ⟨(z,0),Side.north⟩ = 1 := by
    rw [← wB, ← lapTally_weight u v huv ⟨(z,0),m.opposite⟩, ← lapTally_weight u v huv ⟨(z,0),Side.north⟩]
    exact window_congr u v _ _ fun t ht htv => (hp t ht htv).2.2.1.trans (hp t ht htv).2.1.symm
  refine ⟨hS, wM, wB, wN, ?_⟩
  rw [visitTotal_eq_east_add_west huv]
  rcases hm with e | e
  · subst e
    have wB' : edgeWeight u v ⟨(z,0),Side.west⟩ = 1 := wB
    omega
  · subst e
    have wB' : edgeWeight u v ⟨(z,0),Side.east⟩ = 1 := wB
    omega

/-! ## Signed columns -/

private theorem ray_cases (b : Rotor) :
    (pairSide b = Side.west ∧ ∀ i, rayCoord18 b i = -i) ∨ (pairSide b = Side.east ∧ ∀ i, rayCoord18 b i = i) := by
  cases b
  · exact Or.inl ⟨rfl, fun _ => rfl⟩
  · exact Or.inr ⟨rfl, fun _ => rfl⟩

private theorem pair_horizontal (b : Rotor) : (pairSide b).opposite = Side.east ∨ (pairSide b).opposite = Side.west := by
  cases b <;> decide

private theorem opposite_twice (b : Rotor) : (pairSide b).opposite.opposite = pairSide b := by
  cases b <;> rfl

private theorem outward_ne (b : Rotor) : pairSide b ≠ (pairSide b).opposite := by
  cases b <;> decide

/-- The outward side of the signed column r is the inward side of the column r + 1. -/
private theorem ray_link (b : Rotor) (r : Int) :
    cross ⟨(rayCoord18 b r,0),pairSide b⟩ = ⟨(rayCoord18 b (r+1),0),(pairSide b).opposite⟩ := by
  cases b
  · show (⟨(-r-1,0),Side.east⟩ : LatticeHalfEdge) = ⟨(-(r+1),0),Side.east⟩
    rw [show -r-1 = -(r+1) by omega]
  · rfl

private theorem colour_odd {z : Int} (h : z % 2 = 1) : oddColour (z,0) = true :=
  decide_eq_true (by show (z+0) % 2 = 1; omega)

private theorem colour_even {z : Int} (h : z % 2 = 0) : oddColour (z,0) = false :=
  decide_eq_false (by show ¬ (z+0) % 2 = 1; omega)

/-- A crossing of row zero at X or R excludes the outward side of an even column at signed distance four or more. -/
private theorem inner_excludes (t : Nat) (b : Rotor) (r : Int) (r4 : 4 ≤ r) (ev : r % 2 = 0)
    (g : OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩ ∨ OnGamma (lapIter t Parity.blank) ⟨cellR18 b,Side.south⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b r,0),pairSide b⟩ := by
  intro g'
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  cases b
  · have w := (signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc (-r) (by omega) (by omega)).1 g'
    have g := g.imp (hc (-1)).mp (hc (-3)).mp
    unfold WestOK at w
    omega
  · have w := (signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc r ev (by omega)).2 g'
    have g := g.imp (hc 1).mp (hc 3).mp
    unfold EastOK at w
    omega

private theorem port_column {i j : Int} {q : LatticeHalfEdge} (hq : q ∈ squarePorts i j) : q.cell.1 = i ∨ q.cell.1 = i + 1 := by
  simp only [squarePorts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact Or.inl rfl
      | exact Or.inr rfl

/-- A reflected loop uses no side of a column at signed distance two or more. -/
private theorem loop_ray_silent {t : Nat} (hl : WestLoopAt t ∨ EastLoopAt t) (b : Rotor) (r : Int) (hr : 2 ≤ r) (s : Side) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b r,0),s⟩ := by
  intro g
  have far : rayCoord18 b r ≤ -2 ∨ 2 ≤ rayCoord18 b r := by
    rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> omega
  rcases hl with w | e
  · have k : rayCoord18 b r = -1 ∨ rayCoord18 b r = -1 + 1 := port_column ((west_loop_ports_iff t w _).mp g)
    omega
  · have k : rayCoord18 b r = 0 ∨ rayCoord18 b r = 0 + 1 := port_column ((east_loop_ports_iff t e _).mp g)
    omega

/-! ## Sequences: arithmetic only -/

/-- **The word of W.** The residue advances by f, which is 1 on three of the indices 3, 4, 11, 12, starting below 2, and 2 at the
remaining one, starting at 2. If the endpoints lie in the same block, the double is at the index 11. -/
private theorem W_word {a f : Nat → Nat} {D : Nat} (S : ∀ j, a (j+1) = (a j + f j) % 4) (lt : ∀ j, a j < 4)
    (ends : a 0 < 2 ↔ a 18 < 2) (quiet : ∀ j, j < 18 → j ≠ 3 → j ≠ 4 → j ≠ 11 → j ≠ 12 → f j = 0)
    (single : ∀ j, (j = 3 ∨ j = 4 ∨ j = 11 ∨ j = 12) → j ≠ D → f j = 1 ∧ a j < 2)
    (dbl : f D = 2 ∧ a D = 2) (hD : D = 3 ∨ D = 4 ∨ D = 11 ∨ D = 12) : D = 11 := by
  have K : ∀ j, j < 18 → j ≠ 3 → j ≠ 4 → j ≠ 11 → j ≠ 12 → a (j+1) = a j := fun j h h1 h2 h3 h4 => by
    have s := S j
    have l := lt j
    rw [quiet j h h1 h2 h3 h4] at s
    omega
  have first : a 3 = a 0 := (K 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((K 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (K 0 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have gap : a 11 = a 5 := by
    have k5 := K 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have k6 := K 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have k7 := K 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have k8 := K 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have k9 := K 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    have k10 := K 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact k10.trans (k9.trans (k8.trans (k7.trans (k6.trans k5))))
  have last : a 18 = a 13 := by
    have k13 := K 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    have k14 := K 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    have k15 := K 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    have k16 := K 16 (by decide) (by decide) (by decide) (by decide) (by decide)
    have k17 := K 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact k17.trans (k16.trans (k15.trans (k14.trans k13)))
  have s3 : a 4 = _ := S 3
  have s4 : a 5 = _ := S 4
  have s11 : a 12 = _ := S 11
  have s12 : a 13 = _ := S 12
  have g3 := single 3 (by decide)
  have g4 := single 4 (by decide)
  have g11 := single 11 (by decide)
  have g12 := single 12 (by decide)
  clear K S lt quiet single
  rcases hD with rfl | rfl | rfl | rfl
  · have g4 := g4 (by decide)
    have g11 := g11 (by decide)
    have g12 := g12 (by decide)
    omega
  · have g3 := g3 (by decide)
    have g11 := g11 (by decide)
    have g12 := g12 (by decide)
    omega
  · rfl
  · have g3 := g3 (by decide)
    have g4 := g4 (by decide)
    have g11 := g11 (by decide)
    omega

/-- **The word of E.** Without south uses, with outward uses at 3, 4, 11, 12 and none at the other indices that are not silent, the
residue is 2 at 11, the inward side is used at 5 and 6, and at exactly two of the indices 13, 15, 16. -/
private theorem E_word {a n i o : Nat → Nat} (L : ∀ j, CellLap18 (a j) (n j) 0 (i j) (o j))
    (S : ∀ j, a (j+1) = (a j + (n j + 0)) % 4) (ends : a 0 < 2 ↔ a 18 < 2)
    (quiet : ∀ j, j < 18 → (j < 3 ∨ (7 ≤ j ∧ j ≤ 10) ∨ j = 14 ∨ j = 17) → n j = 0)
    (o3 : o 3 = 1) (o4 : o 4 = 1) (o11 : o 11 = 1) (o12 : o 12 = 1)
    (o5 : o 5 = 0) (o6 : o 6 = 0) (o13 : o 13 = 0) (o15 : o 15 = 0) (o16 : o 16 = 0) :
    a 11 = 2 ∧ ∃ c d, c ∈ [0,2,3] ∧ d ∈ [0,2,3] ∧ c < d ∧
      (∀ j, j < 18 → i j = if (j+5) % 18 ∈ [10,11,c,d] then 1 else 0) ∧
      (∀ j, j < 18 → n j = if (j+5) % 18 ∈ [8,9,10,11,16,17,c,d] then 1 else 0) := by
  have K : ∀ j, j < 18 → (j < 3 ∨ (7 ≤ j ∧ j ≤ 10) ∨ j = 14 ∨ j = 17) → n j = 0 ∧ i j = 0 ∧ a (j+1) = a j := fun j hj c => by
    have q := quiet j hj c
    have l := L j
    have s := S j
    unfold CellLap18 at l
    omega
  obtain ⟨n0, i0, k0⟩ := K 0 (by decide) (by decide)
  obtain ⟨n1, i1, k1⟩ := K 1 (by decide) (by decide)
  obtain ⟨n2, i2, k2⟩ := K 2 (by decide) (by decide)
  obtain ⟨n7, i7, k7⟩ := K 7 (by decide) (by decide)
  obtain ⟨n8, i8, k8⟩ := K 8 (by decide) (by decide)
  obtain ⟨n9, i9, k9⟩ := K 9 (by decide) (by decide)
  obtain ⟨n10, i10, k10⟩ := K 10 (by decide) (by decide)
  obtain ⟨n14, i14, k14⟩ := K 14 (by decide) (by decide)
  obtain ⟨n17, i17, k17⟩ := K 17 (by decide) (by decide)
  have first : a 3 = a 0 := k2.trans (k1.trans k0)
  have gap : a 11 = a 7 := k10.trans (k9.trans (k8.trans k7))
  have k14 : a 15 = a 14 := k14
  have k17 : a 18 = a 17 := k17
  -- an outward use starts in the other block, an inward use in the block b
  have out : ∀ j, o j = 1 → n j = 1 ∧ i j = 0 ∧ ((a j = 2 ∧ a (j+1) = 3) ∨ (a j = 3 ∧ a (j+1) = 0)) := fun j e => by
    have l := L j
    have s := S j
    unfold CellLap18 at l
    omega
  have inw : ∀ j, o j = 0 → n j = i j ∧
      ((i j = 0 ∧ a (j+1) = a j) ∨ (i j = 1 ∧ ((a j = 0 ∧ a (j+1) = 1) ∨ (a j = 1 ∧ a (j+1) = 2)))) := fun j e => by
    have l := L j
    have s := S j
    unfold CellLap18 at l
    omega
  obtain ⟨n3, i3, k3⟩ := out 3 o3
  obtain ⟨n4, i4, k4⟩ := out 4 o4
  obtain ⟨n11, i11, k11⟩ := out 11 o11
  obtain ⟨n12, i12, k12⟩ := out 12 o12
  obtain ⟨n5, k5⟩ := inw 5 o5
  obtain ⟨n6, k6⟩ := inw 6 o6
  obtain ⟨n13, k13⟩ := inw 13 o13
  obtain ⟨n15, k15⟩ := inw 15 o15
  obtain ⟨n16, k16⟩ := inw 16 o16
  simp only [Nat.reduceAdd] at k3 k4 k11 k12 k5 k6 k13 k15 k16
  clear K L S quiet out inw k0 k1 k2 k7 k8 k9 k10
  have e3 : a 3 = 2 ∧ a 5 = 0 := by omega
  have e11 : a 11 = 2 ∧ a 13 = 0 := by omega
  have i5 : i 5 = 1 := by omega
  have i6 : i 6 = 1 := by omega
  have e18 : 2 ≤ a 17 := by omega
  rw [i5] at n5
  rw [i6] at n6
  have cases3 : (i 13 = 1 ∧ i 15 = 1 ∧ i 16 = 0) ∨ (i 13 = 1 ∧ i 15 = 0 ∧ i 16 = 1) ∨ (i 13 = 0 ∧ i 15 = 1 ∧ i 16 = 1) := by
    clear k3 k4 k11 k12 k5 k6
    omega
  clear k3 k4 k11 k12 k5 k6 k13 k15 k16
  refine ⟨e11.1, ?_⟩
  have split : ∀ j, j < 18 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨
      j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := fun j hj => by omega
  rcases cases3 with ⟨i13, i15, i16⟩ | ⟨i13, i15, i16⟩ | ⟨i13, i15, i16⟩ <;> rw [i13] at n13 <;> rw [i15] at n15 <;> rw [i16] at n16
  · refine ⟨0, 2, by decide, by decide, by decide, fun j hj => ?_, fun j hj => ?_⟩ <;>
      rcases split j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption
  · refine ⟨0, 3, by decide, by decide, by decide, fun j hj => ?_, fun j hj => ?_⟩ <;>
      rcases split j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption
  · refine ⟨2, 3, by decide, by decide, by decide, fun j hj => ?_, fun j hj => ?_⟩ <;>
      rcases split j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption

/-! ## The cell W -/

/-- The double of W is at the offset 16. -/
private theorem W_double_at (u v p : Nat) (h18 : v = u + 18) (h : BlankReturnDataEq u v) (b : Rotor)
    (hc : CommonClock18 u v b p) (hcut : lap18 u p 5 = u) (z : Int) (zodd : z % 2 = 1) (zfar : z ≤ -3 ∨ 3 ≤ z)
    (hsouth : F1Side18 u p (z,0) Side.south [8,9,16,17]) (d : Nat) (hd : BoundaryDouble u v z (pairSide b).opposite d) :
    d = lap18 u p 16 := by
  obtain ⟨d1, d2, dact, dmate, -, prof⟩ := hd
  rw [opposite_twice] at dmate
  have s := ind_side18 hc hcut hsouth
  have col := colour_odd zodd
  have crossing : ∀ j, j < 18 → (ActiveCrossing (u+j) z ↔ j = 3 ∨ j = 4 ∨ j = 11 ∨ j = 12) := fun j hj => by
    have k := s j hj
    have m : (j+5) % 18 ∈ [8,9,16,17] ↔ j = 3 ∨ j = 4 ∨ j = 11 ∨ j = 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    rw [← m]
    by_cases c : (j+5) % 18 ∈ [8,9,16,17]
    · rw [ite_eq_left c] at k
      exact ⟨fun _ => c, fun _ => ⟨zfar, used_ind18 k⟩⟩
    · rw [ite_eq_right c] at k
      exact ⟨fun g => absurd ((ind_used18 g.2).symm.trans k) (by decide), fun g => absurd g c⟩
  -- from the block b south is paired inward, from the other block outward
  have inw : ∀ t, relRes18 b (z,0) t < 2 → (tiling (lapIter t Parity.blank) (z,0)).mate Side.south = (pairSide b).opposite :=
    fun t g => tiling_mate18 ((relRes18_same b _ _).mpr g) (by rw [col]; cases b <;> decide)
  have outw : ∀ t, 2 ≤ relRes18 b (z,0) t → (tiling (lapIter t Parity.blank) (z,0)).mate Side.south = pairSide b :=
    fun t g => tiling_mate18 ((relRes18_other b _ _).mpr g) (by rw [col]; cases b <;> decide)
  have total : ∀ t, ind t 0 ⟨(z,0),Side.north⟩ + ind t 0 ⟨(z,0),Side.south⟩ = visitCount (lapIter t Parity.blank) (z,0) :=
    fun t => ind_ns t 0 (z,0)
  have lt : ∀ t, relRes18 b (z,0) t < 4 := fun t => Nat.mod_lt _ (by decide)
  have eD : d = u + (d-u) := by omega
  have eleven : d - u = 11 := by
    refine W_word (a := fun j => relRes18 b (z,0) (u+j))
      (f := fun j => ind (u+j) 0 ⟨(z,0),Side.north⟩ + ind (u+j) 0 ⟨(z,0),Side.south⟩)
      (fun j => relRes18_step b (z,0) (u+j)) (fun j => lt _) ?_ (fun j hj h3 h4 h11 h12 => ?_) (fun j hj hne => ?_) ?_
      ((crossing (d-u) (by omega)).mp (by rw [← eD]; exact dact))
    · show relRes18 b (z,0) u < 2 ↔ relRes18 b (z,0) (u+18) < 2
      rw [← relRes18_same, ← relRes18_same, ← h18, h.2.1 (z,0)]
    · refine (total _).trans ((prof (u+j) (by omega) (by omega)).2.2.2.2.2.1.mpr fun g => ?_)
      have := (crossing j hj).mp g
      omega
    · have one := (prof (u+j) (by omega) (by omega)).2.2.2.2.1.mpr ⟨(crossing j (by omega)).mpr hj, by omega⟩
      refine ⟨(total _).trans one, Nat.lt_of_not_le fun g => ?_⟩
      exact outward_ne b ((outw _ g).symm.trans ((prof (u+j) (by omega) (by omega)).2.2.2.2.2.2 one))
    · show ind (u+(d-u)) 0 _ + ind (u+(d-u)) 0 _ = 2 ∧ relRes18 b (z,0) (u+(d-u)) = 2
      rw [← eD]
      have two := (total d).trans ((prof d d1 d2).2.2.2.1.mpr rfl)
      have ev := relRes18_double b (z,0) d two
      have l := lt d
      have ge : 2 ≤ relRes18 b (z,0) d := Nat.le_of_not_lt fun g => outward_ne b (dmate.symm.trans (inw _ g))
      exact ⟨two, by omega⟩
  have e16 : lap18 u p 16 = u + 11 := (cut_at18 hc hcut 16).2
  omega

/-- The data at W for the signed column r: the confinement, the weights, the double at 16, and the outward uses of E. -/
def F1OuterW18 (u v p : Nat) (b : Rotor) (r : Int) : Prop :=
  let i := rayCoord18 b r
  let z := rayCoord18 b (r+1)
  let m := pairSide b
  4 ≤ r ∧ r % 2 = 0 ∧ OuterLargeColumn u v i z ∧
  F1Side18 u p (z,0) Side.south [8,9,16,17] ∧
  (∀ (t : Nat) (a : Int), u ≤ t → t < v → ActiveCrossing t a →
    3 ≤ rayCoord18 b a ∧ rayCoord18 b a ≤ r+1) ∧
  BoundaryWeights u v z m.opposite ∧ BoundaryDouble u v z m.opposite (lap18 u p 16) ∧
  F1Side18 u p (i,0) m [8,9,16,17]

/-- **The visits at W.** Under the premises of `f1_large_outer_confinement` its column r satisfies `F1OuterW18`. -/
theorem f1_large_outer_W (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩) :
    ∃ r : Int, F1OuterW18 u v p b r := by
  obtain ⟨-, -, hR, -⟩ := f1_large_crossings u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  obtain ⟨r, r4, rev, houter, hsouth, bounds⟩ :=
    f1_large_outer_confinement u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  obtain ⟨zodd, zfar, weights⟩ := outer_large_column_weights u v hu hv huv h _ _ houter
  have out : edgeWeight u v ⟨(rayCoord18 b (r+1),0),(pairSide b).opposite.opposite⟩ ≤ 1 := by
    rw [opposite_twice]
    rcases ray_cases b with ⟨m, e⟩ | ⟨m, e⟩
    · rw [m]
      rcases weights with ⟨-, -, k⟩ | ⟨k, -⟩
      · exact k
      · rw [e, e] at k; omega
    · rw [m]
      rcases weights with ⟨k, -⟩ | ⟨-, -, k⟩
      · rw [e, e] at k; omega
      · exact k
  have sW := ind_side18 hc hcut hsouth
  have sR := ind_side18 hc hcut hR
  have four : 4 ≤ edgeWeight u v ⟨(rayCoord18 b (r+1),0),Side.south⟩ := by
    rw [edgeWeight_window18 h18, slotSum_congr _ _ 18 sW]
    decide
  -- an inward use of W is an outward use of E, and needs a crossing at W
  have link : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b (r+1),0),(pairSide b).opposite⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b (r+1),0),Side.south⟩ := by
    intro t t1 t2 g
    rw [← ray_link, onGamma_cross] at g
    obtain ⟨j, rfl⟩ : ∃ j, t = u + j := ⟨t - u, by omega⟩
    have hj : j < 18 := by omega
    by_cases c : j = 3 ∨ j = 4 ∨ j = 11 ∨ j = 12
    · refine used_ind18 ((sW j hj).trans (ite_eq_left ?_))
      rcases c with rfl | rfl | rfl | rfl <;> decide
    · refine absurd g ?_
      by_cases c13 : j = 13
      · refine inner_excludes _ b r r4 rev (Or.inl ?_)
        have k := ((hl.2 0 (by decide)).2.2.2.2.2.1.mpr rfl).1
        rw [(cut_at18 hc hcut 0).2] at k
        rw [c13]
        exact k
      · by_cases cR : j = 5 ∨ j = 6 ∨ j = 15 ∨ j = 16
        · refine inner_excludes _ b r r4 rev (Or.inr (used_ind18 ((sR j hj).trans (ite_eq_left ?_))))
          rcases cR with rfl | rfl | rfl | rfl <;> decide
        · exact loop_ray_silent ((loop_at18 hc hcut hl j hj c13).resolve_left fun k => k.2 (by omega)) b r (by omega) _
  obtain ⟨wW, d, dW⟩ := four_south_boundary u v (Nat.le_of_lt huv) h _ _ (pair_horizontal b) zfar four out link
  have eD := W_double_at u v p h18 h b hc hcut _ zodd zfar hsouth d dW
  subst eD
  refine ⟨r, r4, rev, houter, hsouth, bounds, wW, dW, fun k hk => ?_⟩
  have w := (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1 k hk
  rw [← hsouth k hk, ← onGamma_cross, ray_link]
  exact ((dW.2.2.2.2.2 _ w.1 w.2.1).1).trans ⟨fun g => g.2, fun g => ⟨zfar, g⟩⟩

/-! ## The cell E -/

/-- The data at E for the signed column r, with the last two inward offsets c < d. -/
def F1OuterE18 (u v p : Nat) (b : Rotor) (r : Int) (c d : Nat) : Prop :=
  let x : Cell := (rayCoord18 b r,0)
  6 ≤ r ∧ edgeWeight u v ⟨x,Side.north⟩ = 8 ∧
  c ∈ [0,2,3] ∧ d ∈ [0,2,3] ∧ c < d ∧
  F1Side18 u p x Side.south [] ∧
  F1Side18 u p x (pairSide b).opposite [10,11,c,d] ∧
  F1Side18 u p x Side.north [8,9,10,11,16,17,c,d] ∧
  relRes18 b x (lap18 u p 16) = 2

/-- The pairs c < d among 0, 2, 3. -/
private theorem last_pairs {c d : Nat} (hc : c ∈ [0,2,3]) (hd : d ∈ [0,2,3]) (hlt : c < d) :
    (c = 0 ∧ d = 2) ∨ (c = 0 ∧ d = 3) ∨ (c = 2 ∧ d = 3) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
  omega

/-- **The visits at W and E**, for a common r. -/
theorem f1_large_outer_lower (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩) :
    ∃ (r : Int) (c d : Nat), F1OuterW18 u v p b r ∧ F1OuterE18 u v p b r c d := by
  obtain ⟨r, hW⟩ := f1_large_outer_W u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  have hW' := hW
  obtain ⟨r4, rev, -, -, -, -, -, outE⟩ := hW
  have xeven : rayCoord18 b r % 2 = 0 := by
    rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> omega
  have xne : rayCoord18 b r ≠ 0 := by
    rcases ray_cases b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> omega
  have south : ∀ t, ind t 0 ⟨(rayCoord18 b r,0),Side.south⟩ = 0 := fun t => ind_axis_even t 0 _ xeven xne
  have col := colour_even xeven
  have lap : ∀ t, CellLap18 (relRes18 b (rayCoord18 b r,0) t) (ind t 0 ⟨(rayCoord18 b r,0),Side.north⟩) 0
      (ind t 0 ⟨(rayCoord18 b r,0),(pairSide b).opposite⟩) (ind t 0 ⟨(rayCoord18 b r,0),pairSide b⟩) := fun t => by
    have k := cell_lap18 t (rayCoord18 b r,0) b (pairSide b).opposite (pairSide b)
      (by rw [col]; cases b <;> decide) (by rw [col]; cases b <;> decide)
      (by rw [col]; cases b <;> decide) (by rw [col]; cases b <;> decide)
    rwa [south] at k
  have step : ∀ t, relRes18 b (rayCoord18 b r,0) (t+1) =
      (relRes18 b (rayCoord18 b r,0) t + (ind t 0 ⟨(rayCoord18 b r,0),Side.north⟩ + 0)) % 4 := fun t => by
    have k := relRes18_step b (rayCoord18 b r,0) t
    rwa [south] at k
  have sE := ind_side18 hc hcut outE
  obtain ⟨res, c, d, hc3, hd3, hlt, inE, northE⟩ := E_word (a := fun j => relRes18 b (rayCoord18 b r,0) (u+j))
    (n := fun j => ind (u+j) 0 ⟨(rayCoord18 b r,0),Side.north⟩)
    (i := fun j => ind (u+j) 0 ⟨(rayCoord18 b r,0),(pairSide b).opposite⟩)
    (o := fun j => ind (u+j) 0 ⟨(rayCoord18 b r,0),pairSide b⟩)
    (fun j => lap (u+j)) (fun j => step (u+j))
    (by
      show relRes18 b (rayCoord18 b r,0) u < 2 ↔ relRes18 b (rayCoord18 b r,0) (u+18) < 2
      rw [← relRes18_same, ← relRes18_same, ← h18, h.2.1 (rayCoord18 b r,0)])
    (fun j hj c => ind_unused18 (loop_ray_silent
      ((loop_at18 hc hcut hl j hj (by omega)).resolve_left fun k => k.2 c) b r (by omega) _))
    (sE 3 (by decide)) (sE 4 (by decide)) (sE 11 (by decide)) (sE 12 (by decide))
    (sE 5 (by decide)) (sE 6 (by decide)) (sE 13 (by decide)) (sE 15 (by decide)) (sE 16 (by decide))
  have pairs := last_pairs hc3 hd3 hlt
  have weight : edgeWeight u v ⟨(rayCoord18 b r,0),Side.north⟩ = 8 := by
    rw [edgeWeight_window18 h18, slotSum_congr _ _ 18 northE]
    rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨r, c, d, hW', ?_, weight, hc3, hd3, hlt, fun k _ => ⟨fun g => ?_, fun g => absurd g List.not_mem_nil⟩, ?_, ?_, ?_⟩
  · -- r = 4 would give T the north weight 8
    have seven := f1_large_north_seven u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
    have ne : r ≠ 4 := fun e => by
      have x : cellT18 b = (rayCoord18 b r,0) := by rw [e]; cases b <;> rfl
      rw [x, weight] at seven
      exact absurd seven (by decide)
    omega
  · exact absurd ((ind_used18 g).symm.trans (south _)) (by decide)
  · refine side_of_ind18 hc hcut _ inE ?_
    rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · refine side_of_ind18 hc hcut _ northE ?_
    rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rw [(cut_at18 hc hcut 16).2]
    exact res

end TurmiteLean.Highways.PlateauEighteenLap
