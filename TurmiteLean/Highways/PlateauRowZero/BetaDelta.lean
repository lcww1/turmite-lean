import TurmiteLean.Highways.PlateauRowZero.SixLapWindow

/-!
# The β/δ classification of a five-visit row-zero cell

Under the common return-pair binders with `v ≤ u + ρ + 8`, let `y = (i, 0)` be a five-visit row-zero mask cell and `p`
its horizontal side of label difference one; `e = p.opposite` has label difference zero. Put `a = v − 7`.

* `five_visit_support_even`: the counter of `p` is even at `u`.
* `five_visit_beta_delta`: over the whole interval `[u, v)` the cell follows exactly one of two complete schedules,
  `BetaSchedule` (p used at offset 6) or `DeltaSchedule` (p used at offset 4), with offsets counted from `a`.

**Route.** The symbol at `u` is even and equals the sum of the two horizontal counters modulo four; `e` has an even
counter, hence so has `p`. The counter of `p` rises once on `[a, v)`, on an even lap (`countAt_mod_two_on_gamma`), so at
offset `j ∈ {0, 2, 4, 6}`. The tile at `a + k` is that of `u` (which pairs `e` with south) exactly when the number `K` of
visits since `a` satisfies `K % 4 < 2`. The mirror pairing of the even lap `a` (resp. `a + 2`) excludes `j = 0`
(resp. `j = 2`). No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## The two schedules -/

/-- **The β schedule** of the horizontal side `p` of `y = (i, 0)` over `[u, v)`, offsets from `a = v − 7`:
`p` at 6; `p.opposite` at 0, 1, 4, 5; south at 0, 1; north at 4, 5, 6; no double visit. -/
def BetaSchedule (u v : Nat) (i : Int) (p : Side) : Prop :=
  ∀ t : Nat, u ≤ t → t < v →
    (OnGamma (lapIter t Parity.blank) ⟨(i, 0), p⟩ ↔ t + 1 = v) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i, 0), p.opposite⟩ ↔ (t + 7 = v ∨ t + 6 = v ∨ t + 3 = v ∨ t + 2 = v)) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i, 0), Side.south⟩ ↔ (t + 7 = v ∨ t + 6 = v)) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i, 0), Side.north⟩ ↔ (t + 3 = v ∨ t + 2 = v ∨ t + 1 = v)) ∧
    visitCount (lapIter t Parity.blank) (i, 0) ≠ 2

/-- **The δ schedule** of the horizontal side `p` of `y = (i, 0)` over `[u, v)`, offsets from `a = v − 7`:
`p` at 4; `p.opposite` at 0, 1, 4, 5; south at 0, 1, 4, 5; north at 4; the double visit at 4. -/
def DeltaSchedule (u v : Nat) (i : Int) (p : Side) : Prop :=
  ∀ t : Nat, u ≤ t → t < v →
    (OnGamma (lapIter t Parity.blank) ⟨(i, 0), p⟩ ↔ t + 3 = v) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i, 0), p.opposite⟩ ↔ (t + 7 = v ∨ t + 6 = v ∨ t + 3 = v ∨ t + 2 = v)) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i, 0), Side.south⟩ ↔ (t + 7 = v ∨ t + 6 = v ∨ t + 3 = v ∨ t + 2 = v)) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i, 0), Side.north⟩ ↔ t + 3 = v) ∧
    (visitCount (lapIter t Parity.blank) (i, 0) = 2 ↔ t + 3 = v)

/-! ## Small helpers -/

theorem gi_eq {σ τ : SymbolField} {q r : LatticeHalfEdge} (hh : OnGamma σ q ↔ OnGamma τ r) :
    gammaIndicator σ q = gammaIndicator τ r := by
  unfold gammaIndicator
  by_cases hq : OnGamma σ q
  · have hr : OnGamma τ r := hh.mp hq
    simp [hq, hr]
  · have hr : ¬ OnGamma τ r := fun hr => hq (hh.mpr hr)
    simp [hq, hr]

theorem ind_of_iff (a k : Nat) (q : LatticeHalfEdge) (c : Prop)
    (hc : OnGamma (lapIter (a + k) Parity.blank) q ↔ c) : (c → ind a k q = 1) ∧ (¬ c → ind a k q = 0) :=
  ⟨fun h1 => (ind_one_iff a k q).mpr (hc.mpr h1), fun h1 => (ind_zero_iff a k q).mpr (fun g => h1 (hc.mp g))⟩

theorem count_succ_off (a k : Nat) (q : LatticeHalfEdge) :
    countAt (a + (k + 1)) q = countAt (a + k) q + ind a k q := by
  have h1 := countAt_offset a q (k + 1)
  have h2 := countAt_offset a q k
  have h3 : indSum a q (k + 1) = indSum a q k + ind a k q := rfl
  omega

theorem total_succ_off (a m : Nat) (y : Cell) (B : Nat) (hB : B ≤ blankVisitTotal a y) :
    blankVisitTotal (a + (m + 1)) y - B = (blankVisitTotal (a + m) y - B) + vis a m y := by
  have s := TurmiteLean.Parity.blankVisitTotal_succ (a + m) y
  have mono := blankVisitTotal_mono (show a ≤ a + m by omega) y
  show blankVisitTotal (a + m + 1) y - B = _
  unfold vis
  omega

/-! ## The tile rule -/

/-- The finite tile table: if the tile of rotor `r₀` pairs `p.opposite` with south, the tile of rotor `r` pairs south
with `p.opposite` and north with `p` when `r = r₀`, and the other way round when `r ≠ r₀`. -/
theorem tile_table (c : Bool) (r0 r : Rotor) (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (h0 : (Tile.ofRotor c r0).mate p.opposite = Side.south) :
    (r = r0 → (Tile.ofRotor c r).mate Side.south = p.opposite ∧ (Tile.ofRotor c r).mate Side.north = p) ∧
    (r ≠ r0 → (Tile.ofRotor c r).mate Side.south = p ∧ (Tile.ofRotor c r).mate Side.north = p.opposite) := by
  rcases hp with rfl | rfl <;> cases c <;> cases r0 <;> cases r <;> revert h0 <;> decide

/-- The rotor at `t` is that at `w` exactly when the visits since `w` number `K` with `K % 4 < 2` (even symbol at `w`). -/
theorem rotor_switch (t w K : Nat) (y : Cell) (hK : blankVisitTotal t y = blankVisitTotal w y + K)
    (hw : (lapIter w Parity.blank y).val % 2 = 0) :
    (K % 4 < 2 → rotorOf (lapIter t Parity.blank y) = rotorOf (lapIter w Parity.blank y)) ∧
    (2 ≤ K % 4 → rotorOf (lapIter t Parity.blank y) ≠ rotorOf (lapIter w Parity.blank y)) := by
  have a := blank_symbol_val_eq_visitTotal_mod_four t y
  have b := blank_symbol_val_eq_visitTotal_mod_four w y
  unfold rotorOf
  constructor
  · intro hk
    split <;> split <;> first | rfl | (exfalso; omega)
  · intro hk
    split <;> split <;> first | (exfalso; omega) | decide

/-- **The tile rule at a row-zero mask cell.** South follows `p.opposite` and north follows `p` while `K % 4 < 2`;
they are exchanged when `2 ≤ K % 4`, `K` the visits since `u`. -/
theorem tile_gamma (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (i : Int) (hx : returnMask u v (i, 0)) (hsym : (lapIter u Parity.blank (i, 0)).val % 2 = 0)
    (p : Side) (hp : p = Side.east ∨ p = Side.west) (hde : labelDifference u v ⟨(i, 0), p.opposite⟩ = 0)
    (t K : Nat) (hK : blankVisitTotal t (i, 0) = blankVisitTotal u (i, 0) + K) :
    (K % 4 < 2 →
      (OnGamma (lapIter t Parity.blank) ⟨(i, 0), Side.south⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(i, 0), p.opposite⟩) ∧
      (OnGamma (lapIter t Parity.blank) ⟨(i, 0), Side.north⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(i, 0), p⟩)) ∧
    (2 ≤ K % 4 →
      (OnGamma (lapIter t Parity.blank) ⟨(i, 0), Side.south⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(i, 0), p⟩) ∧
      (OnGamma (lapIter t Parity.blank) ⟨(i, 0), Side.north⟩ ↔
        OnGamma (lapIter t Parity.blank) ⟨(i, 0), p.opposite⟩)) := by
  have hpe : p.opposite = Side.east ∨ p.opposite = Side.west := by
    rcases hp with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have m := nonsupport_mate_south u v hu hv h i hx p.opposite hpe hde
  rw [tiling_apply] at m
  have tt := tile_table (oddColour (i, 0)) (rotorOf (lapIter u Parity.blank (i, 0)))
    (rotorOf (lapIter t Parity.blank (i, 0))) p hp m
  have rs := rotor_switch t u K (i, 0) hK hsym
  have gS := onGamma_mate (lapIter t Parity.blank) (i, 0) Side.south
  have gN := onGamma_mate (lapIter t Parity.blank) (i, 0) Side.north
  rw [tiling_apply] at gS gN
  constructor
  · intro hk
    obtain ⟨a1, a2⟩ := tt.1 (rs.1 hk)
    rw [a1] at gS
    rw [a2] at gN
    exact ⟨gS.symm, gN.symm⟩
  · intro hk
    obtain ⟨a1, a2⟩ := tt.2 (rs.2 hk)
    rw [a1] at gS
    rw [a2] at gN
    exact ⟨gS.symm, gN.symm⟩

/-! ## The finite classification -/

/-- The abstract seven-lap table: `E`, `P`, `N`, `S` the Γ indicators of `p.opposite`, `p`, north and south at the
offsets, `C` the counter of `p`, `K` the visits since the window opened. -/
theorem bd_core (E P N S C K : Nat → Nat) (a : Nat) (ha : a % 2 = 0)
    (e0 : E 0 = 1) (e1 : E 1 = 1) (e2 : E 2 = 0) (e3 : E 3 = 0) (e4 : E 4 = 1) (e5 : E 5 = 1) (e6 : E 6 = 0)
    (hP : ∀ k, P k ≤ 1) (hC : ∀ k, C (k + 1) = C k + P k) (hC0 : C 0 % 2 = 0) (hC7 : C 7 = C 0 + 1)
    (hpar : ∀ k, P k = 1 → C k % 2 = (a + k) % 2)
    (hK : ∀ k, K (k + 1) = K k + (E k + P k)) (hK0 : K 0 = 0)
    (hT : ∀ k, (K k % 4 < 2 → S k = E k ∧ N k = P k) ∧ (2 ≤ K k % 4 → S k = P k ∧ N k = E k))
    (hM : ∀ k, (k = 0 ∨ k = 2) → S k = S (k + 1)) :
    (P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0 ∧ P 3 = 0 ∧ P 4 = 0 ∧ P 5 = 0 ∧ P 6 = 1 ∧
      S 0 = 1 ∧ S 1 = 1 ∧ S 2 = 0 ∧ S 3 = 0 ∧ S 4 = 0 ∧ S 5 = 0 ∧ S 6 = 0 ∧
      N 0 = 0 ∧ N 1 = 0 ∧ N 2 = 0 ∧ N 3 = 0 ∧ N 4 = 1 ∧ N 5 = 1 ∧ N 6 = 1) ∨
    (P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0 ∧ P 3 = 0 ∧ P 4 = 1 ∧ P 5 = 0 ∧ P 6 = 0 ∧
      S 0 = 1 ∧ S 1 = 1 ∧ S 2 = 0 ∧ S 3 = 0 ∧ S 4 = 1 ∧ S 5 = 1 ∧ S 6 = 0 ∧
      N 0 = 0 ∧ N 1 = 0 ∧ N 2 = 0 ∧ N 3 = 0 ∧ N 4 = 1 ∧ N 5 = 0 ∧ N 6 = 0) := by
  have p0 := hP 0; have p1 := hP 1; have p2 := hP 2; have p3 := hP 3
  have p4 := hP 4; have p5 := hP 5; have p6 := hP 6
  have c1 : C 1 = C 0 + P 0 := hC 0
  have c2 : C 2 = C 1 + P 1 := hC 1
  have c3 : C 3 = C 2 + P 2 := hC 2
  have c4 : C 4 = C 3 + P 3 := hC 3
  have c5 : C 5 = C 4 + P 4 := hC 4
  have c6 : C 6 = C 5 + P 5 := hC 5
  have c7 : C 7 = C 6 + P 6 := hC 6
  have k1 : K 1 = K 0 + (E 0 + P 0) := hK 0
  have k2 : K 2 = K 1 + (E 1 + P 1) := hK 1
  have k3 : K 3 = K 2 + (E 2 + P 2) := hK 2
  have k4 : K 4 = K 3 + (E 3 + P 3) := hK 3
  have k5 : K 5 = K 4 + (E 4 + P 4) := hK 4
  have k6 : K 6 = K 5 + (E 5 + P 5) := hK 5
  have m0 : S 0 = S 1 := hM 0 (Or.inl rfl)
  have m2 : S 2 = S 3 := hM 2 (Or.inr rfl)
  have t0 := hT 0; have t1 := hT 1; have t2 := hT 2; have t3 := hT 3
  have t4 := hT 4; have t5 := hT 5; have t6 := hT 6
  rcases (show P 0 = 0 ∨ P 0 = 1 by omega) with h0 | h0
  · rcases (show P 1 = 0 ∨ P 1 = 1 by omega) with h1 | h1
    · rcases (show P 2 = 0 ∨ P 2 = 1 by omega) with h2 | h2
      · rcases (show P 3 = 0 ∨ P 3 = 1 by omega) with h3 | h3
        · rcases (show P 4 = 0 ∨ P 4 = 1 by omega) with h4 | h4
          · rcases (show P 5 = 0 ∨ P 5 = 1 by omega) with h5 | h5
            · have h6 : P 6 = 1 := by omega
              left
              obtain ⟨s0, n0⟩ := t0.1 (by omega)
              obtain ⟨s1, n1⟩ := t1.1 (by omega)
              obtain ⟨s2, n2⟩ := t2.2 (by omega)
              obtain ⟨s3, n3⟩ := t3.2 (by omega)
              obtain ⟨s4, n4⟩ := t4.2 (by omega)
              obtain ⟨s5, n5⟩ := t5.2 (by omega)
              obtain ⟨s6, n6⟩ := t6.1 (by omega)
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
            · exfalso
              have := hpar 5 h5
              omega
          · have h5 : P 5 = 0 := by omega
            have h6 : P 6 = 0 := by omega
            right
            obtain ⟨s0, n0⟩ := t0.1 (by omega)
            obtain ⟨s1, n1⟩ := t1.1 (by omega)
            obtain ⟨s2, n2⟩ := t2.2 (by omega)
            obtain ⟨s3, n3⟩ := t3.2 (by omega)
            obtain ⟨s4, n4⟩ := t4.2 (by omega)
            obtain ⟨s5, n5⟩ := t5.1 (by omega)
            obtain ⟨s6, n6⟩ := t6.1 (by omega)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
        · exfalso
          have := hpar 3 h3
          omega
      · exfalso
        have h3 : P 3 = 0 := by omega
        obtain ⟨s2, -⟩ := t2.2 (by omega)
        obtain ⟨s3, -⟩ := t3.2 (by omega)
        omega
    · exfalso
      have := hpar 1 h1
      omega
  · exfalso
    have h1 : P 1 = 0 := by omega
    obtain ⟨s0, -⟩ := t0.1 (by omega)
    obtain ⟨s1, -⟩ := t1.2 (by omega)
    omega

/-! ## Target 1 -/

/-- **The supporting side of a five-visit row-zero cell has an even counter at `u`.** -/
theorem five_visit_support_even (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i, 0), p⟩ = 1) :
    countAt u ⟨(i, 0), p⟩ % 2 = 0 := by
  have hx := hX.1
  have rs := (row_support_eight u v hu hv huv h ρ hρ hg i hx).1
  have ho := (five_visit_neighbour u v hu hv huv h ρ hρ hg i hX).1
  have sym := (odd_mask_reduction_eight u v hu hv huv h ρ hρ hg i hx ho).1.1
  have bv := blank_symbol_val_eq_visitTotal_mod_four u (i, 0)
  rw [blankVisitTotal_eq_count] at bv
  rcases hp with rfl | rfl
  · have hdw : labelDifference u v ⟨(i, 0), Side.west⟩ = 0 := by
      rcases rs with ⟨_, b, _⟩ | ⟨a, _, _⟩
      · exact b
      · exact absurd (a.symm.trans hd) (by decide)
    have ew := nonsupport_history_zero u v hu hv h i hx Side.west (Or.inr rfl) hdw
    omega
  · have hde : labelDifference u v ⟨(i, 0), Side.east⟩ = 0 := by
      rcases rs with ⟨_, b, _⟩ | ⟨a, _, _⟩
      · exact absurd (b.symm.trans hd) (by decide)
      · exact a
    have ee := nonsupport_history_zero u v hu hv h i hx Side.east (Or.inl rfl) hde
    omega

/-! ## Target 2 -/

/-- The schedules are disjoint: they disagree on `p` at the lap `v − 1`. -/
theorem beta_delta_disjoint (u v : Nat) (huv : u < v) (i : Int) (p : Side) :
    ¬ (BetaSchedule u v i p ∧ DeltaSchedule u v i p) := by
  intro ⟨hb, hdl⟩
  have b := (hb (v - 1) (by omega) (by omega)).1
  have d := (hdl (v - 1) (by omega) (by omega)).1
  have g := b.mpr (by omega)
  have := d.mp g
  omega

/-- **A five-visit row-zero cell follows exactly one of the β and δ schedules.** -/
theorem five_visit_beta_delta (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (i : Int) (hX : returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i, 0), p⟩ = 1) :
    (BetaSchedule u v i p ∨ DeltaSchedule u v i p) ∧
    ¬ (BetaSchedule u v i p ∧ DeltaSchedule u v i p) := by
  refine ⟨?_, beta_delta_disjoint u v huv i p⟩
  have hx := hX.1
  have rs := (row_support_eight u v hu hv huv h ρ hρ hg i hx).1
  have hpe : p.opposite = Side.east ∨ p.opposite = Side.west := by
    rcases hp with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hde : labelDifference u v ⟨(i, 0), p.opposite⟩ = 0 := by
    rcases hp with rfl | rfl
    · rcases rs with ⟨_, b, _⟩ | ⟨a, _, _⟩
      · exact b
      · exact absurd (a.symm.trans hd) (by decide)
    · rcases rs with ⟨_, b, _⟩ | ⟨a, _, _⟩
      · exact absurd (b.symm.trans hd) (by decide)
      · exact a
  have hwp : edgeWeight u v ⟨(i, 0), p⟩ = 1 := by
    rcases hp with rfl | rfl
    · rcases rs with ⟨_, _, w⟩ | ⟨a, _, _⟩
      · exact w
      · exact absurd (a.symm.trans hd) (by decide)
    · rcases rs with ⟨_, b, _⟩ | ⟨_, _, w⟩
      · exact absurd (b.symm.trans hd) (by decide)
      · exact w
  obtain ⟨hq, hz⟩ := five_visit_quiet u v hu hv huv h ρ hρ hg i hX
  have g7 := five_visit_gap_ge_seven_core u v hu hv huv h ρ hρ i hX
  have ho := (five_visit_neighbour u v hu hv huv h ρ hρ hg i hX).1
  have hsym := (odd_mask_reduction_eight u v hu hv huv h ρ hρ hg i hx ho).1.1
  have hc0 := five_visit_support_even u v hu hv huv h ρ hρ hg i hX p hp hd
  have qp := quiet_count u (i, 0) (v - 7 - u) hz p hp
  rw [show u + (v - 7 - u) = v - 7 by omega] at qp
  have bvA : blankVisitTotal (v - 7) (i, 0) = blankVisitTotal u (i, 0) := by
    rw [blankVisitTotal_eq_count, blankVisitTotal_eq_count]
    have qE := quiet_count u (i, 0) (v - 7 - u) hz Side.east (Or.inl rfl)
    have qW := quiet_count u (i, 0) (v - 7 - u) hz Side.west (Or.inr rfl)
    rw [show u + (v - 7 - u) = v - 7 by omega] at qE qW
    omega
  have hvis : ∀ k, vis (v - 7) k (i, 0) = ind (v - 7) k ⟨(i, 0), p.opposite⟩ + ind (v - 7) k ⟨(i, 0), p⟩ := by
    intro k
    have := ind_opp (v - 7) k (i, 0) p
    omega
  -- the schedule of `p.opposite`
  have tt := five_visit_timetable u v hu hv huv h ρ hρ hg i hX p.opposite hpe hde
  have E0 := (ind_of_iff (v - 7) 0 _ _ (tt (v - 7 + 0) (by omega) (by omega))).1 (by omega)
  have E1 := (ind_of_iff (v - 7) 1 _ _ (tt (v - 7 + 1) (by omega) (by omega))).1 (by omega)
  have E2 := (ind_of_iff (v - 7) 2 _ _ (tt (v - 7 + 2) (by omega) (by omega))).2 (by omega)
  have E3 := (ind_of_iff (v - 7) 3 _ _ (tt (v - 7 + 3) (by omega) (by omega))).2 (by omega)
  have E4 := (ind_of_iff (v - 7) 4 _ _ (tt (v - 7 + 4) (by omega) (by omega))).1 (by omega)
  have E5 := (ind_of_iff (v - 7) 5 _ _ (tt (v - 7 + 5) (by omega) (by omega))).1 (by omega)
  have E6 := (ind_of_iff (v - 7) 6 _ _ (tt (v - 7 + 6) (by omega) (by omega))).2 (by omega)
  have hB : blankVisitTotal u (i, 0) ≤ blankVisitTotal (v - 7) (i, 0) := by omega
  have vals := bd_core
    (fun k => ind (v - 7) k ⟨(i, 0), p.opposite⟩) (fun k => ind (v - 7) k ⟨(i, 0), p⟩)
    (fun k => ind (v - 7) k ⟨(i, 0), Side.north⟩) (fun k => ind (v - 7) k ⟨(i, 0), Side.south⟩)
    (fun k => countAt (v - 7 + k) ⟨(i, 0), p⟩)
    (fun k => blankVisitTotal (v - 7 + k) (i, 0) - blankVisitTotal u (i, 0))
    (v - 7) (by omega) E0 E1 E2 E3 E4 E5 E6
    (fun k => ind_le_one (v - 7) k _)
    (fun k => count_succ_off (v - 7) k _)
    (by show countAt (v - 7) ⟨(i, 0), p⟩ % 2 = 0; omega)
    (by
      show countAt (v - 7 + 7) ⟨(i, 0), p⟩ = countAt (v - 7) ⟨(i, 0), p⟩ + 1
      rw [show v - 7 + 7 = v by omega]
      have := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(i, 0), p⟩
      omega)
    (fun k hk => countAt_mod_two_on_gamma (v - 7 + k) _ ((ind_one_iff (v - 7) k _).mp hk))
    (fun k => by
      show blankVisitTotal (v - 7 + (k + 1)) (i, 0) - blankVisitTotal u (i, 0) =
        (blankVisitTotal (v - 7 + k) (i, 0) - blankVisitTotal u (i, 0)) +
          (ind (v - 7) k ⟨(i, 0), p.opposite⟩ + ind (v - 7) k ⟨(i, 0), p⟩)
      have s := total_succ_off (v - 7) k (i, 0) _ hB
      have := hvis k
      omega)
    (by show blankVisitTotal (v - 7) (i, 0) - blankVisitTotal u (i, 0) = 0; omega)
    (fun k => by
      have mono := blankVisitTotal_mono (show v - 7 ≤ v - 7 + k by omega) (i, 0)
      have tg := tile_gamma u v hu hv h i hx hsym p hp hde (v - 7 + k)
        (blankVisitTotal (v - 7 + k) (i, 0) - blankVisitTotal u (i, 0)) (by omega)
      exact ⟨fun c => ⟨gi_eq (tg.1 c).1, gi_eq (tg.1 c).2⟩, fun c => ⟨gi_eq (tg.2 c).1, gi_eq (tg.2 c).2⟩⟩)
    (fun k hk => gi_eq (mirror_pairing (v - 7 + k) (by omega) i))
  -- the quiet prefix
  have quiet : ∀ t, u ≤ t → t < v - 7 →
      visitCount (lapIter t Parity.blank) (i, 0) = 0 ∧ ∀ q : Side, ¬ OnGamma (lapIter t Parity.blank) ⟨(i, 0), q⟩ := by
    intro t h1 h2
    have z := hz (t - u) (by omega)
    have zi : ∀ q : Side, ¬ OnGamma (lapIter (u + (t - u)) Parity.blank) ⟨(i, 0), q⟩ := by
      intro q
      have o := ind_opp u (t - u) (i, 0) q
      exact (ind_zero_iff u (t - u) ⟨(i, 0), q⟩).mp (by omega)
    have zv : vis u (t - u) (i, 0) = visitCount (lapIter (u + (t - u)) Parity.blank) (i, 0) := rfl
    rw [show u + (t - u) = t by omega] at zi zv
    exact ⟨by omega, zi⟩
  rcases vals with
      ⟨P0, P1, P2, P3, P4, P5, P6, S0, S1, S2, S3, S4, S5, S6, N0, N1, N2, N3, N4, N5, N6⟩ |
      ⟨P0, P1, P2, P3, P4, P5, P6, S0, S1, S2, S3, S4, S5, S6, N0, N1, N2, N3, N4, N5, N6⟩
  · left
    intro t h1 h2
    rcases (show t < v - 7 ∨ v - 7 ≤ t by omega) with ht | ht
    · obtain ⟨z, ng⟩ := quiet t h1 ht
      exact ⟨iff_of_false (ng _) (by omega), iff_of_false (ng _) (by omega), iff_of_false (ng _) (by omega),
        iff_of_false (ng _) (by omega), by omega⟩
    · obtain ⟨k, rfl⟩ : ∃ k, t = v - 7 + k := ⟨t - (v - 7), by omega⟩
      have hk : k < 7 := by omega
      have hvk : visitCount (lapIter (v - 7 + k) Parity.blank) (i, 0) = vis (v - 7) k (i, 0) := rfl
      rw [hvk, hvis k, ← ind_one_iff (v - 7) k, ← ind_one_iff (v - 7) k, ← ind_one_iff (v - 7) k,
        ← ind_one_iff (v - 7) k]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (constructor <;> intro <;> omega)
  · right
    intro t h1 h2
    rcases (show t < v - 7 ∨ v - 7 ≤ t by omega) with ht | ht
    · obtain ⟨z, ng⟩ := quiet t h1 ht
      exact ⟨iff_of_false (ng _) (by omega), iff_of_false (ng _) (by omega), iff_of_false (ng _) (by omega),
        iff_of_false (ng _) (by omega), iff_of_false (by omega) (by omega)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, t = v - 7 + k := ⟨t - (v - 7), by omega⟩
      have hk : k < 7 := by omega
      have hvk : visitCount (lapIter (v - 7 + k) Parity.blank) (i, 0) = vis (v - 7) k (i, 0) := rfl
      rw [hvk, hvis k, ← ind_one_iff (v - 7) k, ← ind_one_iff (v - 7) k, ← ind_one_iff (v - 7) k,
        ← ind_one_iff (v - 7) k]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (constructor <;> intro <;> omega)

end TurmiteLean.Highways.PlateauRowZero
