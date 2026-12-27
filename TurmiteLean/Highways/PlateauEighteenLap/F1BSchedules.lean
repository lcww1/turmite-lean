import TurmiteLean.Highways.PlateauEighteenLap.F1UpperCorners

/-!
# A closed component at the offset 3, and the two schedules of the link V₂-J₂

**General helpers.** `offset_three_closed_ports` holds for every configuration T with the eight listed tile pairings. No walk, lap
or return is assumed. The private lemmas on tiles, residues, one lap and counters hold for an arbitrary symbol, cell or lap of the
actual blank history. The section on sequences is arithmetic: its lemmas assume the listed relations on functions of the index and
mention no stage. The last private lemmas `cut_offsets`, `row_two_uses` and `B_uses` have clock or F1 premises.

**Conditional scope of the F1 results.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return data,
in the case where the outward weight of X is 0 (`ZeroOut18`), with w = 4, the exceptional offset E = 0 and no visit to V at E. The
conclusions are necessary conditions on such a hypothetical pair, for both physical orientations b and with the same b, p and
`slots` throughout. `f1_offset_three_obstruction` uses neither q, nor a double visit to J, nor the position of u. The schedules
also assume q = 4, some double visit to J in [u, v), at no prescribed lap, and that u is at the offset 5. None of these premises
is derived here. It is not shown that a pair, this case or either schedule occurs, or that none does. No periodicity is assumed,
and no stage is evaluated.

**Notation.** As in `F1UpperCorners`: m = `pairSide b` points from O to X, the cells U, V, J lie in row one above O, X, P, and
U₂, V₂, J₂ in row two above these. A is the link U₂-V₂ and B the link V₂-J₂. K = b and K' = `otherBlock b`. Offsets k refer to
`lap18 u p k` and are not stages.

**F1 results.**
* `f1_offset_three_obstruction`: at the offset 3 the cells V₂ and J₂ do not both have a symbol in K'.
* `f1_B_two_schedules`: the offsets of all uses of B are 2, 3 or 16, 17, 2, 3.
* `f1_B_chronology`: the same uses as absolute laps, u + 15, u + 16 or u + 11, u + 12, u + 15, u + 16.

**Argument.** If V₂ and J₂ were both in K' at the offset 3, the 16 sides on O, X, V, J, J₂, V₂, V, U would form a closed union of
components without the south side of O, although the lap uses the north side of O. For the schedules the laps are read forward
from u. Three south uses of U₂ in a row without A would need three symbols in K', so A is used at one of the offsets 8, 9, 10. At
the first use of A the cell V₂ has had no visit since u and is in K'. So at u its south side is paired with B, the counter of B is even at
u, and by the same pairing at v the weight of B is even. The counter at a use has the parity of the lap. This excludes 17 without
16, and if 16 is used without 17 it leaves only the uses 16, 3. In that case the symbols of V₂ and J₂ are both in K' at the offset
3, which is excluded. If 16 and 17 are both used, the symbol of V₂ excludes 0 and forces 2, and if neither is used, that of J₂
does. The parity of the weight then gives the use at 3.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-- The 16 sides on O, X, V, J, J₂, V₂, V, U in cyclic order, two for each arc. Two of the arcs lie in V. -/
def offsetThreePorts18 (b : Rotor) : List LatticeHalfEdge :=
  let m := pairSide b
  let X := pairCell b
  let U := cellU18
  let V := cellV18 b
  let J := cellJ18 b
  [⟨(0,0),Side.north⟩, ⟨(0,0),m⟩,
   ⟨X,m.opposite⟩, ⟨X,Side.north⟩,
   ⟨V,Side.south⟩, ⟨V,m⟩,
   ⟨J,m.opposite⟩, ⟨J,Side.north⟩,
   ⟨above18 J,Side.south⟩, ⟨above18 J,m.opposite⟩,
   ⟨above18 V,m⟩, ⟨above18 V,Side.south⟩,
   ⟨V,Side.north⟩, ⟨V,m.opposite⟩,
   ⟨U,m⟩, ⟨U,Side.south⟩]

/-! ## The closed component, for an arbitrary configuration -/

/-- If both sides of an arc are listed, the list is closed under the tile pairing at these two sides. -/
private theorem arc_closed (T : Configuration) (ports : List LatticeHalfEdge) (c : Cell) (s s' : Side)
    (h : (T c).mate s = s') (h1 : ⟨c,s⟩ ∈ ports) (h2 : ⟨c,s'⟩ ∈ ports) :
    T.internal ⟨c,s⟩ ∈ ports ∧ T.internal ⟨c,s'⟩ ∈ ports := by
  have e1 : T.internal ⟨c,s⟩ = ⟨c,s'⟩ := congrArg (HalfEdge.mk c) h
  have e2 : T.internal ⟨c,s'⟩ = ⟨c,s⟩ := by rw [← e1, Configuration.internal_involutive]
  rw [e1, e2]
  exact ⟨h2, h1⟩

/-- **The closed list.** With the eight tile pairings the 16 sides are closed under crossing and under the tile pairings. They
contain the north but not the south side of O, so these two sides lie on different curves. -/
theorem offset_three_closed_ports (T : Configuration) (b : Rotor)
    (hO : (T (0,0)).mate Side.north = pairSide b)
    (hX : (T (pairCell b)).mate Side.north = (pairSide b).opposite)
    (hVS : (T (cellV18 b)).mate Side.south = pairSide b)
    (hVN : (T (cellV18 b)).mate Side.north = (pairSide b).opposite)
    (hJ : (T (cellJ18 b)).mate Side.north = (pairSide b).opposite)
    (hJ2 : (T (above18 (cellJ18 b))).mate Side.south = (pairSide b).opposite)
    (hV2 : (T (above18 (cellV18 b))).mate Side.south = pairSide b)
    (hU : (T cellU18).mate Side.south = pairSide b) :
    let ports := offsetThreePorts18 b
    (∀ r, r ∈ ports → cross r ∈ ports) ∧
    (∀ r, r ∈ ports → T.internal r ∈ ports) ∧
    (⟨(0,0),Side.north⟩ : LatticeHalfEdge) ∈ ports ∧
    axisEdge ∉ ports ∧
    ¬ T.CurveConnected axisEdge ⟨(0,0),Side.north⟩ := by
  intro ports
  have cr : ∀ r, r ∈ ports → cross r ∈ ports := by cases b <;> decide
  have mem : (⟨(0,0),Side.north⟩ : LatticeHalfEdge) ∈ ports := by cases b <;> decide
  have out : axisEdge ∉ ports := by cases b <;> decide
  have int : ∀ r, r ∈ ports → T.internal r ∈ ports := by
    have a1 := arc_closed T ports _ _ _ hO (by cases b <;> decide) (by cases b <;> decide)
    have a2 := arc_closed T ports _ _ _ hX (by cases b <;> decide) (by cases b <;> decide)
    have a3 := arc_closed T ports _ _ _ hVS (by cases b <;> decide) (by cases b <;> decide)
    have a4 := arc_closed T ports _ _ _ hJ (by cases b <;> decide) (by cases b <;> decide)
    have a5 := arc_closed T ports _ _ _ hJ2 (by cases b <;> decide) (by cases b <;> decide)
    have a6 := arc_closed T ports _ _ _ hV2 (by cases b <;> decide) (by cases b <;> decide)
    have a7 := arc_closed T ports _ _ _ hVN (by cases b <;> decide) (by cases b <;> decide)
    have a8 := arc_closed T ports _ _ _ hU (by cases b <;> decide) (by cases b <;> decide)
    intro r hr
    simp only [ports, offsetThreePorts18, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a1.1
    · exact a1.2
    · exact a2.2
    · exact a2.1
    · exact a3.1
    · exact a3.2
    · exact a4.2
    · exact a4.1
    · exact a5.1
    · exact a5.2
    · exact a6.2
    · exact a6.1
    · exact a7.1
    · exact a7.2
    · exact a8.2
    · exact a8.1
  exact ⟨cr, int, mem, out, fun g => out ((closed_ports_iff T (· ∈ ports) cr int _ _ g).mpr mem)⟩

/-! ## The offset 3 -/

private theorem rotor_cases (b r : Rotor) : r = b ∨ r = otherBlock b := by cases b <;> cases r <;> decide

private theorem mate_O (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) (otherBlock b)).mate Side.north = pairSide b := by cases b <;> decide

private theorem mate_U (b : Rotor) :
    (Tile.ofRotor (oddColour cellU18) (otherBlock b)).mate Side.south = pairSide b := by cases b <;> decide

private theorem mate_V (b : Rotor) :
    (Tile.ofRotor (oddColour (cellV18 b)) b).mate Side.south = pairSide b ∧
    (Tile.ofRotor (oddColour (cellV18 b)) b).mate Side.north = (pairSide b).opposite := by cases b <;> decide

private theorem mate_J (b : Rotor) :
    (Tile.ofRotor (oddColour (cellJ18 b)) (otherBlock b)).mate Side.north = (pairSide b).opposite := by
  cases b <;> decide

private theorem mate_V2 (b : Rotor) :
    (Tile.ofRotor (oddColour (above18 (cellV18 b))) (otherBlock b)).mate Side.south = pairSide b := by
  cases b <;> decide

private theorem mate_J2 (b : Rotor) :
    (Tile.ofRotor (oddColour (above18 (cellJ18 b))) (otherBlock b)).mate Side.south = (pairSide b).opposite := by
  cases b <;> decide

/-- North is paired with one of the two horizontal sides. -/
private theorem mate_inward (b : Rotor) (T : Tile) : T.mate Side.north ≠ pairSide b →
    T.mate Side.north = (pairSide b).opposite := by cases b <;> cases T <;> decide

/-- **The obstruction at the offset 3.** V₂ and J₂ do not both have a symbol in the block `otherBlock b`. -/
theorem f1_offset_three_obstruction (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0) :
    let σ := lapIter (lap18 u p 3) Parity.blank
    ¬ (rotorOf (σ (above18 (cellV18 b))) = otherBlock b ∧
       rotorOf (σ (above18 (cellJ18 b))) = otherBlock b) := by
  rintro σ ⟨rV2, rJ2⟩
  have three : 3 < 18 := by decide
  have miss : ¬ 0 < visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) := by omega
  have W := (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1 3 three
  have tab : slots = [2,3,8,9,16,17] := by
    rcases hl.1 with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e (by decide)
  obtain ⟨gU, gV, -, -, -, -, -, -, nX⟩ := hl.2 3 three
  have useU : OnGamma σ ⟨cellU18,Side.south⟩ := gU.mpr (Or.inr rfl)
  have useV : OnGamma σ ⟨cellV18 b,Side.south⟩ := gV.mpr (by rw [tab]; decide)
  have rO : rotorOf (σ (0,0)) = otherBlock b := (hc.2.2.2 3 three).1.mpr (by decide)
  have rU : rotorOf (σ cellU18) = otherBlock b :=
    ((f1_timing u v hu hv huv h18 h b p hb hc hz 0 slots hl).1.2 3 (Or.inr rfl)).mpr (Or.inr ⟨miss, by decide⟩)
  have rV : rotorOf (σ (cellV18 b)) = b := (f1_square u v hu hv huv h18 h b p hb hc hz 3 (Or.inr rfl) rU useV).1
  have rJ : rotorOf (σ (cellJ18 b)) = otherBlock b := by
    have link : OnGamma σ ⟨cellV18 b,pairSide b⟩ :=
      (f1_w_four_links u v hu hv huv h18 h b p hb hc hz hw 0 slots hl 3 three).2.mpr
        (Or.inr (Or.inl ⟨rfl, miss, by decide⟩))
    have c : cross ⟨cellV18 b,pairSide b⟩ = ⟨cellJ18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
    have visit : 0 < visitCount σ (cellJ18 b) := by
      refine Nat.pos_of_ne_zero fun z => (visitCount_zero_iff _ _).mp z (pairSide b).opposite ?_
      rw [← c]
      exact (onGamma_cross _ _).mpr link
    obtain ⟨_, _, L, a, d, n, f, -, -, -, -, -, -, order⟩ := f1_w_four_profile u v hu hv huv h18 h b p hb hc hz hw
    obtain ⟨-, -, -, -, -, -, -, -, -, evenL, evenN, -, -, uses⟩ := order
    refine (rotor_cases b _).resolve_left fun e => ?_
    have := ((uses (lap18 u p 3) W.1 W.2.1).2.2.2.2.2 visit).mp e
    omega
  have tX : (tiling σ (pairCell b)).mate Side.north = (pairSide b).opposite := by
    refine mate_inward b _ fun e => nX ?_
    have c : cross ⟨cellV18 b,Side.south⟩ = ⟨pairCell b,Side.north⟩ := by cases b <;> rfl
    have g : OnGamma σ ⟨pairCell b,Side.north⟩ := by
      rw [← c]
      exact (onGamma_cross _ _).mpr useV
    have k := (onGamma_mate σ (pairCell b) Side.north).mpr g
    rwa [e] at k
  have at' : ∀ {x : Cell} {r : Rotor} {s s' : Side}, rotorOf (σ x) = r →
      (Tile.ofRotor (oddColour x) r).mate s = s' → (tiling σ x).mate s = s' := by
    intro x r s s' e k
    rw [tiling_apply, e]
    exact k
  refine (offset_three_closed_ports (tiling σ) b (at' rO (mate_O b)) tX (at' rV (mate_V b).1) (at' rV (mate_V b).2)
    (at' rJ (mate_J b)) (at' rJ2 (mate_J2 b)) (at' rV2 (mate_V2 b)) (at' rU (mate_U b))).2.2.2.2 ?_
  exact (onGamma_cross σ ⟨cellU18,Side.south⟩).mpr useU

/-! ## Sequences: arithmetic only -/

/-- One lap at a cell: a is the residue, n and s are the north and south uses, m and z the uses of the two horizontal sides. From
the block b south is paired with z, from the other block with m. -/
private def Lap (a n s m z : Nat) : Prop :=
  a < 4 ∧ n ≤ 1 ∧ s ≤ 1 ∧ (a < 2 → z = s ∧ m = n) ∧ (2 ≤ a → m = s ∧ z = n)

/-- Without a horizontal use there is no north use, and no visit. -/
private theorem lap_silent {a n s m z : Nat} (h : Lap a n s m z) (h1 : m = 0) (h2 : z = 0) : n = 0 := by
  unfold Lap at h; omega

/-- A use of m without a south use is a single visit from the block b. -/
private theorem lap_north {a n s m z : Nat} (h : Lap a n s m z) (h1 : s = 0) (h2 : m = 1) : a < 2 ∧ n = 1 := by
  unfold Lap at h; omega

/-- A south use without m is a single visit from the block b. -/
private theorem lap_south {a n s m z : Nat} (h : Lap a n s m z) (h1 : s = 1) (h2 : m = 0) : a < 2 ∧ n = 0 := by
  unfold Lap at h; omega

/-- A south use without z is a single visit from the other block. -/
private theorem lap_other {a n s m z : Nat} (h : Lap a n s m z) (h1 : s = 1) (h2 : z = 0) : 2 ≤ a ∧ n = 0 := by
  unfold Lap at h; omega

/-- From the other block m and south are used together. -/
private theorem lap_turn {a n s m z : Nat} (h : Lap a n s m z) (h1 : 2 ≤ a) : m = s := by
  unfold Lap at h; omega

/-- A quantity with increments f does not change while f is 0. -/
private theorem gap {C f : Nat → Nat} (st : ∀ i, C (i+1) = C i + f i) (i n : Nat)
    (h : ∀ j, i ≤ j → j < i + n → f j = 0) : C (i+n) = C i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : C (i+(n+1)) = C (i+n) + f (i+n) := st (i+n)
    rw [e, h (i+n) (Nat.le_add_right _ _) (by omega), ih fun j h1 h2 => h j h1 (by omega)]
    rfl

/-- A residue does not change over laps without a visit. -/
private theorem still {a n s : Nat → Nat} (lt : ∀ i, a i < 4) (st : ∀ i, a (i+1) = (a i + (n i + s i)) % 4) (k : Nat)
    (h : ∀ j, j < k → n j = 0 ∧ s j = 0) : a k = a 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := st k
    have := h k (Nat.lt_succ_self k)
    have := ih fun j hj => h j (by omega)
    have := lt 0
    omega

/-- **The first use of A.** The south side of U₂ is used at 3, 4, 5, and V₂ uses neither its south side nor B before 6. Then A is
used at 3, 4 or 5, and V₂ starts at 0 in the other block. -/
private theorem start_other {aU nU sU Z A aV nV sV B : Nat → Nat}
    (LU : ∀ i, Lap (aU i) (nU i) (sU i) (Z i) (A i)) (SU : ∀ i, aU (i+1) = (aU i + (nU i + sU i)) % 4)
    (LV : ∀ i, Lap (aV i) (nV i) (sV i) (B i) (A i)) (SV : ∀ i, aV (i+1) = (aV i + (nV i + sV i)) % 4)
    (south : ∀ i, 3 ≤ i → i ≤ 5 → sU i = 1) (early : ∀ i, i < 3 → A i = 0)
    (quiet : ∀ i, i < 6 → sV i = 0 ∧ B i = 0) : 2 ≤ aV 0 := by
  -- the first use of A
  have first : ∀ k, k < 6 → (∀ j, j < k → A j = 0) → A k ≠ 0 → 2 ≤ aV 0 := by
    intro k hk before use
    have e := still (fun i => (LV i).1) SV k fun j hj =>
      ⟨lap_silent (LV j) (quiet j (by omega)).2 (before j hj), (quiet j (by omega)).1⟩
    have l := LV k
    have := (quiet k hk).1
    unfold Lap at l
    omega
  by_cases a3 : A 3 = 0
  · by_cases a4 : A 4 = 0
    · by_cases a5 : A 5 = 0
      · -- three single visits of U₂ from the other block are impossible
        have s3 := south 3 (by decide) (by decide)
        have s4 := south 4 (by decide) (by decide)
        have o3 := lap_other (LU 3) s3 a3
        have o4 := lap_other (LU 4) s4 a4
        have o5 := lap_other (LU 5) (south 5 (by decide) (by decide)) a5
        have l3 := (LU 3).1
        have e4 : aU 4 = _ := SU 3
        have e5 : aU 5 = _ := SU 4
        omega
      · refine first 5 (by decide) (fun j hj => ?_) a5
        rcases (show j < 3 ∨ j = 3 ∨ j = 4 by omega) with g | rfl | rfl
        · exact early j g
        · exact a3
        · exact a4
    · refine first 4 (by decide) (fun j hj => ?_) a4
      rcases (show j < 3 ∨ j = 3 by omega) with g | rfl
      · exact early j g
      · exact a3
  · exact first 3 (by decide) early a3

/-- **The parities.** S and C are the counters of the south side of V₂ and of B, with equal parities at 0 and 18. A counter at a use
has the parity of the lap u + i, where u is odd. -/
private theorem use_parities {u : Nat} {S s C B : Nat → Nat} (hu : u % 2 = 1)
    (stS : ∀ i, S (i+1) = S i + s i) (stC : ∀ i, C (i+1) = C i + B i)
    (s0 : ∀ i, i < 18 → i ≠ 15 → i ≠ 16 → s i = 0) (s15 : s 15 = 1) (s16 : s 16 = 1)
    (B0 : ∀ i, i < 18 → ¬ (i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 15 ∨ i = 16) → B i = 0)
    (pS : S 15 % 2 = (u+15) % 2) (pC : ∀ i, B i = 1 → C i % 2 = (u+i) % 2)
    (e0 : S 0 % 2 = C 0 % 2) (e18 : S 18 % 2 = C 18 % 2) :
    (B 12 = 1 → B 11 % 2 = 1) ∧ (B 13 = 1 → (B 11 + B 12) % 2 = 0) ∧
    (B 15 = 1 → (B 11 + B 12 + B 13) % 2 = 0) ∧ (B 11 + B 12 + B 13 + B 15 + B 16) % 2 = 0 := by
  have g1 : S 15 = S 0 := by
    have := gap stS 0 15 fun j _ h => s0 j (by omega) (by omega) (by omega)
    exact this
  have g2 : S 16 = _ := stS 15
  have g3 : S 17 = _ := stS 16
  have g4 : S 18 = _ := stS 17
  have s17 := s0 17 (by decide) (by decide) (by decide)
  have c11 : C 11 = C 0 := by
    have := gap stC 0 11 fun j _ h => B0 j (by omega) (by omega)
    exact this
  have c12 : C 12 = _ := stC 11
  have c13 : C 13 = _ := stC 12
  have c14 : C 14 = _ := stC 13
  have c15 : C 15 = _ := stC 14
  have c16 : C 16 = _ := stC 15
  have c17 : C 17 = _ := stC 16
  have c18 : C 18 = _ := stC 17
  have b14 := B0 14 (by decide) (by decide)
  have b17 := B0 17 (by decide) (by decide)
  have p12 := pC 12
  have p13 := pC 13
  have p15 := pC 15
  clear stS stC s0 B0 pC
  refine ⟨fun g => ?_, fun g => ?_, fun g => ?_, ?_⟩
  · have := p12 g; omega
  · have := p13 g; omega
  · have := p15 g; omega
  · omega

/-- **The split.** The uses of B at 11, 12, 13, 15, 16 for the laps of V₂ and J₂, with the parities above, if the two cells are not
both in the other block at 16. -/
private theorem B_split {aV nV sV B A aJ nJ sJ out : Nat → Nat}
    (LV : ∀ i, Lap (aV i) (nV i) (sV i) (B i) (A i)) (SV : ∀ i, aV (i+1) = (aV i + (nV i + sV i)) % 4)
    (LJ : ∀ i, Lap (aJ i) (nJ i) (sJ i) (B i) (out i)) (SJ : ∀ i, aJ (i+1) = (aJ i + (nJ i + sJ i)) % 4)
    (V0 : ∀ i, 11 ≤ i → i ≤ 14 → sV i = 0 ∧ A i = 0) (V15 : sV 15 = 1)
    (J11 : sJ 11 = 1) (J12 : sJ 12 = 1) (J15 : sJ 15 = 1)
    (J13 : sJ 13 = 0 ∧ out 13 = 0) (J14 : sJ 14 = 0 ∧ out 14 = 0) (B14 : B 14 = 0)
    (par : (B 12 = 1 → B 11 % 2 = 1) ∧ (B 13 = 1 → (B 11 + B 12) % 2 = 0) ∧
      (B 15 = 1 → (B 11 + B 12 + B 13) % 2 = 0) ∧ (B 11 + B 12 + B 13 + B 15 + B 16) % 2 = 0)
    (corner : ¬ (2 ≤ aV 16 ∧ 2 ≤ aJ 16)) :
    B 11 = B 12 ∧ B 13 = 0 ∧ B 15 = 1 ∧ B 16 = 1 := by
  have one : ∀ i, B i = 0 ∨ B i = 1 := fun i => by have l := LV i; unfold Lap at l; omega
  have v12 : aV 12 = _ := SV 11
  have v13 : aV 13 = _ := SV 12
  have v14 : aV 14 = _ := SV 13
  have v15 : aV 15 = _ := SV 14
  have v16 : aV 16 = _ := SV 15
  have j12 : aJ 12 = _ := SJ 11
  have j13 : aJ 13 = _ := SJ 12
  have j14 : aJ 14 = _ := SJ 13
  have j15 : aJ 15 = _ := SJ 14
  have j16 : aJ 16 = _ := SJ 15
  obtain ⟨s11, A11⟩ := V0 11 (by decide) (by decide)
  obtain ⟨s12, A12⟩ := V0 12 (by decide) (by decide)
  obtain ⟨s13, A13⟩ := V0 13 (by decide) (by decide)
  obtain ⟨s14, A14⟩ := V0 14 (by decide) (by decide)
  have nV14 := lap_silent (LV 14) B14 A14
  have nJ14 := lap_silent (LJ 14) B14 J14.2
  obtain ⟨p12, p13, p15, tot⟩ := par
  have o16 := one 16
  rcases one 11 with x | x <;> rcases one 12 with y | y
  · -- no use at 11 and 12: J₂ is in the other block from 13 to 15
    have k1 := lap_south (LJ 11) J11 x
    have k2 := lap_south (LJ 12) J12 y
    have a13 : aJ 13 = 2 := by omega
    have z : B 13 = 0 := (lap_turn (LJ 13) (by omega)).trans J13.1
    have n13 := lap_silent (LJ 13) z J13.2
    have d : B 15 = 1 := (lap_turn (LJ 15) (by omega)).trans J15
    exact ⟨by omega, z, d, by omega⟩
  · exact absurd (p12 y) (by omega)
  · -- the use at 12 is missing: V₂ and J₂ are both in the other block at 16
    have z : B 13 = 0 := (one 13).resolve_right fun g => by have := p13 g; omega
    have d : B 15 = 0 := (one 15).resolve_right fun g => by have := p15 g; omega
    have k1 := lap_north (LV 11) s11 x
    have n12 := lap_silent (LV 12) y A12
    have n13 := lap_silent (LV 13) z A13
    have k2 := lap_south (LV 15) V15 d
    have l1 := lap_south (LJ 12) J12 y
    have m13 := lap_silent (LJ 13) z J13.2
    have l2 := lap_south (LJ 15) J15 d
    exact absurd ⟨by omega, by omega⟩ corner
  · -- both uses at 11 and 12: V₂ is in the other block from 13 to 15
    have k1 := lap_north (LV 11) s11 x
    have k2 := lap_north (LV 12) s12 y
    have a13 : aV 13 = 2 := by omega
    have z : B 13 = 0 := (lap_turn (LV 13) (by omega)).trans s13
    have n13 := lap_silent (LV 13) z A13
    have d : B 15 = 1 := (lap_turn (LV 15) (by omega)).trans V15
    exact ⟨by omega, z, d, by omega⟩

/-! ## Residues, one lap and counters, for an arbitrary cell -/

/-- The symbol relative to the block b: 0, 1 in the block b and 2, 3 in the other block. -/
private def res (b : Rotor) (a : Symbol) : Nat := (a.val + (if b = .left then 0 else 2)) % 4

private theorem res_table : ∀ (b : Rotor) (a : Symbol), res b a < 4 ∧ (rotorOf a = b ↔ res b a < 2) ∧
    (rotorOf a = otherBlock b ↔ 2 ≤ res b a) := by
  intro b
  cases b <;> decide

private theorem res_add : ∀ (b : Rotor) (a : Symbol) (m : Fin 3),
    res b (a + increment m.val) = (res b a + m.val) % 4 := by
  intro b
  cases b <;> decide

/-- The residue of the cell x at the lap t. -/
private noncomputable def rs (b : Rotor) (x : Cell) (t : Nat) : Nat := res b (lapIter t Parity.blank x)

/-- The residue advances by the north and south uses. -/
private theorem rs_step (b : Rotor) (x : Cell) (t : Nat) :
    rs b x (t+1) = (rs b x t + (ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩)) % 4 := by
  have e : lapIter (t+1) Parity.blank x = _ := symbol_step t 0 x
  have w : ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩ = visitCount (lapIter t Parity.blank) x := ind_ns t 0 x
  show res b _ = _
  rw [e, w]
  exact res_add b _ ⟨_, Nat.lt_succ_of_le (visitCount_le_two (lapIter t Parity.blank) x)⟩

private theorem one_of {t : Nat} {q : LatticeHalfEdge} (h : OnGamma (lapIter t Parity.blank) q) : ind t 0 q = 1 :=
  (ind_one_iff t 0 q).mpr h

private theorem zero_of {t : Nat} {q : LatticeHalfEdge} (h : ¬ OnGamma (lapIter t Parity.blank) q) : ind t 0 q = 0 :=
  (ind_zero_iff t 0 q).mpr h

/-- Paired sides are used on the same laps. -/
private theorem ind_mate {t : Nat} {x : Cell} {c : Rotor} {s s' : Side}
    (hr : rotorOf (lapIter t Parity.blank x) = c) (hm : (Tile.ofRotor (oddColour x) c).mate s = s') :
    ind t 0 ⟨x,s'⟩ = ind t 0 ⟨x,s⟩ := by
  have k := onGamma_mate (lapIter t Parity.blank) x s
  rw [tiling_apply, hr, hm] at k
  by_cases g : OnGamma (lapIter t Parity.blank) ⟨x,s⟩
  · rw [one_of g, one_of (k.mpr g)]
  · rw [zero_of g, zero_of fun g' => g (k.mp g')]

/-- One lap at a cell whose block b pairs south with z and north with m, the other block the other way round. -/
private theorem cell_lap (t : Nat) (x : Cell) (b : Rotor) (m z : Side)
    (h1 : (Tile.ofRotor (oddColour x) b).mate Side.south = z) (h2 : (Tile.ofRotor (oddColour x) b).mate Side.north = m)
    (h3 : (Tile.ofRotor (oddColour x) (otherBlock b)).mate Side.south = m)
    (h4 : (Tile.ofRotor (oddColour x) (otherBlock b)).mate Side.north = z) :
    Lap (rs b x t) (ind t 0 ⟨x,Side.north⟩) (ind t 0 ⟨x,Side.south⟩) (ind t 0 ⟨x,m⟩) (ind t 0 ⟨x,z⟩) := by
  obtain ⟨r1, r2, r3⟩ := res_table b (lapIter t Parity.blank x)
  exact ⟨r1, ind_le_one t 0 _, ind_le_one t 0 _, fun g => ⟨ind_mate (r2.mpr g) h1, ind_mate (r2.mpr g) h2⟩,
    fun g => ⟨ind_mate (r3.mpr g) h3, ind_mate (r3.mpr g) h4⟩⟩

/-- Paired sides have counters of the same parity. -/
private theorem countAt_mate (t : Nat) {x : Cell} {c : Rotor} {s s' : Side}
    (hr : rotorOf (lapIter t Parity.blank x) = c) (hm : (Tile.ofRotor (oddColour x) c).mate s = s') :
    countAt t ⟨x,s⟩ % 2 = countAt t ⟨x,s'⟩ % 2 := by
  have k : (tiling (lapIter t Parity.blank)).CurveConnected ⟨x,s⟩ ⟨x,(tiling (lapIter t Parity.blank) x).mate s⟩ :=
    .repairing (.refl _)
  rw [tiling_apply, hr, hm] at k
  exact history_constant_on_curve Parity.blank blank_blockAligned t k

/-! ## The laps of row two -/

/-- One lap at U₂, with A as the link of the block b. -/
private theorem lap_U2 (b : Rotor) (t : Nat) :
    Lap (rs b (above18 cellU18) t) (ind t 0 ⟨above18 cellU18,Side.north⟩) (ind t 0 ⟨above18 cellU18,Side.south⟩)
      (ind t 0 ⟨above18 cellU18,(pairSide b).opposite⟩) (ind t 0 ⟨above18 cellU18,pairSide b⟩) :=
  cell_lap t (above18 cellU18) b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)

/-- One lap at V₂: from the block b south is paired with A, from the other block with B. -/
private theorem lap_V2 (b : Rotor) (t : Nat) :
    Lap (rs b (above18 (cellV18 b)) t) (ind t 0 ⟨above18 (cellV18 b),Side.north⟩)
      (ind t 0 ⟨above18 (cellV18 b),Side.south⟩) (ind t 0 ⟨above18 (cellV18 b),pairSide b⟩)
      (ind t 0 ⟨above18 cellU18,pairSide b⟩) := by
  have k := cell_lap t (above18 (cellV18 b)) b (pairSide b) (pairSide b).opposite
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨above18 cellU18,pairSide b⟩ = ⟨above18 (cellV18 b),(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross] at k
  exact k

/-- One lap at J₂: from the block b south is paired with the outward side, from the other block with B. -/
private theorem lap_J2 (b : Rotor) (t : Nat) :
    Lap (rs b (above18 (cellJ18 b)) t) (ind t 0 ⟨above18 (cellJ18 b),Side.north⟩)
      (ind t 0 ⟨above18 (cellJ18 b),Side.south⟩) (ind t 0 ⟨above18 (cellV18 b),pairSide b⟩)
      (ind t 0 ⟨above18 (cellJ18 b),pairSide b⟩) := by
  have k := cell_lap t (above18 (cellJ18 b)) b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨above18 (cellV18 b),pairSide b⟩ = ⟨above18 (cellJ18 b),(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross] at k
  exact k

/-- If u is at the offset 5, then p = u + 13, and u + i is at the offset i + 5 modulo 18. -/
private theorem cut_offsets {u v b p} (h18 : v = u + 18) (hc : CommonClock18 u v b p) (hcut : lap18 u p 5 = u) :
    p = u + 13 ∧ ∀ i, i < 18 → lap18 u p ((i+5) % 18) = u + i := by
  have h1 := hc.1
  have h2 := hc.2.1
  unfold lap18 at *
  exact ⟨by omega, fun i hi => by omega⟩

/-- The uses in row two at the lap u + i, from the pattern by offsets and the loop at the offset 1. -/
private theorem row_two_uses (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u) :
    ∀ i, i < 18 →
      (¬ (3 ≤ i ∧ i ≤ 6 ∨ i = 15 ∨ i = 16) → ind (u+i) 0 ⟨above18 cellU18,pairSide b⟩ = 0) ∧
      (¬ (i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 15 ∨ i = 16) → ind (u+i) 0 ⟨above18 (cellV18 b),pairSide b⟩ = 0) ∧
      (3 ≤ i ∧ i ≤ 6 → ind (u+i) 0 ⟨above18 cellU18,Side.south⟩ = 1) ∧
      (ind (u+i) 0 ⟨above18 (cellV18 b),Side.south⟩ = if i = 15 ∨ i = 16 then 1 else 0) ∧
      (ind (u+i) 0 ⟨above18 (cellJ18 b),Side.south⟩ = if i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 16 then 1 else 0) ∧
      (i = 13 ∨ i = 14 → ind (u+i) 0 ⟨above18 (cellJ18 b),pairSide b⟩ = 0) := by
  intro i hi
  have e := (cut_offsets h18 hc hcut).2 i hi
  have hk : (i+5) % 18 < 18 := Nat.mod_lt _ (by decide)
  obtain ⟨A, B, sU, sV, sJ, out⟩ := f1_row_two_pattern_II u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd _ hk
  rw [e] at A B sU sV sJ out
  simp only [List.mem_cons, List.not_mem_nil, or_false] at A B sU sV sJ
  refine ⟨fun g => zero_of fun a => ?_, fun g => zero_of fun a => ?_, fun g => one_of (sU.mpr (by omega)), ?_, ?_, fun g => ?_⟩
  · have := A a
    omega
  · have := B a
    omega
  · split
    · exact one_of (sV.mpr (by omega))
    · exact zero_of fun a => by have := sV.mp a; omega
  · split
    · exact one_of (sJ.mpr (by omega))
    · exact zero_of fun a => by have := sJ.mp a; omega
  · rcases g with rfl | rfl
    · exact zero_of (out rfl)
    · -- the offset 1 has a reflected loop
      have tab : slots = [2,3,8,9,16,17] := by
        rcases hl.1 with ⟨-, g⟩ | ⟨g, -⟩
        · exact g
        · exact absurd g (by decide)
      obtain ⟨-, -, -, -, -, -, act, loops, -⟩ := hl.2 1 (by decide)
      have loop := loops (by decide) fun a => by
        have := act.mp a
        rw [tab] at this
        exact absurd this (by decide)
      have e1 : lap18 u p 1 = u + 14 := e
      rw [e1] at loop
      have l : WestLoopAt (u+14) ∨ EastLoopAt (u+14) := by
        cases b
        · exact loop
        · exact loop.symm
      exact zero_of ((visitCount_zero_iff _ _).mp
        (reflected_loop_above_zero (u+14) l (above18 (cellJ18 b)) (by show (1 : Int) ≤ 1 + 1; decide)) _)

/-- **The uses of B in absolute laps.** -/
private theorem B_uses (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u) :
    (∀ i, i < 18 → (OnGamma (lapIter (u+i) Parity.blank) ⟨above18 (cellV18 b),pairSide b⟩ ↔ i = 15 ∨ i = 16)) ∨
    (∀ i, i < 18 → (OnGamma (lapIter (u+i) Parity.blank) ⟨above18 (cellV18 b),pairSide b⟩ ↔
      i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 16)) := by
  have uses := row_two_uses u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  have sV := fun i hi => (uses i hi).2.2.2.1
  have sJ := fun i hi => (uses i hi).2.2.2.2.1
  -- V₂ is in the other block at u, and also at v
  have a0 := start_other (fun i => lap_U2 b (u+i)) (fun i => rs_step b (above18 cellU18) (u+i))
    (fun i => lap_V2 b (u+i)) (fun i => rs_step b (above18 (cellV18 b)) (u+i))
    (fun i h1 h2 => (uses i (by omega)).2.2.1 ⟨h1, by omega⟩) (fun i hi => (uses i (by omega)).1 (by omega))
    (fun i hi => ⟨(sV i (by omega)).trans (ite_eq_right (by omega)), (uses i (by omega)).2.1 (by omega)⟩)
  have r0 : rotorOf (lapIter u Parity.blank (above18 (cellV18 b))) = otherBlock b := (res_table b _).2.2.mpr a0
  have r18 : rotorOf (lapIter (u+18) Parity.blank (above18 (cellV18 b))) = otherBlock b := by
    rw [← h18]
    exact (h.2.1 _).trans r0
  -- the parities of the counters of the south side of V₂ and of B
  have s15 : ind (u+15) 0 ⟨above18 (cellV18 b),Side.south⟩ = 1 := sV 15 (by decide)
  have par := use_parities (u := u) (S := fun i => countAt (u+i) ⟨above18 (cellV18 b),Side.south⟩)
    (s := fun i => ind (u+i) 0 ⟨above18 (cellV18 b),Side.south⟩)
    (C := fun i => countAt (u+i) ⟨above18 (cellV18 b),pairSide b⟩)
    (B := fun i => ind (u+i) 0 ⟨above18 (cellV18 b),pairSide b⟩) hu
    (fun i => countAt_step (u+i) _) (fun i => countAt_step (u+i) _)
    (fun i hi h1 h2 => (sV i hi).trans (ite_eq_right (by omega))) s15 (sV 16 (by decide)) (fun i hi => (uses i hi).2.1)
    (countAt_mod_two_on_gamma (u+15) _ ((ind_one_iff (u+15) 0 _).mp s15))
    (fun i g => countAt_mod_two_on_gamma (u+i) _ ((ind_one_iff (u+i) 0 _).mp g))
    (countAt_mate u r0 (mate_V2 b)) (countAt_mate (u+18) r18 (mate_V2 b))
  -- the offset 3 is the lap u + 16
  have e16 : lap18 u p 3 = u + 16 := (cut_offsets h18 hc hcut).2 16 (by decide)
  have corner := f1_offset_three_obstruction u v hu hv huv h18 h b p hb hc hz hw slots hl hs
  rw [e16] at corner
  obtain ⟨x, z, d, f⟩ := B_split (fun i => lap_V2 b (u+i)) (fun i => rs_step b (above18 (cellV18 b)) (u+i))
    (fun i => lap_J2 b (u+i)) (fun i => rs_step b (above18 (cellJ18 b)) (u+i))
    (fun i h1 h2 => ⟨(sV i (by omega)).trans (ite_eq_right (by omega)), (uses i (by omega)).1 (by omega)⟩) s15
    (sJ 11 (by decide)) (sJ 12 (by decide)) (sJ 15 (by decide))
    ⟨sJ 13 (by decide), (uses 13 (by decide)).2.2.2.2.2 (Or.inl rfl)⟩
    ⟨sJ 14 (by decide), (uses 14 (by decide)).2.2.2.2.2 (Or.inr rfl)⟩
    ((uses 14 (by decide)).2.1 (by decide)) par
    (fun g => corner ⟨(res_table b _).2.2.mpr g.1, (res_table b _).2.2.mpr g.2⟩)
  have off := fun i hi => (uses i hi).2.1
  by_cases y : OnGamma (lapIter (u+12) Parity.blank) ⟨above18 (cellV18 b),pairSide b⟩
  · refine Or.inr fun i hi => ⟨fun g => ?_, ?_⟩
    · refine Classical.byContradiction fun n => (ind_zero_iff (u+i) 0 _).mp ?_ g
      by_cases i13 : i = 13
      · rw [i13]
        exact z
      · exact off i hi (by omega)
    · rintro (rfl | rfl | rfl | rfl)
      · exact (ind_one_iff (u+11) 0 _).mp (x.trans (one_of y))
      · exact y
      · exact (ind_one_iff (u+15) 0 _).mp d
      · exact (ind_one_iff (u+16) 0 _).mp f
  · refine Or.inl fun i hi => ⟨fun g => ?_, ?_⟩
    · refine Classical.byContradiction fun n => (ind_zero_iff (u+i) 0 _).mp ?_ g
      by_cases i11 : i = 11
      · rw [i11]
        exact x.trans (zero_of y)
      · by_cases i12 : i = 12
        · rw [i12]
          exact zero_of y
        · by_cases i13 : i = 13
          · rw [i13]
            exact z
          · exact off i hi (by omega)
    · rintro (rfl | rfl)
      · exact (ind_one_iff (u+15) 0 _).mp d
      · exact (ind_one_iff (u+16) 0 _).mp f

/-! ## The two schedules -/

/-- The list ks contains exactly the offsets of the uses of B. -/
def F1BOffsets18 (u p : Nat) (b : Rotor) (ks : List Nat) : Prop :=
  ∀ k, k < 18 →
    (OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨above18 (cellV18 b),pairSide b⟩ ↔ k ∈ ks)

/-- **The two schedules of B by offsets.** -/
theorem f1_B_two_schedules (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u) :
    F1BOffsets18 u p b [2,3] ∨ F1BOffsets18 u p b [16,17,2,3] := by
  have cut := (cut_offsets h18 hc hcut).2
  have at' : ∀ k, k < 18 → (k+13) % 18 < 18 ∧ lap18 u p k = u + (k+13) % 18 := fun k hk => by
    have hi : (k+13) % 18 < 18 := Nat.mod_lt _ (by decide)
    have e := cut _ hi
    rw [show ((k+13) % 18 + 5) % 18 = k by omega] at e
    exact ⟨hi, e⟩
  refine (B_uses u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut).imp (fun g k hk => ?_) fun g k hk => ?_
  · rw [(at' k hk).2]
    refine (g _ (at' k hk).1).trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rw [(at' k hk).2]
    refine (g _ (at' k hk).1).trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **The two schedules of B in absolute laps of [u, v).** -/
theorem f1_B_chronology (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u) :
    let B := fun t => OnGamma (lapIter t Parity.blank) ⟨above18 (cellV18 b),pairSide b⟩
    (∀ t, u ≤ t → t < v → (B t ↔ t = u + 15 ∨ t = u + 16)) ∨
    (∀ t, u ≤ t → t < v → (B t ↔ t = u + 11 ∨ t = u + 12 ∨ t = u + 15 ∨ t = u + 16)) := by
  intro B
  refine (B_uses u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut).imp (fun g t h1 h2 => ?_) fun g t h1 h2 => ?_
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    refine (g i (by omega)).trans ?_
    omega
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    refine (g i (by omega)).trans ?_
    omega

end TurmiteLean.Highways.PlateauEighteenLap
