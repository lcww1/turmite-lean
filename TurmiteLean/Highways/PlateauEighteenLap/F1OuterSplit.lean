import TurmiteLean.Highways.PlateauEighteenLap.F1BSchedules

/-!
# The outer links at the offset 2, and the split at the cell four steps from the origin

**General helpers.** `cell_lap18`, `relRes18_step`, `relRes18_double`, `edgeWeight_window18`, `edgeWeight_cross18` and
`weights_balance18` hold for every cell and every lap or window of 18 laps of the actual blank history. `outer_row_step` holds for
every lap. `loop_far_silent` assumes a reflected loop. None of these has a return or F1 premise.

**Conditional scope of the F1 results.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return data,
in the case where the outward weight of X is 0 (`ZeroOut18`), with w = 4, q = 4, the exceptional offset E = 0, no visit to V at E,
some double visit to J in [u, v), at no prescribed lap, and u at the offset 5. The conclusions are necessary conditions on such a
hypothetical pair, for both physical orientations b. None of the premises is derived here. It is not shown that such a pair
occurs, or that none does. No periodicity is assumed, and no stage is evaluated.

**Notation.** As in `F1BSchedules`, with m = `pairSide b`. R and T are the cells three and four steps from the origin towards X,
and S and Q lie above them. K = b and K' = `otherBlock b`. Offsets k refer to `lap18 u p k` and are not stages.

**F1 results.**
* `f1_outer_links`: the inward sides of R and S are used exactly at the offset 2. There P pairs its outward side with north, J
  pairs south with its inward side and north with its outward side, and V pairs north with its outward side.
* `f1_outer_split`: R is in K' at u, and its inward and north sides have weight 1. Either T has north weight at most 1 and R has a
  single visit, or T has north weight 7 or 8, the link R-T and the south side of R have weight 4, and R has five visits.

**Argument.** The four inward uses of J are at 16, 17, 2, 3, and the third is the lap of the visit to P and of the double visit to J.
At R the inward weight is 1 and the south weight c is even, so R starts in K' and the weight of R-T is a multiple of four. The sign
conditions on the crossing of row zero give at most c + 1 inward and at most 8 - c outward uses of T. With the dichotomy for the
even columns this leaves c = 0 or c = 4.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-- The cell R three steps from the origin towards X. -/
def cellR18 (b : Rotor) : Cell := if b = .left then (-3,0) else (3,0)

/-- The cell S above R. -/
def cellS18 (b : Rotor) : Cell := above18 (cellR18 b)

/-- The cell T four steps from the origin towards X. -/
def cellT18 (b : Rotor) : Cell := if b = .left then (-4,0) else (4,0)

/-- The cell Q above T. -/
def cellQ18 (b : Rotor) : Cell := above18 (cellT18 b)

/-- The list ks contains exactly the offsets of the uses of the side s of x. -/
def F1Side18 (u p : Nat) (x : Cell) (s : Side) (ks : List Nat) : Prop :=
  ∀ k, k < 18 → (OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨x,s⟩ ↔ k ∈ ks)

/-- The inward uses of R and S, and the tile pairings of P, J and V at the offset 2. -/
def F1OuterLinks18 (u p : Nat) (b : Rotor) : Prop :=
  let m := pairSide b
  let σ := lapIter (lap18 u p 2) Parity.blank
  F1Side18 u p (cellR18 b) m.opposite [2] ∧
  F1Side18 u p (cellS18 b) m.opposite [2] ∧
  (tiling σ (cellP18 b)).mate m = Side.north ∧
  (tiling σ (cellJ18 b)).mate Side.south = m.opposite ∧
  (tiling σ (cellJ18 b)).mate m = Side.north ∧
  (tiling σ (cellV18 b)).mate m = Side.north

/-- The initial block and the weights of R, and the two cases by the north weight of T. -/
def F1OuterSplit18 (u v : Nat) (b : Rotor) : Prop :=
  let r := cellR18 b
  let x := cellT18 b
  let m := pairSide b
  let W := fun (y : Cell) (s : Side) => edgeWeight u v ⟨y,s⟩
  rotorOf (lapIter u Parity.blank r) = otherBlock b ∧
  W r m.opposite = 1 ∧ W r Side.north = 1 ∧ W r m = W x m.opposite ∧
  ((W x Side.north ≤ 1 ∧ W r m = 0 ∧ W r Side.south = 0 ∧ visitTotal u v r = 1) ∨
   (7 ≤ W x Side.north ∧ W x Side.north ≤ 8 ∧ W r m = 4 ∧ W r Side.south = 4 ∧ visitTotal u v r = 5))

/-! ## Residues and one lap, for an arbitrary cell -/

/-- One lap at a cell: a is the residue, n and s are the north and south uses, m and z the uses of the two horizontal sides. From
the block b south is paired with z, from the other block with m. -/
def CellLap18 (a n s m z : Nat) : Prop :=
  a < 4 ∧ n ≤ 1 ∧ s ≤ 1 ∧ (a < 2 → z = s ∧ m = n) ∧ (2 ≤ a → m = s ∧ z = n)

/-- The residue of the cell x at the lap t: 0, 1 in the block b and 2, 3 in the other block. -/
noncomputable def relRes18 (b : Rotor) (x : Cell) (t : Nat) : Nat :=
  ((lapIter t Parity.blank x).val + (if b = .left then 0 else 2)) % 4

private theorem rel_table : ∀ (b : Rotor) (a : Symbol), (a.val + (if b = .left then 0 else 2)) % 4 < 4 ∧
    (rotorOf a = b ↔ (a.val + (if b = .left then 0 else 2)) % 4 < 2) ∧
    (rotorOf a = otherBlock b ↔ 2 ≤ (a.val + (if b = .left then 0 else 2)) % 4) := by
  intro b
  cases b <;> decide

private theorem rel_add : ∀ (b : Rotor) (a : Symbol) (m : Fin 3),
    ((a + increment m.val).val + (if b = .left then 0 else 2)) % 4 =
      ((a.val + (if b = .left then 0 else 2)) % 4 + m.val) % 4 := by
  intro b
  cases b <;> decide

theorem relRes18_same (b : Rotor) (x : Cell) (t : Nat) :
    rotorOf (lapIter t Parity.blank x) = b ↔ relRes18 b x t < 2 := (rel_table b _).2.1

theorem relRes18_other (b : Rotor) (x : Cell) (t : Nat) :
    rotorOf (lapIter t Parity.blank x) = otherBlock b ↔ 2 ≤ relRes18 b x t := (rel_table b _).2.2

/-- The residue advances by the north and south uses. -/
theorem relRes18_step (b : Rotor) (x : Cell) (t : Nat) :
    relRes18 b x (t+1) = (relRes18 b x t + (ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩)) % 4 := by
  have e : lapIter (t+1) Parity.blank x = _ := symbol_step t 0 x
  have w : ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩ = visitCount (lapIter t Parity.blank) x := ind_ns t 0 x
  unfold relRes18
  rw [e, w]
  exact rel_add b _ ⟨_, Nat.lt_succ_of_le (visitCount_le_two (lapIter t Parity.blank) x)⟩

/-- A double visit starts at an even residue. -/
theorem relRes18_double (b : Rotor) (x : Cell) (t : Nat)
    (h : ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩ = 2) : relRes18 b x t % 2 = 0 := by
  have k : (lapIter t Parity.blank x).val % 2 = 0 :=
    congrArg Fin.val (stageH1 Parity.blank blank_blockAligned t x ((ind_ns t 0 x).symm.trans h))
  unfold relRes18
  split <;> omega

theorem ind_used18 {t : Nat} {q : LatticeHalfEdge} (h : OnGamma (lapIter t Parity.blank) q) : ind t 0 q = 1 :=
  (ind_one_iff t 0 q).mpr h

theorem ind_unused18 {t : Nat} {q : LatticeHalfEdge} (h : ¬ OnGamma (lapIter t Parity.blank) q) : ind t 0 q = 0 :=
  (ind_zero_iff t 0 q).mpr h

theorem used_ind18 {t : Nat} {q : LatticeHalfEdge} (h : ind t 0 q = 1) : OnGamma (lapIter t Parity.blank) q :=
  (ind_one_iff t 0 q).mp h

private theorem ind_paired {t : Nat} {x : Cell} {c : Rotor} {s s' : Side}
    (hr : rotorOf (lapIter t Parity.blank x) = c) (hm : (Tile.ofRotor (oddColour x) c).mate s = s') :
    ind t 0 ⟨x,s'⟩ = ind t 0 ⟨x,s⟩ := by
  have k := onGamma_mate (lapIter t Parity.blank) x s
  rw [tiling_apply, hr, hm] at k
  by_cases g : OnGamma (lapIter t Parity.blank) ⟨x,s⟩
  · rw [ind_used18 g, ind_used18 (k.mpr g)]
  · rw [ind_unused18 g, ind_unused18 fun g' => g (k.mp g')]

/-- One lap at a cell whose block b pairs south with z and north with m, the other block the other way round. -/
theorem cell_lap18 (t : Nat) (x : Cell) (b : Rotor) (m z : Side)
    (h1 : (Tile.ofRotor (oddColour x) b).mate Side.south = z) (h2 : (Tile.ofRotor (oddColour x) b).mate Side.north = m)
    (h3 : (Tile.ofRotor (oddColour x) (otherBlock b)).mate Side.south = m)
    (h4 : (Tile.ofRotor (oddColour x) (otherBlock b)).mate Side.north = z) :
    CellLap18 (relRes18 b x t) (ind t 0 ⟨x,Side.north⟩) (ind t 0 ⟨x,Side.south⟩) (ind t 0 ⟨x,m⟩) (ind t 0 ⟨x,z⟩) :=
  ⟨(rel_table b _).1, ind_le_one t 0 _, ind_le_one t 0 _,
    fun g => ⟨ind_paired ((relRes18_same b x t).mpr g) h1, ind_paired ((relRes18_same b x t).mpr g) h2⟩,
    fun g => ⟨ind_paired ((relRes18_other b x t).mpr g) h3, ind_paired ((relRes18_other b x t).mpr g) h4⟩⟩

/-- A tile pairing from the block of the symbol. -/
theorem tiling_mate18 {t : Nat} {x : Cell} {c : Rotor} {s s' : Side}
    (hr : rotorOf (lapIter t Parity.blank x) = c) (hm : (Tile.ofRotor (oddColour x) c).mate s = s') :
    (tiling (lapIter t Parity.blank) x).mate s = s' := by
  rw [tiling_apply, hr]
  exact hm

/-! ## Weights over a window of 18 laps -/

theorem slotSum_expand18 (f : Nat → Nat) : slotSum f 18 =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  show 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 = _
  rw [Nat.zero_add]

theorem edgeWeight_window18 {u v : Nat} (h18 : v = u + 18) (q : LatticeHalfEdge) :
    edgeWeight u v q = slotSum (fun i => ind (u+i) 0 q) 18 := by
  refine (edgeWeight_slots u v u h18 q).trans (slotSum_congr _ _ 18 fun k hk => ?_)
  show ind (lap18 u u k) 0 q = ind (u+k) 0 q
  rw [show lap18 u u k = u + k by unfold lap18; omega]

theorem edgeWeight_cross18 {u v : Nat} (h18 : v = u + 18) (q : LatticeHalfEdge) :
    edgeWeight u v (cross q) = edgeWeight u v q := by
  rw [edgeWeight_window18 h18, edgeWeight_window18 h18]
  exact slotSum_congr _ _ 18 fun i _ => ind_cross (u+i) 0 q

/-- North plus south equals the sum of the horizontal weights, and both equal the number of visits. -/
theorem weights_balance18 {u v : Nat} (h18 : v = u + 18) (x : Cell) (b : Rotor) :
    edgeWeight u v ⟨x,Side.north⟩ + edgeWeight u v ⟨x,Side.south⟩ = visitTotal u v x ∧
    edgeWeight u v ⟨x,pairSide b⟩ + edgeWeight u v ⟨x,(pairSide b).opposite⟩ = visitTotal u v x := by
  have e : edgeWeight u v ⟨x,pairSide b⟩ + edgeWeight u v ⟨x,(pairSide b).opposite⟩ = visitTotal u v x := by
    rw [visitTotal_eq_east_add_west (by omega) x]
    cases b
    · exact Nat.add_comm _ _
    · rfl
  refine ⟨Eq.trans ?_ e, e⟩
  rw [edgeWeight_window18 h18, edgeWeight_window18 h18, edgeWeight_window18 h18, edgeWeight_window18 h18,
    ← slotSum_add, ← slotSum_add]
  exact slotSum_congr _ _ 18 fun i _ => (ind_ns (u+i) 0 x).trans (ind_opp (u+i) 0 x (pairSide b)).symm

/-! ## The cells R and T on one lap -/

/-- On a lap with a reflected loop the sides of R and T are not used. -/
theorem loop_far_silent {t : Nat} (hl : WestLoopAt t ∨ EastLoopAt t) (b : Rotor) (s : Side) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨cellR18 b,s⟩ ∧ ¬ OnGamma (lapIter t Parity.blank) ⟨cellT18 b,s⟩ := by
  rcases hl with g | g
  · rw [west_loop_ports_iff t g, west_loop_ports_iff t g]
    cases b <;> cases s <;> decide
  · rw [east_loop_ports_iff t g, east_loop_ports_iff t g]
    cases b <;> cases s <;> decide

/-- **One lap.** An inward use of T needs a crossing of row zero at X or R, and an outward use excludes both. A crossing at R
belongs to an active lap, one at X does not. -/
theorem outer_row_step (t : Nat) (b : Rotor) :
    let G := fun (x : Cell) (s : Side) => OnGamma (lapIter t Parity.blank) ⟨x,s⟩
    (G (cellT18 b) (pairSide b).opposite → G (cellR18 b) Side.south ∨ G (pairCell b) Side.south) ∧
    (G (cellT18 b) (pairSide b) → ¬ G (cellR18 b) Side.south ∧ ¬ G (pairCell b) Side.south) ∧
    (G (cellR18 b) Side.south → ¬ G (pairCell b) Side.south) ∧
    (G (pairCell b) Side.south → ¬ ActiveLap t) := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have act := (active_crossing_classes t a ha ((hc a).mpr (Or.inr rfl))).1
  cases b
  · have w := signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc (-4) (by decide) (by decide)
    have r : OnGamma (lapIter t Parity.blank) ⟨(-3,0),Side.south⟩ ↔ _ := hc (-3)
    have x : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩ ↔ _ := hc (-1)
    unfold WestOK EastOK at w
    refine ⟨fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_⟩
    · have k := w.2 g
      exact (show a = -3 ∨ a = -1 by omega).imp (fun e => r.mpr (Or.inr e.symm)) fun e => x.mpr (Or.inr e.symm)
    · have k := w.1 g
      exact ⟨fun g' => by have := r.mp g'; omega, fun g' => by have := x.mp g'; omega⟩
    · intro g'
      have := r.mp g
      have := x.mp g'
      omega
    · intro g'
      have := act.mp g'
      have := x.mp g
      omega
  · have w := signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc 4 (by decide) (by decide)
    have r : OnGamma (lapIter t Parity.blank) ⟨(3,0),Side.south⟩ ↔ _ := hc 3
    have x : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩ ↔ _ := hc 1
    unfold WestOK EastOK at w
    refine ⟨fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_⟩
    · have k := w.1 g
      exact (show a = 3 ∨ a = 1 by omega).imp (fun e => r.mpr (Or.inr e.symm)) fun e => x.mpr (Or.inr e.symm)
    · have k := w.2 g
      exact ⟨fun g' => by have := r.mp g'; omega, fun g' => by have := x.mp g'; omega⟩
    · intro g'
      have := r.mp g
      have := x.mp g'
      omega
    · intro g'
      have := act.mp g'
      have := x.mp g
      omega

/-! ## The offset 2 -/

/-- If u is at the offset 5, the offset k is the lap u + (k + 13) mod 18. -/
theorem cut_at18 {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) (hcut : lap18 u p 5 = u)
    (k : Nat) : (k+13) % 18 < 18 ∧ lap18 u p k = u + (k+13) % 18 := by
  have h1 := hc.1
  have h2 := hc.2.1
  unfold lap18 at *
  omega

/-- The laps of the four inward uses of J give the third one. -/
private theorem third_use {u a d L f : Nat} (h1 : a < d) (h2 : d < L) (h3 : L < f)
    (u11 : u + 11 = a ∨ u + 11 = d ∨ u + 11 = L ∨ u + 11 = f) (u12 : u + 12 = a ∨ u + 12 = d ∨ u + 12 = L ∨ u + 12 = f)
    (u15 : u + 15 = a ∨ u + 15 = d ∨ u + 15 = L ∨ u + 15 = f) (u16 : u + 16 = a ∨ u + 16 = d ∨ u + 16 = L ∨ u + 16 = f) :
    L = u + 15 := by
  omega

/-- The outward uses of P and J, the block of J and of V, and the north use of P, at the lap u + 15. -/
private theorem offset_two (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u) :
    F1PWitness18 u v b (u+15) ∧
    (∀ j, u ≤ j → j < v → (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,pairSide b⟩ ↔ j = u + 15)) ∧
    rotorOf (lapIter (u+15) Parity.blank (cellJ18 b)) = b ∧
    rotorOf (lapIter (u+15) Parity.blank (cellV18 b)) = otherBlock b := by
  have miss : ¬ 0 < visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) := by omega
  have at' := cut_at18 hc hcut
  have links := f1_w_four_links u v hu hv huv h18 h b p hb hc hz hw 0 slots hl
  obtain ⟨-, -, L, hL⟩ := f1_single_visit u v hu hv huv h18 h b p hb hc hz
  obtain ⟨a, d, n, f, order⟩ := f1_w_four_order u v hu hv huv h18 h b p hb hc hz hw 0 slots hl L hL
  have rot := (f1_j_at_L u v hu hv huv h18 h b p hb hc hz 0 slots hl L hL).2.2.2.2.2.1
  obtain ⟨-, o1, o2, o3, -, -, -, -, -, -, -, -, -, uses⟩ := order
  have eL : L = u + 15 := by
    have c : cross ⟨cellV18 b,pairSide b⟩ = ⟨cellJ18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
    have inw : ∀ k, k < 18 → k ∈ [2,3,16,17] →
        lap18 u p k = a ∨ lap18 u p k = d ∨ lap18 u p k = L ∨ lap18 u p k = f := fun k hk i => by
      have w := (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1 k hk
      refine (uses _ w.1 w.2.1).1.mp ?_
      rw [← c]
      exact (onGamma_cross _ _).mpr ((links k hk).2.mpr (Or.inr (Or.inl ⟨rfl, miss, i⟩)))
    have k16 := inw 16 (by decide) (by decide)
    have k17 := inw 17 (by decide) (by decide)
    have k2 := inw 2 (by decide) (by decide)
    have k3 := inw 3 (by decide) (by decide)
    rw [(at' 16).2] at k16
    rw [(at' 17).2] at k17
    rw [(at' 2).2] at k2
    rw [(at' 3).2] at k3
    exact third_use o1 o2 o3 k16 k17 k2 k3
  have en : n = L := by
    obtain ⟨t, t1, t2, dbl⟩ := hd
    exact ((uses t t1 t2).2.2.2.2.1.mp dbl).2
  subst eL
  refine ⟨hL, fun j j1 j2 => by have k := (uses j j1 j2).2.2.2.1; rwa [en] at k, rot, ?_⟩
  -- V has a double visit at the offset 2 and is in the block b at the offset 3
  have tab : slots = [2,3,8,9,16,17] := by
    rcases hl.1 with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e (by decide)
  have rU : rotorOf (lapIter (lap18 u p 3) Parity.blank cellU18) = otherBlock b :=
    ((f1_timing u v hu hv huv h18 h b p hb hc hz 0 slots hl).1.2 3 (Or.inr rfl)).mpr (Or.inr ⟨miss, by decide⟩)
  have r3 := (f1_square u v hu hv huv h18 h b p hb hc hz 3 (Or.inr rfl) rU
    ((hl.2 3 (by decide)).2.1.mpr (by rw [tab]; decide))).1
  have s2 := (hl.2 2 (by decide)).2.1.mpr (by rw [tab]; decide)
  have uv2 := (links 2 (by decide)).1.mpr (Or.inr (Or.inl ⟨rfl, miss, by decide⟩))
  have vj2 := (links 2 (by decide)).2.mpr (Or.inr (Or.inl ⟨rfl, miss, by decide⟩))
  rw [(at' 3).2] at r3
  rw [(at' 2).2] at s2 uv2 vj2
  have c : cross ⟨cellU18,pairSide b⟩ = ⟨cellV18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  have inw : ind (u+15) 0 ⟨cellV18 b,(pairSide b).opposite⟩ = 1 := by
    rw [← c, ind_cross]
    exact ind_used18 uv2
  have lap := cell_lap18 (u+15) (cellV18 b) b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have st : relRes18 b (cellV18 b) (u+16) = _ := relRes18_step b (cellV18 b) (u+15)
  have r16 : relRes18 b (cellV18 b) (u+16) < 2 := (relRes18_same b _ _).mp r3
  have s15 : ind (u+15) 0 ⟨cellV18 b,Side.south⟩ = 1 := ind_used18 s2
  have o15 : ind (u+15) 0 ⟨cellV18 b,pairSide b⟩ = 1 := ind_used18 vj2
  refine (relRes18_other b _ _).mpr ?_
  unfold CellLap18 at lap
  omega

/-- If only the north and one more side of a visited cell are used, these two sides are paired. -/
private theorem paired_north {σ : SymbolField} {x : Cell} (b : Rotor) {s : Side} (hs : s = pairSide b ∨ s = (pairSide b).opposite)
    (h : OnGamma σ ⟨x,s⟩) (hn : ¬ OnGamma σ ⟨x,Side.south⟩) : (tiling σ x).mate s = Side.north := by
  have k := (onGamma_mate σ x s).mpr h
  have table : ∀ (b : Rotor) (T : Tile) (s : Side), (s = pairSide b ∨ s = (pairSide b).opposite) →
      T.mate s ≠ Side.south → T.mate s = Side.north := by
    intro b T s
    cases b <;> cases T <;> cases s <;> decide
  exact table b _ s hs fun e => hn (by rwa [e] at k)

/-- **The outer links at the offset 2.** -/
theorem f1_outer_links (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u) :
    F1OuterLinks18 u p b := by
  have _ := hq
  obtain ⟨hL, out, rJ, rV⟩ := offset_two u v hu hv huv h18 h b p hb hc hz hw slots hl hs hd hcut
  have at' := cut_at18 hc hcut
  have e2 : lap18 u p 2 = u + 15 := (at' 2).2
  obtain ⟨-, -, -, -, one, north, outP, only⟩ := hL
  have cR : cross ⟨cellP18 b,pairSide b⟩ = ⟨cellR18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  have cS : cross ⟨cellJ18 b,pairSide b⟩ = ⟨cellS18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  have win := fun k hk => (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1 k hk
  have only2 : ∀ k, k < 18 → (lap18 u p k = u + 15 ↔ k ∈ [2]) := fun k hk => by
    rw [(at' k).2]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← cR, onGamma_cross, ← only2 k hk]
    refine ⟨fun g => (only _ (win k hk).1 (win k hk).2.1).mp ?_, fun e => by rw [e]; exact outP⟩
    exact Nat.pos_of_ne_zero fun z => (visitCount_zero_iff _ _).mp z _ g
  · rw [← cS, onGamma_cross, ← only2 k hk]
    exact out _ (win k hk).1 (win k hk).2.1
  · rw [e2]
    refine paired_north b (Or.inl rfl) outP fun g => ?_
    have a1 := ind_used18 north
    have a2 := ind_used18 g
    have a3 : _ = visitCount (lapIter (u+15) Parity.blank) (cellP18 b) := ind_ns (u+15) 0 (cellP18 b)
    omega
  · rw [e2]
    exact tiling_mate18 rJ (by cases b <;> decide)
  · rw [e2]
    exact tiling_mate18 rJ (by cases b <;> decide)
  · rw [e2]
    exact tiling_mate18 rV (by cases b <;> decide)

/-! ## The split at T -/

/-- The sums over the offsets: the inward and the outward weight of T against the south weight of R. -/
private theorem T_bounds {u v p : Nat} {b : Rotor} (h18 : v = u + 18) {slots : List Nat} (hl : F1LinksAt u p b 0 slots) :
    edgeWeight u v ⟨cellT18 b,(pairSide b).opposite⟩ ≤ edgeWeight u v ⟨cellR18 b,Side.south⟩ + 1 ∧
    edgeWeight u v ⟨cellT18 b,pairSide b⟩ + edgeWeight u v ⟨cellR18 b,Side.south⟩ ≤ 8 := by
  have tab : slots = [2,3,8,9,16,17] := by
    rcases hl.1 with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e (by decide)
  have key : ∀ k, k < 18 →
      ind (lap18 u p k) 0 ⟨cellT18 b,(pairSide b).opposite⟩ ≤
        ind (lap18 u p k) 0 ⟨cellR18 b,Side.south⟩ + (if k = 0 then 1 else 0) ∧
      ind (lap18 u p k) 0 ⟨cellT18 b,pairSide b⟩ + ind (lap18 u p k) 0 ⟨cellR18 b,Side.south⟩ ≤
        (if k ∈ [2,3,8,9,10,11,16,17] then 1 else 0) := by
    intro k hk
    obtain ⟨-, -, -, -, -, x, act, loops, -⟩ := hl.2 k hk
    obtain ⟨g1, g2, g3, g4⟩ := outer_row_step (lap18 u p k) b
    have i1 := ind_le_one (lap18 u p k) 0 ⟨cellT18 b,(pairSide b).opposite⟩
    have i2 := ind_le_one (lap18 u p k) 0 ⟨cellT18 b,pairSide b⟩
    have i3 := ind_le_one (lap18 u p k) 0 ⟨cellR18 b,Side.south⟩
    by_cases k0 : k = 0
    · have gX := (x.mpr k0).1
      rw [ind_unused18 fun g => g3 g gX, ind_unused18 fun g => (g2 g).2 gX, ite_eq_left k0]
      exact ⟨by omega, Nat.zero_le _⟩
    · rw [ite_eq_right k0]
      by_cases a : ActiveLap (lap18 u p k)
      · have i : k ∈ [2,3,8,9,10,11,16,17] := by
          have := act.mp a
          rw [tab] at this
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
          omega
        rw [ite_eq_left i]
        by_cases r : OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellR18 b,Side.south⟩
        · rw [ind_used18 r, ind_unused18 fun g => (g2 g).1 r]
          exact ⟨by omega, by omega⟩
        · rw [ind_unused18 r, ind_unused18 fun g => (g1 g).elim r fun gX => g4 gX a]
          exact ⟨by omega, by omega⟩
      · have l : WestLoopAt (lap18 u p k) ∨ EastLoopAt (lap18 u p k) := by
          have := loops k0 a
          cases b
          · exact this
          · exact this.symm
        rw [ind_unused18 (loop_far_silent l b _).2, ind_unused18 (loop_far_silent l b _).2, ind_unused18 (loop_far_silent l b _).1]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  rw [edgeWeight_slots u v p h18, edgeWeight_slots u v p h18, edgeWeight_slots u v p h18]
  constructor
  · have k := slotSum_mono _ _ 18 fun k hk => (key k hk).1
    rw [slotSum_add] at k
    exact k
  · have k := slotSum_mono _ _ 18 fun k hk => (key k hk).2
    rw [slotSum_add] at k
    exact k

/-- **The split at T.** -/
theorem f1_outer_split (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u) :
    F1OuterSplit18 u v b := by
  have inR := (f1_outer_links u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut).1
  have wI : edgeWeight u v ⟨cellR18 b,(pairSide b).opposite⟩ = 1 := by
    rw [edgeWeight_slots u v p h18]
    refine (slotSum_congr _ (fun k => if k = 2 then 1 else 0) 18 fun k hk => ?_).trans (by decide)
    have g := inR k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g
    by_cases e : k = 2
    · exact (ind_used18 (g.mpr e)).trans (ite_eq_left e).symm
    · exact (ind_unused18 fun o => e (g.mp o)).trans (ite_eq_right e).symm
  have dS : labelDifference u v ⟨cellR18 b,Side.south⟩ = 0 := by
    cases b
    · exact delta_south u v hu hv h (-3)
    · exact delta_south u v hu hv h 3
  have even := edgeWeight_even u v huv _ dS
  -- R starts in the other block
  have rot : rotorOf (lapIter u Parity.blank (cellR18 b)) = otherBlock b := by
    have ne := (unequal_weight_parities_mask u v hu hv huv h (cellR18 b) (pairSide b).opposite Side.south (by omega)).2
    have two : ∀ b r : Rotor, r = b ∨ r = otherBlock b := by
      intro b r
      cases b <;> cases r <;> decide
    exact (two b _).resolve_left fun e => ne (tiling_mate18 e (by cases b <;> decide))
  -- its outward weight is a multiple of four
  have four : 4 ∣ edgeWeight u v ⟨cellR18 b,pairSide b⟩ := by
    have mate : (tiling (lapIter u Parity.blank) (cellR18 b)).mate Side.south = pairSide b :=
      tiling_mate18 rot (by cases b <;> decide)
    have a : labelDifference u v ⟨cellR18 b,(tiling (lapIter u Parity.blank) (cellR18 b)).mate Side.south⟩ = _ :=
      (labelDifference_admissible u v hu hv h).arc_constant ⟨cellR18 b,Side.south⟩
    rw [mate, dS] at a
    cases b
    · exact nonsupport_four_dvd u v hu hv huv h (-3) Side.west (Or.inr rfl) a
    · exact nonsupport_four_dvd u v hu hv huv h 3 Side.east (Or.inl rfl) a
  have link : edgeWeight u v ⟨cellR18 b,pairSide b⟩ = edgeWeight u v ⟨cellT18 b,(pairSide b).opposite⟩ := by
    have c : cross ⟨cellR18 b,pairSide b⟩ = ⟨cellT18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
    rw [← c, edgeWeight_cross18 h18]
  obtain ⟨b1, b2⟩ := weights_balance18 h18 (cellR18 b) b
  obtain ⟨t1, t2⟩ := T_bounds h18 hl
  have cases' : (edgeWeight u v ⟨cellT18 b,Side.north⟩ ≤ 1 ∧ edgeWeight u v ⟨cellT18 b,(pairSide b).opposite⟩ ≤ 1) ∨
      (7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩ ∧ 3 ≤ edgeWeight u v ⟨cellT18 b,(pairSide b).opposite⟩ ∧
        3 ≤ edgeWeight u v ⟨cellT18 b,pairSide b⟩) := by
    cases b
    · exact (even_column_dichotomy u v hu hv huv h (-4) (by decide) (by decide)).imp (fun k => ⟨k.1, k.2.1⟩) fun k => k
    · exact (even_column_dichotomy u v hu hv huv h 4 (by decide) (by decide)).imp (fun k => ⟨k.1, k.2.2⟩)
        fun k => ⟨k.1, k.2.2, k.2.1⟩
  have top : edgeWeight u v ⟨cellT18 b,Side.north⟩ ≤ 8 := by
    cases b
    · exact eighteen_lap_north_le_eight u v hu hv huv h18 h (-4)
    · exact eighteen_lap_north_le_eight u v hu hv huv h18 h 4
  refine ⟨rot, wI, ?_, link, ?_⟩
  · show edgeWeight u v ⟨cellR18 b,Side.north⟩ = 1
    omega
  · show (edgeWeight u v ⟨cellT18 b,Side.north⟩ ≤ 1 ∧ edgeWeight u v ⟨cellR18 b,pairSide b⟩ = 0 ∧
      edgeWeight u v ⟨cellR18 b,Side.south⟩ = 0 ∧ visitTotal u v (cellR18 b) = 1) ∨
      (7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩ ∧ edgeWeight u v ⟨cellT18 b,Side.north⟩ ≤ 8 ∧
        edgeWeight u v ⟨cellR18 b,pairSide b⟩ = 4 ∧ edgeWeight u v ⟨cellR18 b,Side.south⟩ = 4 ∧ visitTotal u v (cellR18 b) = 5)
    omega

end TurmiteLean.Highways.PlateauEighteenLap
