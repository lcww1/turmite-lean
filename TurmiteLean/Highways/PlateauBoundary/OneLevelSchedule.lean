import TurmiteLean.Highways.PlateauBoundary.OneLevelResidue

/-!
# The eight laps from the even to the odd opposite double

**Setting.** u < v are odd returns of the blank LLRR history with equal return data. Laps are absolute and lie in [u, v), and
r = `mirrorMate u v m` is the cyclic mate, which pairs v - 1 with u. V = `rayRises u v true + rayRises u v false` and
s = `columnLevel u v (-2) + columnLevel u v 2`.

**Notation.** For a rotor b, O = (0, 0), X = `pairCell b` is the neighbour (-1, 0) for `left` and (1, 0) for `right`, and
Y = `pairCell (otherBlock b)` is the other neighbour. The laps m, r, e and q are those of `OneLevelDoubles` and i and j those of
`OneLevelOutwardOrder`. The offset k stands for the lap `oneLevelLap u v e k`, read forward from the even lap e with u after v - 1.
`oneLevelValue b` is the symbol for `left` and the symbol plus 2 modulo 4 for `right`. This shift is notation only, and nothing is
asserted about a symmetry of the history.

**The schedule.** Values at the start of the lap, visit counts, and the event.

  offset   O X Y   visits O X Y   event
  0        0 2 2          2 1 1   crossing at Y, the lap e
  1        2 3 3          1 0 1   reflected loop through Y
  2        3 3 0          1 1 1   crossing at X with its outward side, the lap i
  3        0 0 1          1 1 0   reflected loop through X
  4        1 1 1          1 1 0   reflected loop through X
  5        2 2 1          1 1 1   crossing at X with its outward side, the lap j
  6        3 3 2          1 0 1   reflected loop through Y
  7        0 3 3          2 1 1   crossing at Y, the lap q

**Results.**
* `one_level_schedule_of_order`: the schedule holds if v - u is at least 8, the outward weight of Y is zero, and the laps are as in
  `OneLevelDoubles` and `OneLevelOutwardOrder`.
* `eight_equality_forced_schedule`: if v - u = 8V + 8 and s = 1, the length and the weight need not be assumed.
* `eight_equality_one_schedule`: if v - u = 8V + 8 and s = 1, there are laps with the allocation, the order and the schedule.

**Route.** Let d be the offset of q. At an offset k with 0 < k ≤ d a double of O can only be q, since m and r lie after q. The lap q
starts at O with value 0 and crosses at Y. Each lap obeys `LapRule`. The values advance by the visit counts. For each of X and Y,
the south side is used at an even offset exactly when it is used at the next offset. These rules determine offset 1.
At offset 2 either X uses its outward side or neither neighbour uses its south side. The latter case forces a double of O with
value 2 at offset 5, which is impossible. The outward use determines the remaining offsets through 7, where O doubles, so d = 7.

**Scope.** These are necessary conditions. It is not shown that such a pair u < v exists, nor that none does. The proofs require
no prescribed natural order of e and q or parity of m. The table stops at offset 7. At the join from v - 1 to u we use equal
endpoint tilings and equal endpoint symbols at O, X and Y, without assuming periodicity. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-- The lap k places after e in [u, v), wrapping once from v - 1 to u. It is meant for e in [u, v) and k < v - u. -/
def oneLevelLap (u v e k : Nat) : Nat :=
  if e + k < v then e + k else u + (e + k - v)

/-- The symbol relative to the block b: 0, 1 in the block b and 2, 3 in the other block. -/
def oneLevelValue (b : Rotor) (a : Symbol) : Nat :=
  (a.val + (if b = .left then 0 else 2)) % 4

/-- The lap t has the reflected loop through `pairCell b`: the west loop for `left` and the east loop for `right`. -/
def OneLevelLoop (b : Rotor) (t : Nat) : Prop :=
  if b = .left then WestLoopAt t else EastLoopAt t

/-- The lap q is at offset 7 from e, and the offsets 0, ..., 7 follow the table of the header: the range and parity of the lap, the
values and visit counts at O, X and Y, the crossings at X and Y, the outward uses, and the reflected loops through X and Y. -/
def OneLevelSchedule (u v : Nat) (b : Rotor) (e q : Nat) : Prop :=
  q = oneLevelLap u v e 7 ∧
  ∀ k : Nat, k < 8 →
    let t := oneLevelLap u v e k
    let σ := lapIter t Parity.blank
    let X := pairCell b
    let Y := pairCell (otherBlock b)
    u ≤ t ∧ t < v ∧ t % 2 = k % 2 ∧
    oneLevelValue b (σ (0,0)) = [0,2,3,0,1,2,3,0].getD k 0 ∧
    oneLevelValue b (σ X) = [2,3,3,0,1,2,3,3].getD k 0 ∧
    oneLevelValue b (σ Y) = [2,3,0,1,1,1,2,3].getD k 0 ∧
    visitCount σ (0,0) = [2,1,1,1,1,1,1,2].getD k 0 ∧
    visitCount σ X = [1,0,1,1,1,1,0,1].getD k 0 ∧
    visitCount σ Y = [1,1,1,0,0,1,1,1].getD k 0 ∧
    (OnGamma σ ⟨X,Side.south⟩ ↔ k ∈ [2,3,4,5]) ∧
    (OnGamma σ ⟨Y,Side.south⟩ ↔ k ∈ [0,1,6,7]) ∧
    (OutwardUse b t ↔ k = 2 ∨ k = 5) ∧
    ¬ OutwardUse (otherBlock b) t ∧
    (OneLevelLoop b t ↔ k = 3 ∨ k = 4) ∧
    (OneLevelLoop (otherBlock b) t ↔ k = 1 ∨ k = 6)

/-! ## The index -/

private theorem lap_range (u v e k : Nat) (he : u ≤ e) (hev : e < v) (hk : k < v - u) :
    u ≤ oneLevelLap u v e k ∧ oneLevelLap u v e k < v := by
  unfold oneLevelLap
  split <;> omega

private theorem lap_parity (u v e k : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h0 : e % 2 = 0) :
    oneLevelLap u v e k % 2 = k % 2 := by
  unfold oneLevelLap
  split <;> omega

private theorem lap_succ (u v e k : Nat) (he : u ≤ e) (hev : e < v) (hk : k < v - u) :
    oneLevelLap u v e (k+1) = if oneLevelLap u v e k + 1 = v then u else oneLevelLap u v e k + 1 := by
  unfold oneLevelLap
  split <;> split <;> split <;> omega

private theorem lap_inj (u v e j k : Nat) (hj : j < v - u) (hk : k < v - u)
    (h : oneLevelLap u v e j = oneLevelLap u v e k) : j = k := by
  unfold oneLevelLap at h
  split at h <;> split at h <;> omega

private theorem lap_zero (u v e : Nat) (hev : e < v) : oneLevelLap u v e 0 = e := by
  unfold oneLevelLap
  split <;> omega

/-- Every lap other than e has a positive offset below v - u. -/
private theorem lap_offset (u v e q : Nat) (he : u ≤ e) (hev : e < v) (hq : u ≤ q) (hqv : q < v) (hne : e ≠ q) :
    ∃ d, 0 < d ∧ d < v - u ∧ oneLevelLap u v e d = q := by
  by_cases c : e < q
  · refine ⟨q-e, by omega, by omega, ?_⟩
    unfold oneLevelLap
    split <;> omega
  · refine ⟨(v-e)+(q-u), by omega, by omega, ?_⟩
    unfold oneLevelLap
    split <;> omega

/-- The offsets strictly between 0 and d are the laps strictly between e and the lap at d. -/
private theorem lap_arc (u v e d k : Nat) (he : u ≤ e) (hev : e < v) (hd : d < v - u) (hk : k < v - u) :
    OpenLapArc u v e (oneLevelLap u v e d) (oneLevelLap u v e k) ↔ 0 < k ∧ k < d := by
  unfold OpenLapArc oneLevelLap
  split <;> split <;> omega

/-- A lap strictly between the lap at d and e does not have an offset up to d. -/
private theorem lap_not_after (u v e d k m : Nat) (hd : d < v - u) (hkd : k ≤ d)
    (h : OpenLapArc u v (oneLevelLap u v e d) e m) : oneLevelLap u v e k ≠ m := by
  unfold OpenLapArc oneLevelLap at h
  unfold oneLevelLap
  split at h <;> split <;> omega

/-! ## Steps and mirror pairing by offset

The three lemmas are adapted from `join_symbol`, `lap18_symbol_step` and `lap18_south_pair` in PlateauEighteenLap/CommonClock.lean, for
an arbitrary separation. -/

private theorem join_symbol (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int)
    (hi : i = 0 ∨ i = 1 ∨ i = -1) : lapIter v Parity.blank (i,0) = lapIter u Parity.blank (i,0) := by
  rw [field_eq_toggle u v hu hv h]
  refine toggleOn_of_not _ fun hx => ?_
  have k := mask_ne u v hu hv h i hx
  omega

private theorem symbol_next (u v e : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (he : u ≤ e) (hev : e < v) (i : Int) (hi : i = 0 ∨ i = 1 ∨ i = -1) (k : Nat) (hk : k < v - u) :
    lapIter (oneLevelLap u v e (k+1)) Parity.blank (i,0) = lapIter (oneLevelLap u v e k) Parity.blank (i,0) +
      increment (visitCount (lapIter (oneLevelLap u v e k) Parity.blank) (i,0)) := by
  have s : lapIter (oneLevelLap u v e k + 1) Parity.blank (i,0) = lapIter (oneLevelLap u v e k) Parity.blank (i,0) +
      increment (visitCount (lapIter (oneLevelLap u v e k) Parity.blank) (i,0)) := symbol_step _ 0 _
  rw [lap_succ u v e k he hev hk]
  split
  · next j =>
    rw [j, join_symbol u v hu hv h i hi] at s
    exact s
  · exact s

private theorem south_pair (u v e : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (he : u ≤ e) (hev : e < v) (h0 : e % 2 = 0) (i : Int) (k : Nat) (hk : k < v - u) (hk0 : k % 2 = 0) :
    OnGamma (lapIter (oneLevelLap u v e k) Parity.blank) ⟨(i,0),Side.south⟩ ↔
      OnGamma (lapIter (oneLevelLap u v e (k+1)) Parity.blank) ⟨(i,0),Side.south⟩ := by
  have m : OnGamma (lapIter (oneLevelLap u v e k) Parity.blank) ⟨(i,0),Side.south⟩ ↔
      OnGamma (lapIter (oneLevelLap u v e k + 1) Parity.blank) ⟨(i,0),Side.south⟩ :=
    mirror_pairing _ ((lap_parity u v e k hu hv h0).trans hk0) i
  rw [lap_succ u v e k he hev hk]
  split
  · next j =>
    rw [j, onGamma_eq_of_tiling (tiling_eq_of_rotor h.2.1)] at m
    exact m
  · exact m

/-! ## Values and sides

The declarations up to `ind_mate` are adapted from the private ones in PlateauEighteenLap/CommonClock.lean and
PlateauEighteenLap/NeighbourSchedules.lean. -/

private theorem value_table : ∀ (b : Rotor) (a : Symbol), oneLevelValue b a < 4 ∧ (rotorOf a = b ↔ oneLevelValue b a < 2) ∧
    (rotorOf a = otherBlock b ↔ 2 ≤ oneLevelValue b a) ∧ oneLevelValue b a % 2 = a.val % 2 := by
  intro b
  cases b <;> decide

private theorem value_add : ∀ (b : Rotor) (a : Symbol) (m : Fin 3),
    oneLevelValue b (a + increment m.val) = (oneLevelValue b a + m.val) % 4 := by
  intro b
  cases b <;> decide

private theorem value_visit (b : Rotor) (a : Symbol) (σ : SymbolField) (x : Cell) :
    oneLevelValue b (a + increment (visitCount σ x)) = (oneLevelValue b a + visitCount σ x) % 4 :=
  value_add b a ⟨_, Nat.lt_succ_of_le (visitCount_le_two _ _)⟩

private theorem pair_column (b : Rotor) : ∃ i : Int, (i = 0 ∨ i = 1 ∨ i = -1) ∧ pairCell b = (i,0) := by
  cases b
  · exact ⟨-1, Or.inr (Or.inr rfl), rfl⟩
  · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩

private theorem other_other (b : Rotor) : otherBlock (otherBlock b) = b := by cases b <;> rfl

private theorem side_opposite (b : Rotor) : (pairSide b).opposite = pairSide (otherBlock b) := by cases b <;> rfl

private theorem inward_edge (b : Rotor) :
    cross ⟨(0,0), pairSide b⟩ = ⟨pairCell b, (pairSide b).opposite⟩ := by cases b <;> rfl

/-- In the block c the south side of the origin is paired with the side towards `pairCell c`. -/
private theorem origin_mate (c : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) c).mate Side.south = pairSide c := by cases c <;> decide

/-- In the block c the south side of `pairCell c` is paired with its inward side. -/
private theorem pair_same (c : Rotor) :
    (Tile.ofRotor (oddColour (pairCell c)) c).mate Side.south = (pairSide c).opposite := by cases c <;> decide

/-- In the other block the south side of `pairCell c` is paired with its outward side. -/
private theorem pair_other (c : Rotor) :
    (Tile.ofRotor (oddColour (pairCell c)) (otherBlock c)).mate Side.south = pairSide c := by cases c <;> decide

private theorem ind_congr {s t : Nat} {p q : LatticeHalfEdge}
    (h : OnGamma (lapIter s Parity.blank) p ↔ OnGamma (lapIter t Parity.blank) q) : ind s 0 p = ind t 0 q := by
  by_cases g : OnGamma (lapIter s Parity.blank) p
  · rw [(ind_one_iff s 0 p).mpr g, (ind_one_iff t 0 q).mpr (h.mp g)]
  · rw [(ind_zero_iff s 0 p).mpr g, (ind_zero_iff t 0 q).mpr fun g' => g (h.mpr g')]

/-- The side paired with south is used exactly when south is used. -/
private theorem ind_mate {t : Nat} {x : Cell} {c : Rotor} {s : Side} (hr : rotorOf (lapIter t Parity.blank x) = c)
    (hm : (Tile.ofRotor (oddColour x) c).mate Side.south = s) : ind t 0 ⟨x,s⟩ = ind t 0 ⟨x,Side.south⟩ := by
  apply ind_congr
  have k := onGamma_mate (lapIter t Parity.blank) x Side.south
  rw [tiling_apply, hr, hm] at k
  exact k

/-- The loop through `pairCell c` is the case that the origin and `pairCell c` are both in the block c. Adapted from the private
`loop_iff` in PlateauEighteenLap/NeighbourSchedules.lean. -/
private theorem loop_iff (c : Rotor) (t : Nat) : OneLevelLoop c t ↔
    rotorOf (lapIter t Parity.blank (0,0)) = c ∧ rotorOf (lapIter t Parity.blank (pairCell c)) = c := by
  have key : ∀ (c r r' : Rotor),
      ((Tile.ofRotor (oddColour (0,0)) r).mate Side.south = pairSide c ∧
        (Tile.ofRotor (oddColour (pairCell c)) r').mate (pairSide c).opposite = Side.south) ↔ r = c ∧ r' = c := by
    intro c r r'
    cases c <;> cases r <;> cases r' <;> decide
  rw [← key c]
  cases c <;> exact Iff.rfl

/-- The loop through `pairCell c` uses neither its outward side nor the side of the origin away from it. Adapted from the private
`loop_sides` in PlateauEighteenLap/NeighbourSchedules.lean. -/
private theorem loop_sides (c : Rotor) (t : Nat) (h : OneLevelLoop c t) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨pairCell c,pairSide c⟩ ∧
    ¬ OnGamma (lapIter t Parity.blank) ⟨(0,0),pairSide (otherBlock c)⟩ ∧
    ¬ OnGamma (lapIter t Parity.blank) ⟨pairCell (otherBlock c),pairSide (otherBlock c)⟩ := by
  cases c
  · have hl : WestLoopAt t := h
    rw [west_loop_ports_iff t hl, west_loop_ports_iff t hl, west_loop_ports_iff t hl]
    decide
  · have hl : EastLoopAt t := h
    rw [east_loop_ports_iff t hl, east_loop_ports_iff t hl, east_loop_ports_iff t hl]
    decide

/-- Copied from the private declaration of this name in PlateauEighteenLap/NeighbourSchedules.lean. -/
private theorem outward_south (b : Rotor) (t : Nat) (h : OnGamma (lapIter t Parity.blank) ⟨pairCell b,pairSide b⟩) :
    OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩ := by
  cases b
  · exact west_outward_forces_south t h
  · exact east_outward_forces_south t h

/-- A lap crosses at most one of the two neighbours of the origin. Adapted from the private `not_both_neighbours` in
OneLevelResidue.lean. -/
private theorem one_crossing (b : Rotor) (t : Nat) :
    ind t 0 ⟨pairCell b,Side.south⟩ + ind t 0 ⟨pairCell (otherBlock b),Side.south⟩ ≤ 1 := by
  obtain ⟨a, -, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have no : ¬ (OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩ ∧
      OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩) := fun g => by
    have a1 := (hiff (-1)).mp g.1
    have a2 := (hiff 1).mp g.2
    omega
  have l1 := ind_le_one t 0 ⟨pairCell b,Side.south⟩
  have l2 := ind_le_one t 0 ⟨pairCell (otherBlock b),Side.south⟩
  apply Classical.byContradiction
  intro hc
  have g1 := (ind_one_iff t 0 ⟨pairCell b,Side.south⟩).mp (by omega)
  have g2 := (ind_one_iff t 0 ⟨pairCell (otherBlock b),Side.south⟩).mp (by omega)
  cases b
  · exact no ⟨g1, g2⟩
  · exact no ⟨g2, g1⟩

/-! ## One lap -/

/-- The rules of one lap. Here o, x and y are the values at O, X and Y, a and c the uses of the inward sides of X and Y, w the use
of the outward side of X, and p and s the uses of the south sides of X and Y. The rules hold when the outward side of Y is unused. -/
private def LapRule (o x y a w c p s : Nat) : Prop :=
  (o < 4 ∧ x < 4 ∧ y < 4 ∧ a ≤ 1 ∧ w ≤ 1 ∧ c ≤ 1) ∧
  (o < 2 → a = 1) ∧ (2 ≤ o → c = 1) ∧
  (x < 2 → p = a) ∧ (2 ≤ x → p = w) ∧ (y < 2 → s = 0) ∧ (2 ≤ y → s = c) ∧
  w ≤ p ∧ p + s ≤ 1 ∧
  (o < 2 → x < 2 → w = 0 ∧ c = 0) ∧ (2 ≤ o → 2 ≤ y → w = 0 ∧ a = 0)

private theorem lap_rule (b : Rotor) (t : Nat) (hout : ¬ OutwardUse (otherBlock b) t) :
    LapRule (oneLevelValue b (lapIter t Parity.blank (0,0))) (oneLevelValue b (lapIter t Parity.blank (pairCell b)))
      (oneLevelValue b (lapIter t Parity.blank (pairCell (otherBlock b))))
      (ind t 0 ⟨(0,0),pairSide b⟩) (ind t 0 ⟨pairCell b,pairSide b⟩) (ind t 0 ⟨(0,0),pairSide (otherBlock b)⟩)
      (ind t 0 ⟨pairCell b,Side.south⟩) (ind t 0 ⟨pairCell (otherBlock b),Side.south⟩) ∧
    visitCount (lapIter t Parity.blank) (0,0) = ind t 0 ⟨(0,0),pairSide b⟩ + ind t 0 ⟨(0,0),pairSide (otherBlock b)⟩ ∧
    visitCount (lapIter t Parity.blank) (pairCell b) = ind t 0 ⟨(0,0),pairSide b⟩ + ind t 0 ⟨pairCell b,pairSide b⟩ ∧
    visitCount (lapIter t Parity.blank) (pairCell (otherBlock b)) = ind t 0 ⟨(0,0),pairSide (otherBlock b)⟩ := by
  obtain ⟨o4, oS, oO, -⟩ := value_table b (lapIter t Parity.blank (0,0))
  obtain ⟨x4, xS, xO, -⟩ := value_table b (lapIter t Parity.blank (pairCell b))
  obtain ⟨y4, yS, yO, -⟩ := value_table b (lapIter t Parity.blank (pairCell (otherBlock b)))
  have crossIn : ∀ c : Rotor, ind t 0 ⟨pairCell c,(pairSide c).opposite⟩ = ind t 0 ⟨(0,0),pairSide c⟩ := fun c => by
    rw [← inward_edge]
    exact ind_cross t 0 _
  have z : ind t 0 ⟨pairCell (otherBlock b),pairSide (otherBlock b)⟩ = 0 := (ind_zero_iff t 0 _).mpr hout
  have vO : ind t 0 ⟨(0,0),pairSide b⟩ + ind t 0 ⟨(0,0),(pairSide b).opposite⟩ =
    visitCount (lapIter t Parity.blank) (0,0) := ind_opp t 0 _ _
  rw [side_opposite] at vO
  have vX : ind t 0 ⟨pairCell b,pairSide b⟩ + ind t 0 ⟨pairCell b,(pairSide b).opposite⟩ =
    visitCount (lapIter t Parity.blank) (pairCell b) := ind_opp t 0 _ _
  rw [crossIn] at vX
  have vY : ind t 0 ⟨pairCell (otherBlock b),pairSide (otherBlock b)⟩ +
      ind t 0 ⟨pairCell (otherBlock b),(pairSide (otherBlock b)).opposite⟩ =
    visitCount (lapIter t Parity.blank) (pairCell (otherBlock b)) := ind_opp t 0 _ _
  rw [crossIn, z, Nat.zero_add] at vY
  have south := origin_south_one t 0
  refine ⟨⟨⟨o4, x4, y4, ind_le_one t 0 _, ind_le_one t 0 _, ind_le_one t 0 _⟩,
    fun h => (ind_mate (oS.mpr h) (origin_mate b)).trans south,
    fun h => (ind_mate (oO.mpr h) (origin_mate (otherBlock b))).trans south,
    fun h => (ind_mate (xS.mpr h) (pair_same b)).symm.trans (crossIn b),
    fun h => (ind_mate (xO.mpr h) (pair_other b)).symm,
    fun h => ?_, fun h => (ind_mate (yO.mpr h) (pair_same (otherBlock b))).symm.trans (crossIn (otherBlock b)),
    ?_, one_crossing b t, fun h h' => ?_, fun h h' => ?_⟩, vO.symm, by omega, vY.symm⟩
  · have hm := pair_other (otherBlock b)
    rw [other_other] at hm
    exact (ind_mate (yS.mpr h) hm).symm.trans z
  · by_cases g : OnGamma (lapIter t Parity.blank) ⟨pairCell b,pairSide b⟩
    · rw [(ind_one_iff t 0 _).mpr (outward_south b t g)]
      exact ind_le_one t 0 _
    · rw [(ind_zero_iff t 0 _).mpr g]
      exact Nat.zero_le _
  · have l := loop_sides b t ((loop_iff b t).mpr ⟨oS.mpr h, xS.mpr h'⟩)
    exact ⟨(ind_zero_iff t 0 _).mpr l.1, (ind_zero_iff t 0 _).mpr l.2.1⟩
  · have l := loop_sides (otherBlock b) t ((loop_iff _ t).mpr ⟨oO.mpr h, yO.mpr h'⟩)
    rw [other_other] at l
    exact ⟨(ind_zero_iff t 0 _).mpr l.2.2, (ind_zero_iff t 0 _).mpr l.2.1⟩

/-! ## The deduction by offset -/

private theorem rule_loop_x {o x y a w c p s : Nat} (f : LapRule o x y a w c p s) (ho : o < 2) (hx : x < 2) :
    a = 1 ∧ w = 0 ∧ c = 0 ∧ p = 1 ∧ s = 0 := by
  obtain ⟨-, fa, -, fp, -, -, -, -, fs, fl, -⟩ := f
  have h1 := fa ho
  have h2 := fp hx
  have h3 := fl ho hx
  clear fa fp fl
  omega

private theorem rule_loop_y {o x y a w c p s : Nat} (f : LapRule o x y a w c p s) (ho : 2 ≤ o) (hy : 2 ≤ y) :
    a = 0 ∧ w = 0 ∧ c = 1 ∧ p = 0 ∧ s = 1 := by
  obtain ⟨-, -, fc, -, -, -, fs, -, fq, -, fl⟩ := f
  have h1 := fc ho
  have h2 := fs hy
  have h3 := fl ho hy
  clear fc fs fl
  omega

/-- When O is in the other block, Y is in b and O does not double, the lap uses the link from O to Y.
It omits the link from O to X and the south side of Y. -/
private theorem rule_other {o x y a w c p s : Nat} (f : LapRule o x y a w c p s) (ho : 2 ≤ o) (hy : y < 2)
    (n : a + c ≠ 2) : a = 0 ∧ c = 1 ∧ s = 0 := by
  obtain ⟨⟨-, -, -, la, -, -⟩, -, fc, -, -, fs, -⟩ := f
  have h1 := fc ho
  have h2 := fs hy
  clear fc fs
  omega

private theorem rule_far {o x y a w c p s : Nat} (f : LapRule o x y a w c p s) (hx : 2 ≤ x) : p = w :=
  f.2.2.2.2.1 hx

/-- The start: a double of O with value 0 that crosses at Y, with an even value at X. -/
private theorem rule_start {o x y a w c p s : Nat} (f : LapRule o x y a w c p s) (ho : o = 0) (m : a + c = 2) (hs : s = 1)
    (e : x % 2 = 0) : x = 2 ∧ 2 ≤ y ∧ y < 4 ∧ a = 1 ∧ w = 0 ∧ c = 1 ∧ p = 0 := by
  obtain ⟨⟨-, lx, ly, -, -, lc⟩, fa, -, fp, -, fs, -, fw, fq, -⟩ := f
  have h1 := fa (by omega)
  have h2 : ¬ x < 2 := fun k => by
    have := fp k
    clear fa fp fs
    omega
  have h3 : ¬ y < 2 := fun k => by
    have := fs k
    clear fa fp fs
    omega
  clear fa fp fs
  omega

private theorem rule_south_y {o x y a w c p s : Nat} (f : LapRule o x y a w c p s) (hs : s = 1) : 2 ≤ y ∧ y < 4 ∧ p = 0 := by
  obtain ⟨⟨-, -, ly, -⟩, -, -, -, -, fs, -, -, fq, -⟩ := f
  have h3 : ¬ y < 2 := fun k => by
    have := fs k
    clear fs
    omega
  clear fs
  omega

/-- The values and uses at one offset, in the order of `LapRule`. -/
private def Row (o x y a w c p s : Nat) (o' x' y' a' w' c' p' s' : Nat) : Prop :=
  o = o' ∧ x = x' ∧ y = y' ∧ a = a' ∧ w = w' ∧ c = c' ∧ p = p' ∧ s = s'

section Walk
variable (o x y a w c p s : Nat → Nat) (d : Nat)
  (F : ∀ k, k < 8 → LapRule (o k) (x k) (y k) (a k) (w k) (c k) (p k) (s k))
  (S : ∀ k, k < 7 → o (k+1) = (o k + (a k + c k)) % 4 ∧ x (k+1) = (x k + (a k + w k)) % 4 ∧ y (k+1) = (y k + c k) % 4)
  (px : ∀ k, k < 7 → k % 2 = 0 → p k = p (k+1))
  (ps : ∀ k, k < 7 → k % 2 = 0 → s k = s (k+1))
  (D : ∀ k, 0 < k → k < 8 → k ≤ d → (a k + c k = 2 ↔ k = d) ∧ (k = d → o k = 0 ∧ s k = 1))
include S in
/-- The values at the next offset. -/
private theorem next_values (k : Nat) (hk : k < 7) {o' x' y' a' w' c' : Nat} (ho : o k = o') (hx : x k = x') (hy : y k = y')
    (ha : a k = a') (hw : w k = w') (hc : c k = c') :
    o (k+1) = (o' + (a' + c')) % 4 ∧ x (k+1) = (x' + (a' + w')) % 4 ∧ y (k+1) = (y' + c') % 4 := by
  subst ho hx hy ha hw hc
  exact S k hk

include D in
/-- For 0 < k < 8 with k ≤ d, a nonzero value at O or no crossing at Y forces k < d and excludes a double of O. -/
private theorem not_double (k : Nat) (k0 : 0 < k) (k8 : k < 8) (hk : k ≤ d) (n : o k ≠ 0 ∨ s k ≠ 1) :
    k < d ∧ a k + c k ≠ 2 := by
  obtain ⟨h1, h2⟩ := D k k0 k8 hk
  have ne : k ≠ d := fun e => n.elim (fun g => g (h2 e).1) (fun g => g (h2 e).2)
  exact ⟨Nat.lt_of_le_of_ne hk ne, fun g => ne (h1.mp g)⟩

include F S D

include ps in
/-- The offsets 0, 1 and 2, the last up to the use of the outward side of X. -/
private theorem walk_start (hd : 0 < d) (o0 : o 0 = 0) (m0 : a 0 + c 0 = 2) (s0 : s 0 = 1) (x0 : x 0 % 2 = 0) :
    Row (o 0) (x 0) (y 0) (a 0) (w 0) (c 0) (p 0) (s 0) 0 2 2 1 0 1 0 1 ∧
    Row (o 1) (x 1) (y 1) (a 1) (w 1) (c 1) (p 1) (s 1) 2 3 3 0 0 1 0 1 ∧
    (o 2 = 3 ∧ x 2 = 3 ∧ y 2 = 0 ∧ a 2 = 0 ∧ c 2 = 1 ∧ p 2 = w 2 ∧ s 2 = 0) ∧ 2 < d := by
  obtain ⟨x0', y0l, y0u, a0, w0, c0, p0⟩ := rule_start (F 0 (by omega)) o0 m0 s0 x0
  have n1 : o 1 = 2 ∧ x 1 = 3 ∧ y 1 = (y 0 + 1) % 4 := next_values o x y a w c S 0 (by omega) o0 x0' rfl a0 w0 c0
  have s1 : s 1 = 1 := (ps 0 (by omega) rfl).symm.trans s0
  have y1 := (rule_south_y (F 1 (by omega)) s1).1
  have y0' : y 0 = 2 := by omega
  have y1' : y 1 = 3 := by omega
  obtain ⟨a1, w1, c1, p1, -⟩ := rule_loop_y (F 1 (by omega)) (by omega) y1
  have d1 := (not_double o a c s d D 1 (by omega) (by omega) hd (Or.inl (by omega))).1
  have n2 : o 2 = 3 ∧ x 2 = 3 ∧ y 2 = 0 := next_values o x y a w c S 1 (by omega) n1.1 n1.2.1 y1' a1 w1 c1
  obtain ⟨d2, m2⟩ := not_double o a c s d D 2 (by omega) (by omega) d1 (Or.inl (by omega))
  obtain ⟨a2, c2, s2⟩ := rule_other (F 2 (by omega)) (by omega) (by omega) m2
  have p2 := rule_far (F 2 (by omega)) (by omega)
  exact ⟨⟨o0, x0', y0', a0, w0, c0, p0, s0⟩, ⟨n1.1, n1.2.1, y1', a1, w1, c1, p1, s1⟩,
    ⟨n2.1, n2.2.1, n2.2.2, a2, c2, p2, s2⟩, d2⟩

include px in
/-- At offset 2 the outward side of X is used. Otherwise the origin has a double with value 2 at offset 5. -/
private theorem walk_outward (h2 : o 2 = 3 ∧ x 2 = 3 ∧ y 2 = 0 ∧ a 2 = 0 ∧ c 2 = 1 ∧ p 2 = w 2 ∧ s 2 = 0) (hd : 2 < d) :
    w 2 = 1 := by
  obtain ⟨o2, x2, y2, a2, c2, p2, s2⟩ := h2
  have l2 : w 2 ≤ 1 := (F 2 (by omega)).1.2.2.2.2.1
  apply Classical.byContradiction
  intro hw
  have w2 : w 2 = 0 := by omega
  obtain ⟨o3, x3, y3⟩ : o 3 = 0 ∧ x 3 = 3 ∧ y 3 = 1 := next_values o x y a w c S 2 (by omega) o2 x2 y2 a2 w2 c2
  have p3 : p 2 = p 3 := px 2 (by omega) rfl
  have w3 : w 3 = 0 := by
    have := rule_far (F 3 (by omega)) (by omega)
    omega
  have a3 : a 3 = 1 := (F 3 (by omega)).2.1 (by omega)
  have s3 : s 3 = 0 := (F 3 (by omega)).2.2.2.2.2.1 (by omega)
  obtain ⟨d3, m3⟩ := not_double o a c s d D 3 (by omega) (by omega) hd (Or.inr (by omega))
  have c3 : c 3 = 0 := by
    have : c 3 ≤ 1 := (F 3 (by omega)).1.2.2.2.2.2
    omega
  obtain ⟨o4, x4, y4⟩ : o 4 = 1 ∧ x 4 = 0 ∧ y 4 = 1 := next_values o x y a w c S 3 (by omega) o3 x3 y3 a3 w3 c3
  obtain ⟨a4, w4, c4, p4, -⟩ := rule_loop_x (F 4 (by omega)) (by omega) (by omega)
  have d4 := (not_double o a c s d D 4 (by omega) (by omega) d3 (Or.inl (by omega))).1
  obtain ⟨o5, x5, y5⟩ : o 5 = 2 ∧ x 5 = 1 ∧ y 5 = 1 := next_values o x y a w c S 4 (by omega) o4 x4 y4 a4 w4 c4
  have p5 : p 4 = p 5 := px 4 (by omega) rfl
  have a5 : p 5 = a 5 := (F 5 (by omega)).2.2.2.1 (by omega)
  have c5 : c 5 = 1 := (F 5 (by omega)).2.2.1 (by omega)
  have m5 := (not_double o a c s d D 5 (by omega) (by omega) d4 (Or.inl (by omega))).2
  omega

include px ps in
/-- The offsets 3, ..., 7 after an outward use at offset 2, and the position of q. -/
private theorem walk_end (h2 : o 2 = 3 ∧ x 2 = 3 ∧ y 2 = 0 ∧ a 2 = 0 ∧ c 2 = 1 ∧ p 2 = w 2 ∧ s 2 = 0) (hd : 2 < d)
    (w2 : w 2 = 1) :
    Row (o 3) (x 3) (y 3) (a 3) (w 3) (c 3) (p 3) (s 3) 0 0 1 1 0 0 1 0 ∧
    Row (o 4) (x 4) (y 4) (a 4) (w 4) (c 4) (p 4) (s 4) 1 1 1 1 0 0 1 0 ∧
    Row (o 5) (x 5) (y 5) (a 5) (w 5) (c 5) (p 5) (s 5) 2 2 1 0 1 1 1 0 ∧
    Row (o 6) (x 6) (y 6) (a 6) (w 6) (c 6) (p 6) (s 6) 3 3 2 0 0 1 0 1 ∧
    Row (o 7) (x 7) (y 7) (a 7) (w 7) (c 7) (p 7) (s 7) 0 3 3 1 0 1 0 1 ∧ d = 7 := by
  obtain ⟨o2, x2, y2, a2, c2, p2, s2⟩ := h2
  obtain ⟨o3, x3, y3⟩ : o 3 = 0 ∧ x 3 = 0 ∧ y 3 = 1 := next_values o x y a w c S 2 (by omega) o2 x2 y2 a2 w2 c2
  obtain ⟨a3, w3, c3, p3, s3⟩ := rule_loop_x (F 3 (by omega)) (by omega) (by omega)
  have d3 := (not_double o a c s d D 3 (by omega) (by omega) hd (Or.inr (by omega))).1
  obtain ⟨o4, x4, y4⟩ : o 4 = 1 ∧ x 4 = 1 ∧ y 4 = 1 := next_values o x y a w c S 3 (by omega) o3 x3 y3 a3 w3 c3
  obtain ⟨a4, w4, c4, p4, s4⟩ := rule_loop_x (F 4 (by omega)) (by omega) (by omega)
  have d4 := (not_double o a c s d D 4 (by omega) (by omega) d3 (Or.inl (by omega))).1
  obtain ⟨o5, x5, y5⟩ : o 5 = 2 ∧ x 5 = 2 ∧ y 5 = 1 := next_values o x y a w c S 4 (by omega) o4 x4 y4 a4 w4 c4
  obtain ⟨d5, m5⟩ := not_double o a c s d D 5 (by omega) (by omega) d4 (Or.inl (by omega))
  obtain ⟨a5, c5, s5⟩ := rule_other (F 5 (by omega)) (by omega) (by omega) m5
  have p5 : p 5 = 1 := (px 4 (by omega) rfl).symm.trans p4
  have w5 : w 5 = 1 := (rule_far (F 5 (by omega)) (by omega)).symm.trans p5
  obtain ⟨o6, x6, y6⟩ : o 6 = 3 ∧ x 6 = 3 ∧ y 6 = 2 := next_values o x y a w c S 5 (by omega) o5 x5 y5 a5 w5 c5
  obtain ⟨a6, w6, c6, p6, s6⟩ := rule_loop_y (F 6 (by omega)) (by omega) (by omega)
  have d6 := (not_double o a c s d D 6 (by omega) (by omega) d5 (Or.inl (by omega))).1
  obtain ⟨o7, x7, y7⟩ : o 7 = 0 ∧ x 7 = 3 ∧ y 7 = 3 := next_values o x y a w c S 6 (by omega) o6 x6 y6 a6 w6 c6
  have s7 : s 7 = 1 := (ps 6 (by omega) rfl).symm.trans s6
  have p7 := (rule_south_y (F 7 (by omega)) s7).2.2
  have w7 : w 7 = 0 := (rule_far (F 7 (by omega)) (by omega)).symm.trans p7
  have a7 : a 7 = 1 := (F 7 (by omega)).2.1 (by omega)
  have c7 : c 7 = 1 := ((F 7 (by omega)).2.2.2.2.2.2.1 (by omega)).symm.trans s7
  have d7 : 7 = d := (D 7 (by omega) (by omega) d6).1.mp (by omega)
  exact ⟨⟨o3, x3, y3, a3, w3, c3, p3, s3⟩, ⟨o4, x4, y4, a4, w4, c4, p4, s4⟩, ⟨o5, x5, y5, a5, w5, c5, p5, s5⟩,
    ⟨o6, x6, y6, a6, w6, c6, p6, s6⟩, ⟨o7, x7, y7, a7, w7, c7, p7, s7⟩, d7.symm⟩

include px ps in
/-- All eight offsets, as lists indexed by the offset. -/
private theorem walk_table (hd : 0 < d) (o0 : o 0 = 0) (m0 : a 0 + c 0 = 2) (s0 : s 0 = 1) (x0 : x 0 % 2 = 0) :
    d = 7 ∧ ∀ k, k < 8 → Row (o k) (x k) (y k) (a k) (w k) (c k) (p k) (s k)
      ([0,2,3,0,1,2,3,0].getD k 0) ([2,3,3,0,1,2,3,3].getD k 0) ([2,3,0,1,1,1,2,3].getD k 0)
      ([1,0,0,1,1,0,0,1].getD k 0) ([0,0,1,0,0,1,0,0].getD k 0) ([1,1,1,0,0,1,1,1].getD k 0)
      ([0,0,1,1,1,1,0,0].getD k 0) ([1,1,0,0,0,0,1,1].getD k 0) := by
  obtain ⟨r0, r1, h2, d2⟩ := walk_start o x y a w c p s d F S ps D hd o0 m0 s0 x0
  have w2 := walk_outward o x y a w c p s d F S px D h2 d2
  obtain ⟨r3, r4, r5, r6, r7, d7⟩ := walk_end o x y a w c p s d F S px ps D h2 d2 w2
  obtain ⟨o2, x2, y2, a2, c2, p2, s2⟩ := h2
  refine ⟨d7, fun k hk => ?_⟩
  match k, hk with
  | 0, _ => exact r0
  | 1, _ => exact r1
  | 2, _ => exact ⟨o2, x2, y2, a2, w2, c2, p2.trans w2, s2⟩
  | 3, _ => exact r3
  | 4, _ => exact r4
  | 5, _ => exact r5
  | 6, _ => exact r6
  | 7, _ => exact r7

end Walk

/-- The visit counts and events read from the lists of `walk_table`. -/
private theorem table_events : ∀ k : Fin 8,
    [1,0,0,1,1,0,0,1].getD k.val 0 + [1,1,1,0,0,1,1,1].getD k.val 0 = [2,1,1,1,1,1,1,2].getD k.val 0 ∧
    [1,0,0,1,1,0,0,1].getD k.val 0 + [0,0,1,0,0,1,0,0].getD k.val 0 = [1,0,1,1,1,1,0,1].getD k.val 0 ∧
    ([0,0,1,1,1,1,0,0].getD k.val 0 = 1 ↔ k.val ∈ [2,3,4,5]) ∧
    ([1,1,0,0,0,0,1,1].getD k.val 0 = 1 ↔ k.val ∈ [0,1,6,7]) ∧
    ([0,0,1,0,0,1,0,0].getD k.val 0 = 1 ↔ k.val = 2 ∨ k.val = 5) ∧
    ([0,2,3,0,1,2,3,0].getD k.val 0 < 2 ∧ [2,3,3,0,1,2,3,3].getD k.val 0 < 2 ↔ k.val = 3 ∨ k.val = 4) ∧
    (2 ≤ [0,2,3,0,1,2,3,0].getD k.val 0 ∧ 2 ≤ [2,3,0,1,1,1,2,3].getD k.val 0 ↔ k.val = 1 ∨ k.val = 6) := by decide

/-! ## The schedule -/

/-- A side of weight zero over [u, v) is unused in [u, v). Adapted from the private declaration of this name in OneLevelResidue.lean. -/
private theorem unused_of_weight_zero (u v : Nat) (huv : u < v) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (Nat.le_of_lt huv)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

/-- If a lap uses the north and not the south side of a cell of row zero, the symbol there has the parity of the lap. Copied from
`north_only_parity` in PlateauEighteenLap/CommonClock.lean, which is not imported here. -/
private theorem north_only_parity (t : Nat) (i : Int)
    (hn : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩)
    (hs : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.south⟩) :
    (lapIter t Parity.blank (i,0)).val % 2 = t % 2 := by
  have cn := countAt_mod_two_on_gamma t _ hn
  have cs : countAt t ⟨(i,0),Side.south⟩ % 2 = 0 := axis_bit_off t i hs
  have e := blankVisitTotal_eq_north_add_south t (i,0)
  rw [← countAt_eq, ← countAt_eq] at e
  rw [blank_symbol_val_eq_visitTotal_mod_four t (i,0)]
  omega

/-- An opposite double starts at the origin with value 0. -/
private theorem opposite_value (u v : Nat) (b : Rotor) (p t : Nat) (hd : OppositeDouble u v b p t) :
    oneLevelValue b (lapIter t Parity.blank (0,0)) = 0 := by
  obtain ⟨-, -, -, ⟨rO, dO⟩, -⟩ := hd
  obtain ⟨-, oS, -, oP⟩ := value_table b (lapIter t Parity.blank (0,0))
  have lt := oS.mp rO
  have ev : (lapIter t Parity.blank (0,0)).val % 2 = 0 :=
    congrArg Fin.val (stageH1 Parity.blank blank_blockAligned t (0,0) dO)
  omega

/-- **The schedule from the allocation and the order.** Let v - u be at least 8 and let the outward weight of Y be zero. If m, e, q, i
and j are as in `OneLevelDoubles` and `OneLevelOutwardOrder`, then q is at offset 7 from e, the offsets 0, ..., 7 follow the table of
the header, and i and j are at the offsets 2 and 5. No order of e and q as natural numbers is assumed. -/
theorem one_level_schedule_of_order (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hlen : u + 8 ≤ v) (b : Rotor) (m e q i j : Nat) (ha : OneLevelDoubles u v b m e q)
    (ho : OneLevelOutwardOrder u v b m e q i j)
    (hz : edgeWeight u v ⟨pairCell (otherBlock b),pairSide (otherBlock b)⟩ = 0) :
    OneLevelSchedule u v b e q ∧ i = oneLevelLap u v e 2 ∧ j = oneLevelLap u v e 5 := by
  obtain ⟨-, hE, hQ, -, dbl⟩ := ha
  have oE := opposite_value u v b 0 e hE
  have oQ := opposite_value u v b 1 q hQ
  obtain ⟨he, hev, h0, ⟨-, dE⟩, cE, -⟩ := hE
  obtain ⟨hq, hqv, h1, ⟨-, dQ⟩, cQ, -⟩ := hQ
  obtain ⟨-, -, aij, am, ar, -, -, -, uses⟩ := ho
  obtain ⟨d, d0, dv, rfl⟩ := lap_offset u v e q he hev hq hqv (by omega)
  have win := fun k (hk : k < 8) => lap_range u v e k he hev (by omega)
  have out : ∀ k, k < 8 → ¬ OutwardUse (otherBlock b) (oneLevelLap u v e k) := fun k hk =>
    unused_of_weight_zero u v huv _ hz _ (win k hk).1 (win k hk).2
  have R := fun k (hk : k < 8) => lap_rule b (oneLevelLap u v e k) (out k hk)
  -- up to the offset d the only double of the origin after e is q
  have only : ∀ k, 0 < k → k < 8 → k ≤ d →
      (visitCount (lapIter (oneLevelLap u v e k) Parity.blank) (0,0) = 2 ↔ k = d) := by
    intro k k0 k8 kd
    refine ⟨fun g => ?_, fun g => g ▸ dQ⟩
    rcases (dbl _ (win k k8).1 (win k k8).2).2.2.1.mp g with g | g | g | g
    · exact absurd g (lap_not_after u v e d k _ dv kd am)
    · exact absurd g (lap_not_after u v e d k _ dv kd ar)
    · have := lap_inj u v e k 0 (by omega) (by omega) (g.trans (lap_zero u v e hev).symm)
      omega
    · exact lap_inj u v e k d (by omega) dv g
  have stepAt : ∀ (z : Cell), (∃ n : Int, (n = 0 ∨ n = 1 ∨ n = -1) ∧ z = (n,0)) → ∀ k, k < 7 →
      oneLevelValue b (lapIter (oneLevelLap u v e (k+1)) Parity.blank z) =
        (oneLevelValue b (lapIter (oneLevelLap u v e k) Parity.blank z) +
          visitCount (lapIter (oneLevelLap u v e k) Parity.blank) z) % 4 := by
    rintro z ⟨n, hn, rfl⟩ k hk
    rw [symbol_next u v e hu hv h he hev n hn k (by omega)]
    exact value_visit b _ _ _
  have pairAt : ∀ (c : Rotor) k, k < 7 → k % 2 = 0 →
      ind (oneLevelLap u v e k) 0 ⟨pairCell c,Side.south⟩ = ind (oneLevelLap u v e (k+1)) 0 ⟨pairCell c,Side.south⟩ := by
    intro c k hk k0
    obtain ⟨n, -, hn⟩ := pair_column c
    rw [hn]
    exact ind_congr (south_pair u v e hu hv h he hev h0 n k (by omega) k0)
  have L0 := lap_zero u v e hev
  have m0 : ind (oneLevelLap u v e 0) 0 ⟨(0,0),pairSide b⟩ + ind (oneLevelLap u v e 0) 0 ⟨(0,0),pairSide (otherBlock b)⟩ = 2 := by
    rw [← (R 0 (by omega)).2.1, L0]
    exact dE
  have s0 : ind (oneLevelLap u v e 0) 0 ⟨pairCell (otherBlock b),Side.south⟩ = 1 := by
    rw [L0]
    exact (ind_one_iff e 0 _).mpr cE
  have o0 : oneLevelValue b (lapIter (oneLevelLap u v e 0) Parity.blank (0,0)) = 0 := by
    rw [L0]
    exact oE
  -- At e the lap uses the inward and north sides of X. Its south side is unused, so the symbol there is even.
  have x0 : oneLevelValue b (lapIter (oneLevelLap u v e 0) Parity.blank (pairCell b)) % 2 = 0 := by
    obtain ⟨f, -, fX, -⟩ := R 0 (by omega)
    have ns : ind (oneLevelLap u v e 0) 0 ⟨pairCell b,Side.north⟩ + ind (oneLevelLap u v e 0) 0 ⟨pairCell b,Side.south⟩ =
      visitCount (lapIter (oneLevelLap u v e 0) Parity.blank) (pairCell b) := ind_ns _ 0 _
    have l := ind_le_one (oneLevelLap u v e 0) 0 ⟨pairCell b,Side.north⟩
    unfold LapRule at f
    have hn := (ind_one_iff (oneLevelLap u v e 0) 0 ⟨pairCell b,Side.north⟩).mp (by omega)
    have hs := (ind_zero_iff (oneLevelLap u v e 0) 0 ⟨pairCell b,Side.south⟩).mp (by omega)
    rw [(value_table b _).2.2.2]
    obtain ⟨n, -, e'⟩ := pair_column b
    rw [e'] at hn hs ⊢
    exact (north_only_parity _ n hn hs).trans ((congrArg (· % 2) L0).trans h0)
  obtain ⟨d7, T⟩ := walk_table
    (fun k => oneLevelValue b (lapIter (oneLevelLap u v e k) Parity.blank (0,0)))
    (fun k => oneLevelValue b (lapIter (oneLevelLap u v e k) Parity.blank (pairCell b)))
    (fun k => oneLevelValue b (lapIter (oneLevelLap u v e k) Parity.blank (pairCell (otherBlock b))))
    (fun k => ind (oneLevelLap u v e k) 0 ⟨(0,0),pairSide b⟩)
    (fun k => ind (oneLevelLap u v e k) 0 ⟨pairCell b,pairSide b⟩)
    (fun k => ind (oneLevelLap u v e k) 0 ⟨(0,0),pairSide (otherBlock b)⟩)
    (fun k => ind (oneLevelLap u v e k) 0 ⟨pairCell b,Side.south⟩)
    (fun k => ind (oneLevelLap u v e k) 0 ⟨pairCell (otherBlock b),Side.south⟩) d
    (fun k hk => (R k hk).1)
    (fun k hk => by
      obtain ⟨-, vO, vX, vY⟩ := R k (by omega)
      rw [← vO, ← vX, ← vY]
      exact ⟨stepAt _ ⟨0, Or.inl rfl, rfl⟩ k hk, stepAt _ (pair_column b) k hk, stepAt _ (pair_column (otherBlock b)) k hk⟩)
    (pairAt b) (pairAt (otherBlock b))
    (fun k k0 k8 kd => by
      refine ⟨?_, fun g => ?_⟩
      · show _ + _ = 2 ↔ _
        rw [← (R k k8).2.1]
        exact only k k0 k8 kd
      · subst g
        exact ⟨oQ, (ind_one_iff _ 0 _).mpr cQ⟩)
    d0 o0 m0 s0 x0
  subst d7
  have outward : ∀ k, k < 8 → (OutwardUse b (oneLevelLap u v e k) ↔ k = 2 ∨ k = 5) := by
    intro k hk
    obtain ⟨-, -, -, -, tw, -⟩ := T k hk
    have tw' : ind (oneLevelLap u v e k) 0 ⟨pairCell b,pairSide b⟩ = [0,0,1,0,0,1,0,0].getD k 0 := tw
    refine Iff.trans (ind_one_iff (oneLevelLap u v e k) 0 ⟨pairCell b,pairSide b⟩).symm ?_
    rw [tw']
    exact (table_events ⟨k, hk⟩).2.2.2.2.1
  refine ⟨⟨rfl, fun k hk => ?_⟩, ?_⟩
  · intro t σ X Y
    obtain ⟨to, tx, ty, ta, tw, tc, tp, ts⟩ := T k hk
    obtain ⟨-, vO, vX, vY⟩ := R k hk
    obtain ⟨eO, eX, eP, eS, -, eL, eM⟩ := table_events ⟨k, hk⟩
    obtain ⟨-, oS, oO, -⟩ := value_table b (lapIter (oneLevelLap u v e k) Parity.blank (0,0))
    obtain ⟨-, xS, -, -⟩ := value_table b (lapIter (oneLevelLap u v e k) Parity.blank (pairCell b))
    obtain ⟨-, -, yO, -⟩ := value_table b (lapIter (oneLevelLap u v e k) Parity.blank (pairCell (otherBlock b)))
    refine ⟨(win k hk).1, (win k hk).2, lap_parity u v e k hu hv h0, to, tx, ty, ?_, ?_, vY.trans tc, ?_, ?_, outward k hk,
      out k hk, ?_, ?_⟩
    · exact vO.trans (by rw [ta, tc]; exact eO)
    · exact vX.trans (by rw [ta, tw]; exact eX)
    · refine Iff.trans (ind_one_iff (oneLevelLap u v e k) 0 ⟨pairCell b,Side.south⟩).symm ?_
      rw [tp]
      exact eP
    · refine Iff.trans (ind_one_iff (oneLevelLap u v e k) 0 ⟨pairCell (otherBlock b),Side.south⟩).symm ?_
      rw [ts]
      exact eS
    · refine (loop_iff b _).trans ?_
      rw [oS, xS, to, tx]
      exact eL
    · refine (loop_iff (otherBlock b) _).trans ?_
      rw [oO, yO, to, ty]
      exact eM
  · -- the outward uses at the offsets 2 and 5 lie before q, and i precedes j
    have at2 := ((uses _ (win 2 (by omega)).1 (win 2 (by omega)).2).2.1).mp
      ⟨(outward 2 (by omega)).mpr (Or.inl rfl), (lap_arc u v e 7 2 he hev dv (by omega)).mpr (by omega)⟩
    have at5 := ((uses _ (win 5 (by omega)).1 (win 5 (by omega)).2).2.1).mp
      ⟨(outward 5 (by omega)).mpr (Or.inr rfl), (lap_arc u v e 7 5 he hev dv (by omega)).mpr (by omega)⟩
    have ne : oneLevelLap u v e 2 ≠ oneLevelLap u v e 5 := fun k => by
      have := lap_inj u v e 2 5 (by omega) (by omega) k
      omega
    rcases at2 with g2 | g2 <;> rcases at5 with g5 | g5
    · exact absurd (g2.trans g5.symm) ne
    · exact ⟨g2.symm, g5.symm⟩
    · rw [← g2, ← g5] at aij
      have := (lap_arc u v e 2 5 he hev (by omega) (by omega)).mp aij
      omega
    · exact absurd (g2.trans g5.symm) ne

/-- **The schedule at equality.** Let v - u = 8V + 8 and s = 1. For any laps as in `OneLevelDoubles` and `OneLevelOutwardOrder` the
conclusion of `one_level_schedule_of_order` holds, since v - u is at least 8 and the outward weight of Y is zero. -/
theorem eight_equality_forced_schedule (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q i j : Nat) (ha : OneLevelDoubles u v b m e q)
    (ho : OneLevelOutwardOrder u v b m e q i j) :
    OneLevelSchedule u v b e q ∧ i = oneLevelLap u v e 2 ∧ j = oneLevelLap u v e 5 :=
  one_level_schedule_of_order u v hu hv huv h (by omega) b m e q i j ha ho
    (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1

/-- **Existence of the scheduled laps at equality.** If v - u = 8V + 8 and s = 1, there are a block b and laps m, e, q, i and j with the
allocation, the outward order and the schedule. These are necessary conditions, and it is not shown that such a pair u < v exists. -/
theorem eight_equality_one_schedule (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1) :
    ∃ b : Rotor, ∃ m e q i j : Nat,
      OneLevelDoubles u v b m e q ∧ OneLevelOutwardOrder u v b m e q i j ∧
      OneLevelSchedule u v b e q ∧ i = oneLevelLap u v e 2 ∧ j = oneLevelLap u v e 5 := by
  obtain ⟨b, m, e, q, i, j, ha, ho⟩ := eight_equality_one_outward u v hu hv huv h heq hs
  exact ⟨b, m, e, q, i, j, ha, ho, eight_equality_forced_schedule u v hu hv huv h heq hs b m e q i j ha ho⟩

end TurmiteLean.Highways.PlateauBoundary
