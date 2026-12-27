import TurmiteLean.Highways.PlateauEighteenLap.CommonClock

/-!
# The schedules of the heavy neighbour at separation eighteen

**Conditional scope.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return data. All
statements about the history are necessary conditions on such a hypothetical pair. It is not shown that one exists or that
none does. No periodicity of the history is assumed, and no stage is evaluated.

**Cells and blocks.** b is the rotor of the side of O = (0, 0) of weight 12, A is the block b and B is `otherBlock b`.
X = `pairCell b` is the neighbour on that side, Y = `lightCell b` the other one, and P is the cell two steps from O towards
X. Offsets k refer to `lap18 u p k`, with p the even lap of `CommonClock18`. A₀, A₁, B₀, B₁ are the symbols by block and
parity, and s and d stand for a single and a double visit.

**Results.** `XLayout18` lists, for all 18 offsets, the uses of the outward, south and north sides of X, its double visits,
its marks (double visits from A), the reflected loops through X and through Y, and the active laps, which cross row zero at
a column a with |a| ≥ 3.
* `zero_out_schedule`: with outward weight 0, X starts at A₀ or B₀ and each start has one table (`ZeroOut18`).
* `one_mark_schedule`: with outward weight 4 there is one mark, at offset 0 or 3, and each has one table (`OneMark18`).
* `eighteen_lap_schedules`: one of the two holds, with the same b and p for O, X and Y.

  one mark      0   1   2   3   4   5   6 7   8   9   10  11  12  13  14 15  16  17
  mark at 0     A₀d B₀d A₀s A₁s B₀s B₁s - -   A₀s A₁s B₀s B₁s A₀s A₁s -  -   B₀s B₁s
  mark at 3     A₀s A₁s B₀d A₀d   and then as above

The single visits at 10 and 11 use the outward side, the other single visits the inward side. The crossing at X on offset 3
or 0, respectively, is not a loop, since O is in B there.

**Argument.** At X a visit from A pairs inward with south and outward with north; from B it is the other way round. An
outward use forces a south use, so a single visit from A is inward. If O and X are both in A, the lap is the loop through
X, without an outward use. Together with the inward uses fixed by the common clock, mirror pairing, the symbol steps and the
return to the starting symbol, this determines the table except for a double visit at offset 4 or 12.

These two are excluded at P (`arc_outward_le_three`). On ten cyclically consecutive laps, each with a south use of X or a
loop through Y, P is visited only through its inward side, which is possible only from the two symbols of A. Its progress
through A is at most 2, and the passage from v - 1 to u, where only the rotor of P is known to agree, adds at most 1. So X
has at most three outward uses there, whereas either double visit would give four.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The reflected loop through the origin and its neighbour on the side of the block b. -/
def Loop18 (b : Rotor) (t : Nat) : Prop :=
  if b = .left then WestLoopAt t else EastLoopAt t

/-- The uses and visits of X = `pairCell b`, the loops and the active laps by offsets from p. -/
def XLayout18 (u : Nat) (b : Rotor) (p : Nat)
    (outs souths norths doubles marks loops active : List Nat) : Prop :=
  ∀ k, k < 18 →
    let t := lap18 u p k
    let σ := lapIter t Parity.blank
    let x := pairCell b
    (OnGamma σ ⟨x,pairSide b⟩ ↔ k ∈ outs) ∧
    (OnGamma σ ⟨x,Side.south⟩ ↔ k ∈ souths) ∧
    (OnGamma σ ⟨x,Side.north⟩ ↔ k ∈ norths) ∧
    (visitCount σ x = 2 ↔ k ∈ doubles) ∧
    (blockDouble x b t ↔ k ∈ marks) ∧
    (Loop18 b t ↔ k ∈ loops) ∧
    (Loop18 (otherBlock b) t ↔ k ∈ [6,7,14,15]) ∧
    (ActiveLap t ↔ k ∈ active)

/-- The two schedules without outward use: X starts at the first symbol of A or of B. -/
def ZeroOut18 (u : Nat) (b : Rotor) (p : Nat) : Prop :=
  (GroupVisit (pairCell b) b 0 1 p ∧
    XLayout18 u b p [] [0,1,4,5,12,13] [2,3,8,9,16,17] [] []
      [1,4,5,12,13] [2,3,8,9,10,11,16,17]) ∨
  (GroupVisit (pairCell b) (otherBlock b) 0 1 p ∧
    XLayout18 u b p [] [2,3,8,9,16,17] [0,1,4,5,12,13] [] []
      [2,8,9,16,17] [0,1,4,5,10,11,12,13])

/-- The two schedules with one mark, at offset 0 or at offset 3. -/
def OneMark18 (u : Nat) (b : Rotor) (p : Nat) : Prop :=
  XLayout18 u b p [0,1,10,11] [0,1,2,3,8,9,10,11,12,13] [0,1,4,5,16,17]
    [0,1] [0] [2,8,9,12,13] [4,5,16,17] ∨
  XLayout18 u b p [2,3,10,11] [0,1,2,3,8,9,10,11,12,13] [2,3,4,5,16,17]
    [2,3] [3] [1,8,9,12,13] [4,5,16,17]

/-! ## Residues and sides -/

/-- The symbol relative to the block b: 0, 1 in the block b and 2, 3 in the other block. -/
private def res (b : Rotor) (a : Symbol) : Nat := (a.val + (if b = .left then 0 else 2)) % 4

private theorem res_table : ∀ (b : Rotor) (a : Symbol), res b a < 4 ∧ (rotorOf a = b ↔ res b a < 2) ∧
    (rotorOf a = otherBlock b ↔ 2 ≤ res b a) ∧ res b a % 2 = a.val % 2 := by
  intro b
  cases b <;> decide

private theorem res_add : ∀ (b : Rotor) (a : Symbol) (m : Fin 3),
    res b (a + increment m.val) = (res b a + m.val) % 4 := by
  intro b
  cases b <;> decide

private theorem res_visit (b : Rotor) (a : Symbol) (σ : SymbolField) (x : Cell) :
    res b (a + increment (visitCount σ x)) = (res b a + visitCount σ x) % 4 :=
  res_add b a ⟨_, Nat.lt_succ_of_le (visitCount_le_two _ _)⟩

/-- Symbols with the same rotor have residues in the same half. -/
private theorem res_half (b : Rotor) {a a' : Symbol} (h : rotorOf a = rotorOf a') : res b a < 2 ↔ res b a' < 2 := by
  rw [← (res_table b a).2.1, ← (res_table b a').2.1, h]

private theorem heavy_column (b : Rotor) : ∃ i : Int, (i = 0 ∨ i = 1 ∨ i = -1) ∧ pairCell b = (i,0) := by
  cases b
  · exact ⟨-1, Or.inr (Or.inr rfl), rfl⟩
  · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩

/-- In the block b the south side of X is paired with its inward side. -/
private theorem heavy_same (b : Rotor) :
    (Tile.ofRotor (oddColour (pairCell b)) b).mate Side.south = (pairSide b).opposite := by cases b <;> decide

/-- In the other block the south side of X is paired with its outward side. -/
private theorem heavy_other (b : Rotor) :
    (Tile.ofRotor (oddColour (pairCell b)) (otherBlock b)).mate Side.south = pairSide b := by cases b <;> decide

private theorem light_same (b : Rotor) :
    (Tile.ofRotor (oddColour (lightCell b)) b).mate Side.south = pairSide (otherBlock b) := by cases b <;> decide

private theorem ind_congr {s t : Nat} {p q : LatticeHalfEdge}
    (h : OnGamma (lapIter s Parity.blank) p ↔ OnGamma (lapIter t Parity.blank) q) : ind s 0 p = ind t 0 q := by
  by_cases g : OnGamma (lapIter s Parity.blank) p
  · rw [(ind_one_iff s 0 p).mpr g, (ind_one_iff t 0 q).mpr (h.mp g)]
  · rw [(ind_zero_iff s 0 p).mpr g, (ind_zero_iff t 0 q).mpr fun g' => g (h.mpr g')]

/-- The side paired with s' is used exactly when s' is used. -/
private theorem ind_mate {t : Nat} {x : Cell} {c : Rotor} {s s' : Side} (hr : rotorOf (lapIter t Parity.blank x) = c)
    (hm : (Tile.ofRotor (oddColour x) c).mate s' = s) : ind t 0 ⟨x,s⟩ = ind t 0 ⟨x,s'⟩ := by
  apply ind_congr
  have k := onGamma_mate (lapIter t Parity.blank) x s'
  rw [tiling_apply, hr, hm] at k
  exact k

/-! ## Loops and active laps -/

/-- The loop on the side of c is the case that the origin and `pairCell c` are both in the block c. -/
private theorem loop_iff (c : Rotor) (t : Nat) : Loop18 c t ↔
    rotorOf (lapIter t Parity.blank (0,0)) = c ∧ rotorOf (lapIter t Parity.blank (pairCell c)) = c := by
  have key : ∀ (c r r' : Rotor),
      ((Tile.ofRotor (oddColour (0,0)) r).mate Side.south = pairSide c ∧
        (Tile.ofRotor (oddColour (pairCell c)) r').mate (pairSide c).opposite = Side.south) ↔ r = c ∧ r' = c := by
    intro c r r'
    cases c <;> cases r <;> cases r' <;> decide
  rw [← key c]
  cases c <;> exact Iff.rfl

/-- On a loop the south side of its neighbour is used, and the outward side is not. -/
private theorem loop_sides (c : Rotor) (t : Nat) (h : Loop18 c t) :
    OnGamma (lapIter t Parity.blank) ⟨pairCell c,Side.south⟩ ∧
    ¬ OnGamma (lapIter t Parity.blank) ⟨pairCell c,pairSide c⟩ := by
  cases c
  · have hl : WestLoopAt t := h
    rw [west_loop_ports_iff t hl, west_loop_ports_iff t hl]
    decide
  · have hl : EastLoopAt t := h
    rw [east_loop_ports_iff t hl, east_loop_ports_iff t hl]
    decide

/-- The cell two steps from the origin towards X. -/
private def farCell (b : Rotor) : Cell := if b = .left then (-2,0) else (2,0)

/-- On a loop through Y neither the outward side of X nor any side of P is used. -/
private theorem other_loop_sides (b : Rotor) (t : Nat) (h : Loop18 (otherBlock b) t) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨pairCell b,pairSide b⟩ ∧
    ¬ OnGamma (lapIter t Parity.blank) ⟨farCell b,pairSide b⟩ := by
  cases b
  · have hl : EastLoopAt t := h
    rw [east_loop_ports_iff t hl, east_loop_ports_iff t hl]
    decide
  · have hl : WestLoopAt t := h
    rw [west_loop_ports_iff t hl, west_loop_ports_iff t hl]
    decide

/-- A lap is active exactly when neither neighbour of the origin uses its south side. -/
private theorem active_iff (b : Rotor) (t : Nat) : ActiveLap t ↔
    ¬ OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩ ∧
    ¬ OnGamma (lapIter t Parity.blank) ⟨lightCell b,Side.south⟩ := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  rw [(active_crossing_classes t a ha ((hc a).mpr (Or.inr rfl))).1]
  have h1 : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩ ↔ (1 : Int) = 0 ∨ 1 = a := hc 1
  have h2 : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩ ↔ (-1 : Int) = 0 ∨ -1 = a := hc (-1)
  cases b
  · show _ ↔ ¬ OnGamma _ ⟨(-1,0),Side.south⟩ ∧ ¬ OnGamma _ ⟨(1,0),Side.south⟩
    rw [h1, h2]; omega
  · show _ ↔ ¬ OnGamma _ ⟨(1,0),Side.south⟩ ∧ ¬ OnGamma _ ⟨(-1,0),Side.south⟩
    rw [h1, h2]; omega

/-! ## One lap at X -/

/-- One lap at X: the residue x, the uses i, r, s and n of the inward, outward, south and north sides and the visit count m.
-/
private def XFacts (x i r s n m : Nat) : Prop :=
  x < 4 ∧ i ≤ 1 ∧ r ≤ 1 ∧ m = i + r ∧ s + n = m ∧ (x < 2 → s = i) ∧ (2 ≤ x → s = r) ∧ r ≤ s ∧ (m = 2 → x % 2 = 0)

private theorem outward_south (b : Rotor) (t : Nat) (h : OnGamma (lapIter t Parity.blank) ⟨pairCell b,pairSide b⟩) :
    OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩ := by
  cases b
  · exact west_outward_forces_south t h
  · exact east_outward_forces_south t h

private theorem x_facts (b : Rotor) (t : Nat) :
    XFacts (res b (lapIter t Parity.blank (pairCell b))) (ind t 0 ⟨pairCell b,(pairSide b).opposite⟩)
      (ind t 0 ⟨pairCell b,pairSide b⟩) (ind t 0 ⟨pairCell b,Side.south⟩) (ind t 0 ⟨pairCell b,Side.north⟩)
      (visitCount (lapIter t Parity.blank) (pairCell b)) := by
  obtain ⟨x4, xS, xO, xP⟩ := res_table b (lapIter t Parity.blank (pairCell b))
  have e1 : ind t 0 ⟨pairCell b,pairSide b⟩ + ind t 0 ⟨pairCell b,(pairSide b).opposite⟩ =
    visitCount (lapIter t Parity.blank) (pairCell b) := ind_opp t 0 _ _
  have e2 : ind t 0 ⟨pairCell b,Side.south⟩ + ind t 0 ⟨pairCell b,Side.north⟩ =
    visitCount (lapIter t Parity.blank) (pairCell b) := ind_opp t 0 _ Side.south
  have l1 := ind_le_one t 0 ⟨pairCell b,(pairSide b).opposite⟩
  have l2 := ind_le_one t 0 ⟨pairCell b,pairSide b⟩
  refine ⟨x4, l1, l2, by omega, e2, fun h => (ind_mate (xS.mpr h) (heavy_same b)).symm,
    fun h => (ind_mate (xO.mpr h) (heavy_other b)).symm, ?_, fun h => ?_⟩
  · by_cases g : OnGamma (lapIter t Parity.blank) ⟨pairCell b,pairSide b⟩
    · rw [(ind_one_iff t 0 _).mpr (outward_south b t g)]
      exact l2
    · rw [(ind_zero_iff t 0 _).mpr g]
      exact Nat.zero_le _
  · rw [xP]
    exact congrArg Fin.val (stageH1 Parity.blank blank_blockAligned t (pairCell b) h)

/-! ## One lap at P -/

private theorem far_edge (b : Rotor) :
    cross ⟨pairCell b, pairSide b⟩ = ⟨farCell b, (pairSide b).opposite⟩ := by cases b <;> rfl

/-- In the other block the north side of P is paired with its outward side. -/
private theorem far_other (b : Rotor) :
    (Tile.ofRotor (oddColour (farCell b)) (otherBlock b)).mate Side.north = pairSide b := by cases b <;> decide

/-- P has no south use, and if X uses south then the outward side of P is not used. -/
private theorem far_sides (b : Rotor) (t : Nat) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨farCell b,Side.south⟩ ∧
    (OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩ →
      ¬ OnGamma (lapIter t Parity.blank) ⟨farCell b,pairSide b⟩) := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  cases b
  · refine ⟨fun g => ?_, fun g g' => ?_⟩
    · have := (hc (-2)).mp g
      omega
    · have e : a = -1 := by have := (hc (-1)).mp g; omega
      have k := (signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc (-2) (by decide) (by decide)).1 g'
      have := (corner_test_same_sign a (-2) (Or.inr (by omega)) (by omega)).1.mp k
      omega
  · refine ⟨fun g => ?_, fun g g' => ?_⟩
    · have := (hc 2).mp g
      omega
    · have e : a = 1 := by have := (hc 1).mp g; omega
      have k := (signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc 2 (by decide) (by decide)).2 g'
      have := (corner_test_same_sign a 2 (Or.inl (by omega)) (by omega)).2.mp k
      omega

/-- If X uses south or Y has a loop, P advances by the outward use of X, and only from the block b. -/
private theorem far_step (b : Rotor) (t : Nat)
    (h : OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩ ∨ Loop18 (otherBlock b) t) :
    res b (lapIter (t+1) Parity.blank (farCell b)) =
      (res b (lapIter t Parity.blank (farCell b)) + ind t 0 ⟨pairCell b,pairSide b⟩) % 4 ∧
    (ind t 0 ⟨pairCell b,pairSide b⟩ = 1 → res b (lapIter t Parity.blank (farCell b)) < 2) := by
  have out : ind t 0 ⟨farCell b,pairSide b⟩ = 0 :=
    (ind_zero_iff t 0 _).mpr (h.elim (far_sides b t).2 fun l => (other_loop_sides b t l).2)
  have south : ind t 0 ⟨farCell b,Side.south⟩ = 0 := (ind_zero_iff t 0 _).mpr (far_sides b t).1
  have e1 : ind t 0 ⟨farCell b,pairSide b⟩ + ind t 0 ⟨farCell b,(pairSide b).opposite⟩ =
    visitCount (lapIter t Parity.blank) (farCell b) := ind_opp t 0 _ _
  have e2 : ind t 0 ⟨farCell b,Side.south⟩ + ind t 0 ⟨farCell b,Side.north⟩ =
    visitCount (lapIter t Parity.blank) (farCell b) := ind_opp t 0 _ Side.south
  have ec : ind t 0 ⟨farCell b,(pairSide b).opposite⟩ = ind t 0 ⟨pairCell b,pairSide b⟩ := by
    rw [← far_edge]
    exact ind_congr (onGamma_cross _ _)
  have em : visitCount (lapIter t Parity.blank) (farCell b) = ind t 0 ⟨pairCell b,pairSide b⟩ := by omega
  refine ⟨?_, fun hr => Nat.lt_of_not_le fun hq => ?_⟩
  · have k := (congrArg (res b) (symbol_step t 0 (farCell b))).trans (res_visit b _ _ _)
    rw [← em]
    exact k
  · have := ind_mate ((res_table b _).2.2.1.mpr hq) (far_other b)
    omega

/-! ## The arc bound -/

/-- The progress through the block b: 0, 1 at its two symbols and 2 in the other block. -/
private def progress (q : Nat) : Nat := if q < 2 then q else 2

private theorem progress_le (q : Nat) : progress q ≤ 2 := by
  unfold progress; split <;> omega

private theorem progress_step {q q' r : Nat} (hq : q < 4) (h : q' = (q + r) % 4) (l : r ≤ 1) (h2 : r = 1 → q < 2) :
    progress q + r ≤ progress q' := by
  unfold progress; split <;> split <;> omega

private theorem progress_join {q q' : Nat} (h : q < 2 ↔ q' < 2) : progress q ≤ progress q' + 1 := by
  unfold progress; split <;> split <;> omega

/-- One cyclic step at P. The quotient (p - u + k) / 18 counts the passages from v - 1 to u. -/
private theorem arc_step (u v p : Nat) (h18 : v = u + 18) (h : BlankReturnDataEq u v) (b : Rotor) (k : Nat)
    (hk : OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨pairCell b,Side.south⟩ ∨ Loop18 (otherBlock b) (lap18 u p k)) :
    progress (res b (lapIter (lap18 u p k) Parity.blank (farCell b))) + ind (lap18 u p k) 0 ⟨pairCell b,pairSide b⟩ +
        (p - u + k) / 18 ≤
      progress (res b (lapIter (lap18 u p (k+1)) Parity.blank (farCell b))) + (p - u + (k+1)) / 18 := by
  obtain ⟨s1, s2⟩ := far_step b _ hk
  have st := progress_step (res_table b _).1 s1 (ind_le_one _ 0 _) s2
  rw [lap18_succ u v p k h18]
  split
  · next e =>
    rw [e] at st
    have j := progress_join (res_half b (h.2.1 (farCell b)))
    have w : (p - u + (k+1)) / 18 = (p - u + k) / 18 + 1 := by
      clear st j s1 s2 hk
      unfold lap18 at e
      omega
    omega
  · have w : (p - u + k) / 18 ≤ (p - u + (k+1)) / 18 := Nat.div_le_div_right (by omega)
    omega

/-- The sum of the first n values of f. -/
private def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total f n + f n

/-- **The arc bound.** On ten cyclically consecutive laps, each with a south use of X or a loop through Y, X uses its outward
side at most three times. -/
private theorem arc_outward_le_three (u v p : Nat) (h18 : v = u + 18) (h : BlankReturnDataEq u v) (b : Rotor) (c : Nat)
    (hk : ∀ j, j < 10 → OnGamma (lapIter (lap18 u p (c+j)) Parity.blank) ⟨pairCell b,Side.south⟩ ∨
      Loop18 (otherBlock b) (lap18 u p (c+j))) :
    total (fun j => ind (lap18 u p (c+j)) 0 ⟨pairCell b,pairSide b⟩) 10 ≤ 3 := by
  have run : ∀ n, n ≤ 10 →
      progress (res b (lapIter (lap18 u p c) Parity.blank (farCell b))) +
        total (fun j => ind (lap18 u p (c+j)) 0 ⟨pairCell b,pairSide b⟩) n + (p - u + c) / 18 ≤
      progress (res b (lapIter (lap18 u p (c+n)) Parity.blank (farCell b))) + (p - u + (c+n)) / 18 := by
    intro n
    induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih =>
      intro hn
      have i1 := ih (by omega)
      have i2 := arc_step u v p h18 h b (c+n) (hk n (by omega))
      rw [Nat.add_assoc c n 1] at i2
      show _ + (total _ n + ind (lap18 u p (c+n)) 0 ⟨pairCell b,pairSide b⟩) + _ ≤ _
      omega
  have r := run 10 (Nat.le_refl _)
  have l := progress_le (res b (lapIter (lap18 u p (c+10)) Parity.blank (farCell b)))
  omega

/-! ## The abstract transitions at X -/

/-- The numerical data at X by offsets: the residue x, the uses i, r, s and n of the inward, outward, south and north sides
and the visit count m. The inward uses are those of the common clock. A visit from A while O is in A is a loop. -/
private structure Sched (x i r s n m : Nat → Nat) : Prop where
  facts : ∀ k, XFacts (x k) (i k) (r k) (s k) (n k) (m k)
  step : ∀ k, x (k+1) = (x k + m k) % 4
  pair : ∀ k, k % 2 = 0 → s k = s (k+1)
  join : x 18 = x 0
  inward : ∀ k, k ∈ [0,1,2,3,4,5,8,9,12,13,16,17] → i k = 1
  noInward : ∀ k, k ∈ [6,7,10,11,14,15] → i k = 0
  loopX : ∀ k, k ∈ [1,2,4,5,8,9,12,13,16,17] → x k < 2 → r k = 0
  loopY : ∀ k, k ∈ [6,7,14,15] → r k = 0

/-- The entries of a list as a function of the offset. -/
private def entry (l : List Nat) (k : Nat) : Nat := l.getD k 0

/-- A statement about all offsets from its 18 instances. -/
private theorem all_offsets {Q : Nat → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) (h4 : Q 4) (h5 : Q 5) (h6 : Q 6)
    (h7 : Q 7) (h8 : Q 8) (h9 : Q 9) (h10 : Q 10) (h11 : Q 11) (h12 : Q 12) (h13 : Q 13) (h14 : Q 14) (h15 : Q 15)
    (h16 : Q 16) (h17 : Q 17) : ∀ k, k < 18 → Q k := by
  intro k hk
  have c : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨
    k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

section Transitions
variable {x i r s n m : Nat → Nat} (H : Sched x i r s n m)
include H

/-- Without an outward use X advances by the inward use. -/
private theorem advance_in (k : Nat) (hr : r k = 0) (hi : k ∈ [0,1,2,3,4,5,8,9,12,13,16,17]) :
    x (k+1) = (x k + 1) % 4 := by
  have f := H.facts k; have e := H.step k; have := H.inward k hi
  unfold XFacts at f
  omega

private theorem advance_none (k : Nat) (hr : r k = 0) (hi : k ∈ [6,7,10,11,14,15]) : x (k+1) = x k := by
  have f := H.facts k; have e := H.step k; have := H.noInward k hi
  unfold XFacts at f
  omega

/-- With both horizontal uses X advances by two, from an even residue. -/
private theorem advance_two (k : Nat) (hr : r k = 1) (hi : k ∈ [0,1,2,3,4,5,8,9,12,13,16,17]) :
    x (k+1) = (x k + 2) % 4 ∧ x k % 2 = 0 := by
  have f := H.facts k; have e := H.step k; have := H.inward k hi
  unfold XFacts at f
  omega

/-- An outward use alone is a visit from B. -/
private theorem advance_out (k : Nat) (hr : r k = 1) (hi : k ∈ [6,7,10,11,14,15]) :
    x (k+1) = (x k + 1) % 4 ∧ 2 ≤ x k := by
  have f := H.facts k; have e := H.step k; have := H.noInward k hi
  unfold XFacts at f
  omega

private theorem south_low (k : Nat) (hx : x k < 2) (hi : k ∈ [0,1,2,3,4,5,8,9,12,13,16,17]) : s k = 1 :=
  ((H.facts k).2.2.2.2.2.1 hx).trans (H.inward k hi)

private theorem south_high (k : Nat) (hx : 2 ≤ x k) : s k = r k := (H.facts k).2.2.2.2.2.2.1 hx

private theorem r_cases (k : Nat) : r k = 0 ∨ r k = 1 := by
  have := (H.facts k).2.2.1
  omega

/-- **No outward use.** The first pair fixes the parity of the start, and the inward uses determine the rest. -/
private theorem zero_values (hr : ∀ k, k < 18 → r k = 0) :
    (∀ k, k < 18 → x k = entry [0,1,2,3,0,1,2,2,2,3,0,0,0,1,2,2,2,3] k ∧ r k = entry [] k) ∨
    (∀ k, k < 18 → x k = entry [2,3,0,1,2,3,0,0,0,1,2,2,2,3,0,0,0,1] k ∧ r k = entry [] k) := by
  have x1 : x 1 = _ := advance_in H 0 (hr 0 (by decide)) (by decide)
  have x2 : x 2 = _ := advance_in H 1 (hr 1 (by decide)) (by decide)
  have x3 : x 3 = _ := advance_in H 2 (hr 2 (by decide)) (by decide)
  have x4 : x 4 = _ := advance_in H 3 (hr 3 (by decide)) (by decide)
  have x5 : x 5 = _ := advance_in H 4 (hr 4 (by decide)) (by decide)
  have x6 : x 6 = _ := advance_in H 5 (hr 5 (by decide)) (by decide)
  have x7 : x 7 = _ := advance_none H 6 (hr 6 (by decide)) (by decide)
  have x8 : x 8 = _ := advance_none H 7 (hr 7 (by decide)) (by decide)
  have x9 : x 9 = _ := advance_in H 8 (hr 8 (by decide)) (by decide)
  have x10 : x 10 = _ := advance_in H 9 (hr 9 (by decide)) (by decide)
  have x11 : x 11 = _ := advance_none H 10 (hr 10 (by decide)) (by decide)
  have x12 : x 12 = _ := advance_none H 11 (hr 11 (by decide)) (by decide)
  have x13 : x 13 = _ := advance_in H 12 (hr 12 (by decide)) (by decide)
  have x14 : x 14 = _ := advance_in H 13 (hr 13 (by decide)) (by decide)
  have x15 : x 15 = _ := advance_none H 14 (hr 14 (by decide)) (by decide)
  have x16 : x 16 = _ := advance_none H 15 (hr 15 (by decide)) (by decide)
  have x17 : x 17 = _ := advance_in H 16 (hr 16 (by decide)) (by decide)
  have start : x 0 = 0 ∨ x 0 = 2 := by
    have f0 := H.facts 0; have f1 := H.facts 1; have p : s 0 = s 1 := H.pair 0 rfl
    have i0 := H.inward 0 (by decide); have i1 := H.inward 1 (by decide)
    have r0 := hr 0 (by decide); have r1 := hr 1 (by decide)
    unfold XFacts at f0 f1
    clear x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
    omega
  rcases start with x0 | x0
  · refine Or.inl fun k hk => ⟨?_, hr k hk⟩
    rw [x0] at x1; rw [x1] at x2; rw [x2] at x3; rw [x3] at x4; rw [x4] at x5; rw [x5] at x6; rw [x6] at x7; rw [x7] at x8
    rw [x8] at x9; rw [x9] at x10; rw [x10] at x11; rw [x11] at x12; rw [x12] at x13; rw [x13] at x14; rw [x14] at x15
    rw [x15] at x16; rw [x16] at x17
    exact all_offsets (Q := fun k => x k = entry [0,1,2,3,0,1,2,2,2,3,0,0,0,1,2,2,2,3] k)
      x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 k hk
  · refine Or.inr fun k hk => ⟨?_, hr k hk⟩
    rw [x0] at x1; rw [x1] at x2; rw [x2] at x3; rw [x3] at x4; rw [x4] at x5; rw [x5] at x6; rw [x6] at x7; rw [x7] at x8
    rw [x8] at x9; rw [x9] at x10; rw [x10] at x11; rw [x11] at x12; rw [x12] at x13; rw [x13] at x14; rw [x14] at x15
    rw [x15] at x16; rw [x16] at x17
    exact all_offsets (Q := fun k => x k = entry [2,3,0,1,2,3,0,0,0,1,2,2,2,3,0,0,0,1] k)
      x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 k hk

/-- **The mark at offset 0.** -/
private theorem mark_zero (hx : x 0 < 2) (hr : r 0 = 1) :
    (x 0 = 0 ∧ x 1 = 2 ∧ x 2 = 0 ∧ x 3 = 1 ∧ x 4 = 2) ∧ (r 1 = 1 ∧ r 2 = 0 ∧ r 3 = 0) ∧
      s 0 = 1 ∧ s 1 = 1 ∧ s 2 = 1 ∧ s 3 = 1 := by
  obtain ⟨x1, e⟩ : x 1 = _ ∧ _ := advance_two H 0 hr (by decide)
  have x0 : x 0 = 0 := by omega
  rw [x0] at x1
  have s0 := south_low H 0 hx (by decide)
  have s1 : s 1 = 1 := (H.pair 0 rfl).symm.trans s0
  have r1 : r 1 = 1 := (south_high H 1 (by omega)).symm.trans s1
  have x2 : x 2 = _ := (advance_two H 1 r1 (by decide)).1
  rw [x1] at x2
  have r2 := H.loopX 2 (by decide) (by omega)
  have s2 := south_low H 2 (by omega) (by decide)
  have x3 : x 3 = _ := advance_in H 2 r2 (by decide)
  rw [x2] at x3
  have r3 : r 3 = 0 := (r_cases H 3).resolve_right fun k => by
    have := (advance_two H 3 k (by decide)).2
    omega
  have s3 := south_low H 3 (by omega) (by decide)
  have x4 : x 4 = _ := advance_in H 3 r3 (by decide)
  rw [x3] at x4
  exact ⟨⟨x0, x1, x2, x3, x4⟩, ⟨r1, r2, r3⟩, s0, s1, s2, s3⟩

/-- **The mark at offset 3.** The laps before it are determined backwards. -/
private theorem mark_three (hx : x 3 < 2) (hr : r 3 = 1) :
    (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 2 ∧ x 3 = 0 ∧ x 4 = 2) ∧ (r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 1) ∧
      s 0 = 1 ∧ s 1 = 1 ∧ s 2 = 1 ∧ s 3 = 1 := by
  obtain ⟨x4, e⟩ : x 4 = _ ∧ _ := advance_two H 3 hr (by decide)
  have x3 : x 3 = 0 := by omega
  rw [x3] at x4
  have s3 := south_low H 3 hx (by decide)
  have s2 : s 2 = 1 := (H.pair 2 rfl).trans s3
  have x2h : 2 ≤ x 2 := Nat.le_of_not_lt fun k => by
    have a : x 3 = _ := advance_in H 2 (H.loopX 2 (by decide) k) (by decide)
    omega
  have r2 : r 2 = 1 := (south_high H 2 x2h).symm.trans s2
  have x2 : x 2 = 2 := by
    have := (advance_two H 2 r2 (by decide)).2
    have := (H.facts 2).1
    omega
  have x1 : x 1 = 1 ∧ r 1 = 0 := by
    have l := (H.facts 1).1
    rcases r_cases H 1 with k | k
    · have a : x 2 = _ := advance_in H 1 k (by decide)
      omega
    · have a : x 2 = _ ∧ _ := advance_two H 1 k (by decide)
      have := H.loopX 1 (by decide)
      omega
  have s1 := south_low H 1 (by omega) (by decide)
  have s0 : s 0 = 1 := (H.pair 0 rfl).trans s1
  have x0 : x 0 = 0 ∧ r 0 = 0 := by
    have l := (H.facts 0).1
    rcases r_cases H 0 with k | k
    · have a : x 1 = _ := advance_in H 0 k (by decide)
      omega
    · have a : x 1 = _ ∧ _ := advance_two H 0 k (by decide)
      omega
  exact ⟨⟨x0.1, x1.1, x2, x3, x4⟩, ⟨x0.2, x1.2, r2⟩, s0, s1, s2, s3⟩

/-- A double visit at 4 forces outward uses at 4 and 9, and offsets 4, 5, 8, 9 use south. -/
private theorem double_four (x4 : x 4 = 2) (r4 : r 4 = 1) :
    s 4 = 1 ∧ s 5 = 1 ∧ s 8 = 1 ∧ s 9 = 1 ∧ r 9 = 1 := by
  have x5 : x 5 = _ := (advance_two H 4 r4 (by decide)).1
  rw [x4] at x5
  have s4 := (south_high H 4 (by omega)).trans r4
  have r5 := H.loopX 5 (by decide) (by omega)
  have x6 : x 6 = _ := advance_in H 5 r5 (by decide)
  have x7 : x 7 = _ := advance_none H 6 (H.loopY 6 (by decide)) (by decide)
  have x8 : x 8 = _ := advance_none H 7 (H.loopY 7 (by decide)) (by decide)
  rw [x5] at x6; rw [x6] at x7; rw [x7] at x8
  have r8 := H.loopX 8 (by decide) (by omega)
  have s8 := south_low H 8 (by omega) (by decide)
  have x9 : x 9 = _ := advance_in H 8 r8 (by decide)
  rw [x8] at x9
  have s9 : s 9 = 1 := (H.pair 8 rfl).symm.trans s8
  exact ⟨s4, (H.pair 4 rfl).symm.trans s4, s8, s9, (south_high H 9 (by omega)).symm.trans s9⟩

/-- Single visits at 4 and 5 lead to B₀ at offset 10. -/
private theorem single_four (x4 : x 4 = 2) (r4 : r 4 = 0) :
    (x 5 = 3 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0 ∧ x 9 = 1 ∧ x 10 = 2) ∧ r 5 = 0 ∧ r 8 = 0 ∧ r 9 = 0 := by
  have x5 : x 5 = _ := advance_in H 4 r4 (by decide)
  rw [x4] at x5
  have s5 : s 5 = 0 := (H.pair 4 rfl).symm.trans ((south_high H 4 (by omega)).trans r4)
  have r5 : r 5 = 0 := (south_high H 5 (by omega)).symm.trans s5
  have x6 : x 6 = _ := advance_in H 5 r5 (by decide)
  have x7 : x 7 = _ := advance_none H 6 (H.loopY 6 (by decide)) (by decide)
  have x8 : x 8 = _ := advance_none H 7 (H.loopY 7 (by decide)) (by decide)
  rw [x5] at x6; rw [x6] at x7; rw [x7] at x8
  have r8 := H.loopX 8 (by decide) (by omega)
  have x9 : x 9 = _ := advance_in H 8 r8 (by decide)
  rw [x8] at x9
  have r9 := H.loopX 9 (by decide) (by omega)
  have x10 : x 10 = _ := advance_in H 9 r9 (by decide)
  rw [x9] at x10
  exact ⟨⟨x5, x6, x7, x8, x9, x10⟩, r5, r8, r9⟩

/-- If 10 has no outward use, the return to A₀ forces double visits at 12 and 17, with south uses at 12, 13, 16 and 17. -/
private theorem missed_ten (x0 : x 0 = 0) (x10 : x 10 = 2) (r10 : r 10 = 0) :
    s 12 = 1 ∧ s 13 = 1 ∧ s 16 = 1 ∧ s 17 = 1 ∧ r 12 = 1 ∧ r 17 = 1 := by
  have x11 : x 11 = _ := advance_none H 10 r10 (by decide)
  rw [x10] at x11
  have s11 : s 11 = 0 := (H.pair 10 rfl).symm.trans ((south_high H 10 (by omega)).trans r10)
  have x12 : x 12 = _ := advance_none H 11 ((south_high H 11 (by omega)).symm.trans s11) (by decide)
  rw [x11] at x12
  have s12 := south_high H 12 (by omega)
  have s13 : s 12 = s 13 := H.pair 12 rfl
  rcases r_cases H 12 with r12 | r12
  · exfalso
    have x13 : x 13 = _ := advance_in H 12 r12 (by decide)
    rw [x12] at x13
    have r13 : r 13 = 0 := (south_high H 13 (by omega)).symm.trans (s13.symm.trans (s12.trans r12))
    have x14 : x 14 = _ := advance_in H 13 r13 (by decide)
    have x15 : x 15 = _ := advance_none H 14 (H.loopY 14 (by decide)) (by decide)
    have x16 : x 16 = _ := advance_none H 15 (H.loopY 15 (by decide)) (by decide)
    rw [x13] at x14; rw [x14] at x15; rw [x15] at x16
    have x17 : x 17 = _ := advance_in H 16 (H.loopX 16 (by decide) (by omega)) (by decide)
    rw [x16] at x17
    have x18 : x 18 = _ := advance_in H 17 (H.loopX 17 (by decide) (by omega)) (by decide)
    have := H.join
    omega
  · have x13 : x 13 = _ := (advance_two H 12 r12 (by decide)).1
    rw [x12] at x13
    have x14 : x 14 = _ := advance_in H 13 (H.loopX 13 (by decide) (by omega)) (by decide)
    have x15 : x 15 = _ := advance_none H 14 (H.loopY 14 (by decide)) (by decide)
    have x16 : x 16 = _ := advance_none H 15 (H.loopY 15 (by decide)) (by decide)
    rw [x13] at x14; rw [x14] at x15; rw [x15] at x16
    have s16 := south_low H 16 (by omega) (by decide)
    have x17 : x 17 = _ := advance_in H 16 (H.loopX 16 (by decide) (by omega)) (by decide)
    rw [x16] at x17
    have s17 : s 17 = 1 := (H.pair 16 rfl).symm.trans s16
    exact ⟨s12.trans r12, s13.symm.trans (s12.trans r12), s16, s17, r12, (south_high H 17 (by omega)).symm.trans s17⟩

/-- Outward single visits at 10 and 11 determine the remaining offsets, by the return to A₀. -/
private theorem used_ten (x0 : x 0 = 0) (x10 : x 10 = 2) (r10 : r 10 = 1) :
    (x 11 = 3 ∧ x 12 = 0 ∧ x 13 = 1 ∧ x 14 = 2 ∧ x 15 = 2 ∧ x 16 = 2 ∧ x 17 = 3) ∧
    r 11 = 1 ∧ r 12 = 0 ∧ r 13 = 0 ∧ r 16 = 0 ∧ r 17 = 0 := by
  have x11 : x 11 = _ := (advance_out H 10 r10 (by decide)).1
  rw [x10] at x11
  have s11 : s 11 = 1 := (H.pair 10 rfl).symm.trans ((south_high H 10 (by omega)).trans r10)
  have r11 : r 11 = 1 := (south_high H 11 (by omega)).symm.trans s11
  have x12 : x 12 = _ := (advance_out H 11 r11 (by decide)).1
  rw [x11] at x12
  have r12 := H.loopX 12 (by decide) (by omega)
  have x13 : x 13 = _ := advance_in H 12 r12 (by decide)
  rw [x12] at x13
  have r13 := H.loopX 13 (by decide) (by omega)
  have x14 : x 14 = _ := advance_in H 13 r13 (by decide)
  have x15 : x 15 = _ := advance_none H 14 (H.loopY 14 (by decide)) (by decide)
  have x16 : x 16 = _ := advance_none H 15 (H.loopY 15 (by decide)) (by decide)
  rw [x13] at x14; rw [x14] at x15; rw [x15] at x16
  have r16 : r 16 = 0 := (r_cases H 16).resolve_right fun k => by
    have x17 : x 17 = _ := (advance_two H 16 k (by decide)).1
    rw [x16] at x17
    have x18 : x 18 = _ := advance_in H 17 (H.loopX 17 (by decide) (by omega)) (by decide)
    have := H.join
    omega
  have x17 : x 17 = _ := advance_in H 16 r16 (by decide)
  rw [x16] at x17
  have s17 : s 17 = 0 := (H.pair 16 rfl).symm.trans ((south_high H 16 (by omega)).trans r16)
  exact ⟨⟨x11, x12, x13, x14, x15, x16, x17⟩, r11, r12, r13, r16, (south_high H 17 (by omega)).symm.trans s17⟩

/-- **One mark.** If the arcs from 0 and from 12 satisfy the arc bound, a mark at 0 or 3 determines everything. -/
private theorem one_values
    (arc0 : s 0 = 1 → s 1 = 1 → s 2 = 1 → s 3 = 1 → s 4 = 1 → s 5 = 1 → s 8 = 1 → s 9 = 1 →
      r 0 + r 1 + r 2 + r 3 + r 4 + r 9 ≤ 3)
    (arc12 : s 0 = 1 → s 1 = 1 → s 2 = 1 → s 3 = 1 → s 12 = 1 → s 13 = 1 → s 16 = 1 → s 17 = 1 →
      r 0 + r 1 + r 2 + r 3 + r 12 + r 17 ≤ 3)
    (mark : (x 0 < 2 ∧ r 0 = 1) ∨ (x 3 < 2 ∧ r 3 = 1)) :
    (∀ k, k < 18 → x k = entry [0,2,0,1,2,3,0,0,0,1,2,3,0,1,2,2,2,3] k ∧
      r k = entry [1,1,0,0,0,0,0,0,0,0,1,1] k) ∨
    (∀ k, k < 18 → x k = entry [0,1,2,0,2,3,0,0,0,1,2,3,0,1,2,2,2,3] k ∧
      r k = entry [0,0,1,1,0,0,0,0,0,0,1,1] k) := by
  have tail : x 0 = 0 → x 4 = 2 → r 0 + r 1 + r 2 + r 3 = 2 → s 0 = 1 → s 1 = 1 → s 2 = 1 → s 3 = 1 →
      r 4 = 0 ∧ r 10 = 1 := by
    intro x0 x4 hr s0 s1 s2 s3
    have r4 : r 4 = 0 := (r_cases H 4).resolve_right fun k => by
      obtain ⟨s4, s5, s8, s9, r9⟩ := double_four H x4 k
      have := arc0 s0 s1 s2 s3 s4 s5 s8 s9
      omega
    refine ⟨r4, (r_cases H 10).resolve_left fun k => ?_⟩
    obtain ⟨s12, s13, s16, s17, r12, r17⟩ := missed_ten H x0 (single_four H x4 r4).1.2.2.2.2.2 k
    have := arc12 s0 s1 s2 s3 s12 s13 s16 s17
    omega
  rcases mark with ⟨hx, hr⟩ | ⟨hx, hr⟩
  · obtain ⟨⟨x0, x1, x2, x3, x4⟩, ⟨r1, r2, r3⟩, s0, s1, s2, s3⟩ := mark_zero H hx hr
    obtain ⟨r4, r10⟩ := tail x0 x4 (by omega) s0 s1 s2 s3
    obtain ⟨⟨x5, x6, x7, x8, x9, x10⟩, r5, r8, r9⟩ := single_four H x4 r4
    obtain ⟨⟨x11, x12, x13, x14, x15, x16, x17⟩, r11, r12, r13, r16, r17⟩ := used_ten H x0 x10 r10
    exact Or.inl (all_offsets ⟨x0, hr⟩ ⟨x1, r1⟩ ⟨x2, r2⟩ ⟨x3, r3⟩ ⟨x4, r4⟩ ⟨x5, r5⟩ ⟨x6, H.loopY 6 (by decide)⟩
      ⟨x7, H.loopY 7 (by decide)⟩ ⟨x8, r8⟩ ⟨x9, r9⟩ ⟨x10, r10⟩ ⟨x11, r11⟩ ⟨x12, r12⟩ ⟨x13, r13⟩
      ⟨x14, H.loopY 14 (by decide)⟩ ⟨x15, H.loopY 15 (by decide)⟩ ⟨x16, r16⟩ ⟨x17, r17⟩)
  · obtain ⟨⟨x0, x1, x2, x3, x4⟩, ⟨r0, r1, r2⟩, s0, s1, s2, s3⟩ := mark_three H hx hr
    obtain ⟨r4, r10⟩ := tail x0 x4 (by omega) s0 s1 s2 s3
    obtain ⟨⟨x5, x6, x7, x8, x9, x10⟩, r5, r8, r9⟩ := single_four H x4 r4
    obtain ⟨⟨x11, x12, x13, x14, x15, x16, x17⟩, r11, r12, r13, r16, r17⟩ := used_ten H x0 x10 r10
    exact Or.inr (all_offsets ⟨x0, r0⟩ ⟨x1, r1⟩ ⟨x2, r2⟩ ⟨x3, hr⟩ ⟨x4, r4⟩ ⟨x5, r5⟩ ⟨x6, H.loopY 6 (by decide)⟩
      ⟨x7, H.loopY 7 (by decide)⟩ ⟨x8, r8⟩ ⟨x9, r9⟩ ⟨x10, r10⟩ ⟨x11, r11⟩ ⟨x12, r12⟩ ⟨x13, r13⟩
      ⟨x14, H.loopY 14 (by decide)⟩ ⟨x15, H.loopY 15 (by decide)⟩ ⟨x16, r16⟩ ⟨x17, r17⟩)

end Transitions

/-! ## The data at X from the common clock -/

/-- The residue of X at the lap t. -/
private noncomputable def resX (b : Rotor) (t : Nat) : Nat := res b (lapIter t Parity.blank (pairCell b))

/-- The use of the side s of X at the lap t. -/
private noncomputable def useX (b : Rotor) (s : Side) (t : Nat) : Nat := ind t 0 ⟨pairCell b,s⟩

/-- The loop through Y occurs exactly at the four south uses of Y. -/
private theorem other_loop_list {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) (k : Nat) (hk : k < 18) :
    Loop18 (otherBlock b) (lap18 u p k) ↔ k ∈ [6,7,14,15] := by
  obtain ⟨cO, -, -, -, -, cOut, -, -, cS⟩ := hc.2.2.2 k hk
  refine ⟨fun h => cS.mp (loop_sides _ _ h).1, fun h => (loop_iff _ _).mpr ⟨cO.mpr ?_, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    omega
  · have t := res_table b (lapIter (lap18 u p k) Parity.blank (lightCell b))
    refine t.2.2.1.mpr (Nat.le_of_not_lt fun hy => cOut ?_)
    exact (ind_one_iff _ 0 _).mp ((ind_mate (t.2.1.mpr hy) (light_same b)).trans ((ind_one_iff _ 0 _).mpr (cS.mpr h)))

/-- The loop through X occurs exactly when O and X are both in the block b. -/
private theorem same_loop_list {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) (k : Nat) (hk : k < 18) :
    Loop18 b (lap18 u p k) ↔ k ∉ [0,3,6,7,10,11,14,15] ∧ resX b (lap18 u p k) < 2 := by
  rw [loop_iff, ← (hc.2.2.2 k hk).1]
  obtain ⟨-, tS, tO, -⟩ := res_table b (lapIter (lap18 u p k) Parity.blank (0,0))
  have tX := (res_table b (lapIter (lap18 u p k) Parity.blank (pairCell b))).2.1
  refine and_congr ?_ tX
  show _ ↔ ¬ rotorOf (lapIter (lap18 u p k) Parity.blank (0,0)) = otherBlock b
  rw [tS, tO]
  omega

private theorem lap18_period (u p k : Nat) : lap18 u p (18 + k) = lap18 u p k := by
  unfold lap18; omega

/-- The numerical data at X satisfy the abstract conditions. -/
private theorem sched (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hc : CommonClock18 u v b p) :
    Sched (fun k => resX b (lap18 u p k)) (fun k => useX b (pairSide b).opposite (lap18 u p k))
      (fun k => useX b (pairSide b) (lap18 u p k)) (fun k => useX b .south (lap18 u p k))
      (fun k => useX b .north (lap18 u p k))
      (fun k => visitCount (lapIter (lap18 u p k) Parity.blank) (pairCell b)) where
  facts k := x_facts b (lap18 u p k)
  step k := by
    obtain ⟨i, hi, e⟩ := heavy_column b
    show res b (lapIter (lap18 u p (k+1)) Parity.blank (pairCell b)) =
      (res b (lapIter (lap18 u p k) Parity.blank (pairCell b)) + _) % 4
    rw [← res_visit, e, lap18_symbol_step u v p hu hv h18 h i hi k]
  pair k hk := by
    obtain ⟨i, -, e⟩ := heavy_column b
    show ind _ 0 ⟨pairCell b,_⟩ = ind _ 0 ⟨pairCell b,_⟩
    rw [e]
    exact ind_congr (lap18_south_pair u v p h18 h hc.1 hc.2.2.1 k hk i)
  join := congrArg (resX b) (lap18_period u p 0)
  inward k hk := by
    have hk' : k < 18 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    exact (ind_one_iff _ 0 _).mpr ((hc.2.2.2 k hk').2.2.2.1.mpr hk)
  noInward k hk := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    refine (ind_zero_iff _ 0 _).mpr fun g => ?_
    have m := (hc.2.2.2 k (by omega)).2.2.2.1.mp g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    omega
  loopX k hk hx := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    refine (ind_zero_iff _ 0 _).mpr (loop_sides b _ ((same_loop_list hc k (by omega)).mpr ⟨fun m => ?_, hx⟩)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    omega
  loopY k hk := by
    have hk' : k < 18 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    exact (ind_zero_iff _ 0 _).mpr (other_loop_sides b _ ((other_loop_list hc k hk').mpr hk)).1

/-! ## The two arcs -/

section Arcs
variable (u v p : Nat) (h18 : v = u + 18) (h : BlankReturnDataEq u v) (b : Rotor) (hc : CommonClock18 u v b p)
include h18 h hc

/-- The arc of the offsets 0, ..., 9 with loops through Y at 6 and 7. -/
private theorem arc_zero (s0 : useX b .south (lap18 u p 0) = 1) (s1 : useX b .south (lap18 u p 1) = 1)
    (s2 : useX b .south (lap18 u p 2) = 1) (s3 : useX b .south (lap18 u p 3) = 1)
    (s4 : useX b .south (lap18 u p 4) = 1) (s5 : useX b .south (lap18 u p 5) = 1)
    (s8 : useX b .south (lap18 u p 8) = 1) (s9 : useX b .south (lap18 u p 9) = 1) :
    useX b (pairSide b) (lap18 u p 0) + useX b (pairSide b) (lap18 u p 1) + useX b (pairSide b) (lap18 u p 2) +
      useX b (pairSide b) (lap18 u p 3) + useX b (pairSide b) (lap18 u p 4) + useX b (pairSide b) (lap18 u p 9) ≤ 3 := by
  have a := arc_outward_le_three u v p h18 h b 0 (by
    intro j hj
    rw [Nat.zero_add]
    have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ((ind_one_iff _ 0 _).mp s0)
    · exact Or.inl ((ind_one_iff _ 0 _).mp s1)
    · exact Or.inl ((ind_one_iff _ 0 _).mp s2)
    · exact Or.inl ((ind_one_iff _ 0 _).mp s3)
    · exact Or.inl ((ind_one_iff _ 0 _).mp s4)
    · exact Or.inl ((ind_one_iff _ 0 _).mp s5)
    · exact Or.inr ((other_loop_list hc 6 (by decide)).mpr (by decide))
    · exact Or.inr ((other_loop_list hc 7 (by decide)).mpr (by decide))
    · exact Or.inl ((ind_one_iff _ 0 _).mp s8)
    · exact Or.inl ((ind_one_iff _ 0 _).mp s9))
  simp only [total, Nat.zero_add] at a
  unfold useX
  omega

/-- The arc of the offsets 12, ..., 17, 0, ..., 3 with loops through Y at 14 and 15. -/
private theorem arc_twelve (s0 : useX b .south (lap18 u p 0) = 1) (s1 : useX b .south (lap18 u p 1) = 1)
    (s2 : useX b .south (lap18 u p 2) = 1) (s3 : useX b .south (lap18 u p 3) = 1)
    (s12 : useX b .south (lap18 u p 12) = 1) (s13 : useX b .south (lap18 u p 13) = 1)
    (s16 : useX b .south (lap18 u p 16) = 1) (s17 : useX b .south (lap18 u p 17) = 1) :
    useX b (pairSide b) (lap18 u p 0) + useX b (pairSide b) (lap18 u p 1) + useX b (pairSide b) (lap18 u p 2) +
      useX b (pairSide b) (lap18 u p 3) + useX b (pairSide b) (lap18 u p 12) + useX b (pairSide b) (lap18 u p 17) ≤ 3 := by
  have e0 : lap18 u p 18 = lap18 u p 0 := lap18_period u p 0
  have e1 : lap18 u p 19 = lap18 u p 1 := lap18_period u p 1
  have e2 : lap18 u p 20 = lap18 u p 2 := lap18_period u p 2
  have e3 : lap18 u p 21 = lap18 u p 3 := lap18_period u p 3
  have a := arc_outward_le_three u v p h18 h b 12 (by
    intro j hj
    have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd]
    · exact Or.inl ((ind_one_iff _ 0 _).mp s12)
    · exact Or.inl ((ind_one_iff _ 0 _).mp s13)
    · exact Or.inr ((other_loop_list hc 14 (by decide)).mpr (by decide))
    · exact Or.inr ((other_loop_list hc 15 (by decide)).mpr (by decide))
    · exact Or.inl ((ind_one_iff _ 0 _).mp s16)
    · exact Or.inl ((ind_one_iff _ 0 _).mp s17)
    · rw [e0]; exact Or.inl ((ind_one_iff _ 0 _).mp s0)
    · rw [e1]; exact Or.inl ((ind_one_iff _ 0 _).mp s1)
    · rw [e2]; exact Or.inl ((ind_one_iff _ 0 _).mp s2)
    · rw [e3]; exact Or.inl ((ind_one_iff _ 0 _).mp s3))
  simp only [total, Nat.zero_add, Nat.reduceAdd, e0, e1, e2, e3] at a
  unfold useX
  omega

end Arcs

/-! ## From the residues to the layout -/

/-- One row of the layout as a condition on the residue x and the outward use r. The south use is the inward use i from A
and the outward use from B. -/
private def Row (x i r k : Nat) (outs souths norths doubles marks loops active : List Nat) : Prop :=
  (r = 1 ↔ k ∈ outs) ∧ ((if x < 2 then i else r) = 1 ↔ k ∈ souths) ∧ ((if x < 2 then r else i) = 1 ↔ k ∈ norths) ∧
  (i + r = 2 ↔ k ∈ doubles) ∧ (x < 2 ∧ i + r = 2 ↔ k ∈ marks) ∧
  (k ∉ [0,3,6,7,10,11,14,15] ∧ x < 2 ↔ k ∈ loops) ∧
  (¬ (if x < 2 then i else r) = 1 ∧ k ∉ [6,7,14,15] ↔ k ∈ active)

/-- The inward use of X by offsets. -/
private def inwardAt (k : Nat) : Nat := if k ∈ [0,1,2,3,4,5,8,9,12,13,16,17] then 1 else 0

private theorem layout {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) {xs rs : List Nat}
    {outs souths norths doubles marks loops active : List Nat}
    (val : ∀ k, k < 18 → resX b (lap18 u p k) = entry xs k ∧ useX b (pairSide b) (lap18 u p k) = entry rs k)
    (rows : ∀ k : Fin 18, Row (entry xs k.val) (inwardAt k.val) (entry rs k.val) k.val
      outs souths norths doubles marks loops active) :
    XLayout18 u b p outs souths norths doubles marks loops active := by
  intro k hk t σ x
  obtain ⟨vx, vr⟩ := val k hk
  have hi : useX b (pairSide b).opposite (lap18 u p k) = inwardAt k := by
    unfold inwardAt
    split
    · next m => exact (ind_one_iff _ 0 _).mpr ((hc.2.2.2 k hk).2.2.2.1.mpr m)
    · next m => exact (ind_zero_iff _ 0 _).mpr fun g => m ((hc.2.2.2 k hk).2.2.2.1.mp g)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := rows ⟨k, hk⟩
  have f : XFacts (resX b (lap18 u p k)) (useX b (pairSide b).opposite (lap18 u p k)) (useX b (pairSide b) (lap18 u p k))
    (useX b .south (lap18 u p k)) (useX b .north (lap18 u p k))
    (visitCount (lapIter (lap18 u p k) Parity.blank) (pairCell b)) := x_facts b (lap18 u p k)
  rw [vx, hi, vr] at f
  obtain ⟨-, -, -, fm, fsn, fA, fB, -, -⟩ := f
  have es : useX b .south (lap18 u p k) = if entry xs k < 2 then inwardAt k else entry rs k := by
    split
    · next c => exact fA c
    · next c => exact fB (Nat.le_of_not_lt c)
  have en : useX b .north (lap18 u p k) = if entry xs k < 2 then entry rs k else inwardAt k := by
    split
    · next c => have := fA c; omega
    · next c => have := fB (Nat.le_of_not_lt c); omega
  have gs : OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨pairCell b,Side.south⟩ ↔ _ :=
    (ind_one_iff (lap18 u p k) 0 _).symm.trans (iff_of_eq (congrArg (· = 1) es))
  refine ⟨?_, gs.trans a2, ?_, ?_, ?_, ?_, other_loop_list hc k hk, ?_⟩
  · exact ((ind_one_iff (lap18 u p k) 0 _).symm.trans (iff_of_eq (congrArg (· = 1) vr))).trans a1
  · exact ((ind_one_iff (lap18 u p k) 0 _).symm.trans (iff_of_eq (congrArg (· = 1) en))).trans a3
  · exact (iff_of_eq (congrArg (· = 2) fm)).trans a4
  · refine Iff.trans (and_congr ((res_table b _).2.1.trans ?_) (iff_of_eq (congrArg (· = 2) fm))) a5
    exact iff_of_eq (congrArg (· < 2) vx)
  · refine ((same_loop_list hc k hk).trans ?_).trans a6
    rw [vx]
  · exact ((active_iff b _).trans (and_congr (not_congr gs) (not_congr (hc.2.2.2 k hk).2.2.2.2.2.2.2.2))).trans a7

/-! ## The two profiles -/

/-- A positive tally has a witness. -/
private theorem tally_witness (u : Nat) (P : Nat → Prop) : ∀ n, 0 < lapTally u P n → ∃ t, u ≤ t ∧ t < u + n ∧ P t := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro h
    by_cases c : P (u+n)
    · exact ⟨u+n, by omega, by omega, c⟩
    · unfold lapTally at h
      rw [ite_eq_right c] at h
      obtain ⟨t, a, d, e⟩ := ih h
      exact ⟨t, a, by omega, e⟩

/-- On the side of weight 12 the outward weight is 0, or it is 4 and there is a mark. -/
private theorem heavy_profile (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h18 : v = u + 18)
    (h : BlankReturnDataEq u v) (b : Rotor) (hb : Heavy18 u v b) :
    edgeWeight u v ⟨pairCell b,pairSide b⟩ = 0 ∨
    (edgeWeight u v ⟨pairCell b,pairSide b⟩ = 4 ∧ lapTally u (blockDouble (pairCell b) b) (v-u) = 1) := by
  rcases eighteen_lap_cases u v hu hv huv h18 h with ⟨hO, hX, -⟩ | ⟨hO, -, hX⟩
  · cases b
    · exact hX.imp (fun k => k.1) fun k => ⟨k.1, k.2.2.2⟩
    · exact absurd (hO.2.1.symm.trans hb) (by decide)
  · cases b
    · exact absurd (hO.1.symm.trans hb) (by decide)
    · exact hX.imp (fun k => k.1) fun k => ⟨k.1, k.2.2.2⟩

/-- **Outward weight 0.** X starts at the first symbol of A or of B, and each start has one table. -/
theorem zero_out_schedule (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hr : edgeWeight u v ⟨pairCell b,pairSide b⟩ = 0) : ZeroOut18 u b p := by
  have _ := hb  -- a premise of the statement that this proof does not need
  have H := sched u v hu hv h18 h b p hc
  obtain ⟨L0, win, -⟩ := lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1
  have out : ∀ k, k < 18 → useX b (pairSide b) (lap18 u p k) = 0 := by
    intro k hk
    obtain ⟨w1, w2, -⟩ := win k hk
    rw [edgeWeight_eq u v (Nat.le_of_lt huv)] at hr
    have z := (ind_zero_iff _ _ _).mp (indSum_zero_terms u _ (v-u) hr (lap18 u p k - u) (by omega))
    rw [Nat.add_sub_of_le w1] at z
    exact (ind_zero_iff _ 0 _).mpr z
  have start : ∀ c, resX b (lap18 u p 0) = c → c % 2 = 0 → (lapIter p Parity.blank (pairCell b)).val % 2 = 0 ∧
      visitCount (lapIter p Parity.blank) (pairCell b) = 1 := by
    intro c hc0 hc2
    have f : visitCount (lapIter (lap18 u p 0) Parity.blank) (pairCell b) =
      useX b (pairSide b).opposite (lap18 u p 0) + useX b (pairSide b) (lap18 u p 0) := (H.facts 0).2.2.2.1
    have i0 : useX b (pairSide b).opposite (lap18 u p 0) = 1 := H.inward 0 (by decide)
    have r0 := out 0 (by decide)
    have t := (res_table b (lapIter (lap18 u p 0) Parity.blank (pairCell b))).2.2.2
    unfold resX at hc0
    rw [i0, r0] at f
    rw [hc0] at t
    rw [L0] at f t
    exact ⟨t.symm.trans hc2, f⟩
  rcases zero_values H out with k | k
  · have x0 : resX b (lap18 u p 0) = 0 := (k 0 (by decide)).1
    refine Or.inl ⟨⟨?_, start 0 x0 rfl⟩, layout hc k (by unfold Row; decide)⟩
    rw [L0] at x0
    exact (res_table b _).2.1.mpr (Nat.lt_of_le_of_lt (Nat.le_of_eq x0) (by decide))
  · have x0 : resX b (lap18 u p 0) = 2 := (k 0 (by decide)).1
    refine Or.inr ⟨⟨?_, start 2 x0 rfl⟩, layout hc k (by unfold Row; decide)⟩
    rw [L0] at x0
    exact (res_table b _).2.2.1.mpr (Nat.le_of_eq x0.symm)

/-- **Outward weight 4.** The mark is at offset 0 or 3, and each case has one table. -/
theorem one_mark_schedule (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hr : edgeWeight u v ⟨pairCell b,pairSide b⟩ = 4) : OneMark18 u b p := by
  have H := sched u v hu hv h18 h b p hc
  obtain ⟨-, -, sur⟩ := lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1
  have tally : lapTally u (blockDouble (pairCell b) b) (v-u) = 1 := by
    rcases heavy_profile u v hu hv huv h18 h b hb with z | z
    · omega
    · exact z.2
  -- the mark has an inward use outside the loops, so its offset is 0 or 3
  have mark : (resX b (lap18 u p 0) < 2 ∧ useX b (pairSide b) (lap18 u p 0) = 1) ∨
      (resX b (lap18 u p 3) < 2 ∧ useX b (pairSide b) (lap18 u p 3) = 1) := by
    obtain ⟨t, h1, h2, hd⟩ := tally_witness u (blockDouble (pairCell b) b) (v-u) (by rw [tally]; decide)
    obtain ⟨k, hk, e, -⟩ := sur t h1 (by omega)
    subst e
    have hx : resX b (lap18 u p k) < 2 := (res_table b _).2.1.mp hd.1
    have two : ∀ s, OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨pairCell b,s⟩ := (visitCount_two_iff _ _).mp hd.2
    have hr1 : useX b (pairSide b) (lap18 u p k) = 1 := (ind_one_iff _ 0 _).mpr (two _)
    have m := (hc.2.2.2 k hk).2.2.2.1.mp (two _)
    have nl : ¬ (k ∉ [0,3,6,7,10,11,14,15] ∧ resX b (lap18 u p k) < 2) := fun l =>
      (loop_sides b _ ((same_loop_list hc k hk).mpr l)).2 (two _)
    have c : k = 0 ∨ k = 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m nl
      clear H sur
      omega
    rcases c with rfl | rfl
    · exact Or.inl ⟨hx, hr1⟩
    · exact Or.inr ⟨hx, hr1⟩
  have values := one_values H (arc_zero u v p h18 h b hc) (arc_twelve u v p h18 h b hc) mark
  exact values.imp (fun k => layout hc k (by unfold Row; decide)) fun k => layout hc k (by unfold Row; decide)

/-- **The schedules.** For the side b of weight 12 and the even lap p of the common clock, the outward weight of X is 0 or 4,
and X follows one of the two tables of the respective case. -/
theorem eighteen_lap_schedules (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v) :
    ∃ b p, Heavy18 u v b ∧ CommonClock18 u v b p ∧
      ((edgeWeight u v ⟨pairCell b,pairSide b⟩ = 0 ∧ ZeroOut18 u b p) ∨
       (edgeWeight u v ⟨pairCell b,pairSide b⟩ = 4 ∧ OneMark18 u b p)) := by
  obtain ⟨b, p, hb, hc⟩ := eighteen_lap_clock u v hu hv huv h18 h
  refine ⟨b, p, hb, hc, (heavy_profile u v hu hv huv h18 h b hb).imp (fun hr => ⟨hr, ?_⟩) fun hr => ⟨hr.1, ?_⟩⟩
  · exact zero_out_schedule u v hu hv huv h18 h b p hb hc hr
  · exact one_mark_schedule u v hu hv huv h18 h b p hb hc hr.1

end TurmiteLean.Highways.PlateauEighteenLap
