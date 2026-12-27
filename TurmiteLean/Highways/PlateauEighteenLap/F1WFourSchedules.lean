import TurmiteLean.Highways.PlateauEighteenLap.F1WFourProfile

/-!
# The links U-V and V-J when the link V-J has weight four and the heavy neighbour has no outward use

**General helpers.** All helpers are private. The first section has finite tables of symbols, and one lap of the actual blank
history at U or V, for an arbitrary lap. The section on sequences is arithmetic: `u_lists` and `v_lists` assume the listed
relations on functions of the offset and mention no stage. Neither section assumes a pair of returns or the case F1. The
private lemmas on the uses by offsets assume `F1LinksAt` or further F1 premises, and `same_symbol` holds for any u < v.

**Conditional scope of the F1 results.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return
data. The conclusions are necessary conditions on such a hypothetical pair in the case where the outward weight of X is 0
(`ZeroOut18`), for both tables of that case and both physical orientations b. `f1_uv_offsets` does not use the weight w of
the link V-J. The other two theorems assume w = 4. It is not shown that a pair, the weight 4 or any of the four alternatives
occurs, or that none does. No periodicity of the history is assumed, and no stage is evaluated.

**Notation.** As in `F1Links`: m = `pairSide b` points from O to X, the cells U and V lie above O and X, J is the
neighbour of V away from U, and Z is the neighbour of U away from V. Offsets k refer to `lap18 u p k` and are not
stages. E is the exceptional offset, and `hit` says that V is visited at E.

**F1 results.**
* `f1_uv_offsets`: the offsets of all uses of the link U-V, as four alternatives by E and `hit` (`F1UVOffsets18`).
* `f1_w_four_links`: for w = 4 also the offsets of all uses of the link V-J, with the same E and `hit` (`F1WFourLinks18`).
* `f1_w_four_schedules`: the profile of J and these links, with the same E, `slots` and L.

**Argument.** The residue of a symbol is 0 or 1 in the block b and 2 or 3 in the other block. At U let F be the smaller of the
residue and 2. Away from the offsets 0, 3, 10, 11, U uses neither the south side nor the link U-Z, so F grows by one at each
use of U-V and is constant otherwise. This also holds from v - 1 to u: either U has eight units and its symbol is the same, or
it has seven and is in the other block at both ends. The uses at 0, 1, 2, 3 are known from `f1_timing`. They give F = 2 at 4 or
F = 0 at 0, which excludes one of the two later pairs of slots, and the weight r = 4 fills the other pair.
For w = 4, V has eight units, so its residue is cyclic. The only north use of V from the block b is at 0 or 3. So from 4 on a
pair of slots without U-V leads from the residue 0 to 2 and uses V-J twice, and a pair with U-V leads from 2 to 0 without V-J.
Between the pairs the residue does not change, so V is silent at 10 and 11. The two remaining uses of V-J are at the two slots
before 4.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The offsets of the uses of the link U-V, by the exceptional offset E and whether V is visited there. -/
def F1UVOffsets18 (E : Nat) (hit : Prop) (k : Nat) : Prop :=
  (E = 0 ∧ hit ∧ k ∈ [0,3,16,17]) ∨
  (E = 0 ∧ ¬ hit ∧ k ∈ [2,3,8,9]) ∨
  (E = 3 ∧ hit ∧ k ∈ [0,3,4,5]) ∨
  (E = 3 ∧ ¬ hit ∧ k ∈ [0,1,12,13])

/-- The offsets of the uses of the link V-J for w = 4, by the exceptional offset E and whether V is visited there. -/
def F1VJOffsets18 (E : Nat) (hit : Prop) (k : Nat) : Prop :=
  (E = 0 ∧ hit ∧ k ∈ [2,3,8,9]) ∨
  (E = 0 ∧ ¬ hit ∧ k ∈ [2,3,16,17]) ∨
  (E = 3 ∧ hit ∧ k ∈ [0,1,12,13]) ∨
  (E = 3 ∧ ¬ hit ∧ k ∈ [0,1,4,5])

/-- All uses of the links U-V and V-J by offsets from p, with the actual visit to V at E. -/
def F1WFourLinks18 (u p : Nat) (b : Rotor) (E : Nat) : Prop :=
  let hit := 0 < visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b)
  ∀ k, k < 18 →
    let σ := lapIter (lap18 u p k) Parity.blank
    (OnGamma σ ⟨cellU18,pairSide b⟩ ↔ F1UVOffsets18 E hit k) ∧
    (OnGamma σ ⟨cellV18 b,pairSide b⟩ ↔ F1VJOffsets18 E hit k)

/-! ## Residues relative to the block b -/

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

/-! ## The uses and residues of U and V on one lap -/

/-- The residue of the cell x at the lap t. -/
private noncomputable def rs (b : Rotor) (x : Cell) (t : Nat) : Nat := res b (lapIter t Parity.blank x)

private noncomputable def aU (b : Rotor) (t : Nat) : Nat := rs b cellU18 t
private noncomputable def aV (b : Rotor) (t : Nat) : Nat := rs b (cellV18 b) t
private noncomputable def us (t : Nat) : Nat := ind t 0 ⟨cellU18,Side.south⟩
private noncomputable def un (t : Nat) : Nat := ind t 0 ⟨cellU18,Side.north⟩
/-- The link U-V. -/
private noncomputable def um (b : Rotor) (t : Nat) : Nat := ind t 0 ⟨cellU18,pairSide b⟩
/-- The link U-Z. -/
private noncomputable def uz (b : Rotor) (t : Nat) : Nat := ind t 0 ⟨cellU18,(pairSide b).opposite⟩
private noncomputable def vs (b : Rotor) (t : Nat) : Nat := ind t 0 ⟨cellV18 b,Side.south⟩
private noncomputable def vn (b : Rotor) (t : Nat) : Nat := ind t 0 ⟨cellV18 b,Side.north⟩
/-- The link V-J. -/
private noncomputable def vo (b : Rotor) (t : Nat) : Nat := ind t 0 ⟨cellV18 b,pairSide b⟩

private theorem one_of {t : Nat} {q : LatticeHalfEdge} (h : OnGamma (lapIter t Parity.blank) q) : ind t 0 q = 1 :=
  (ind_one_iff t 0 q).mpr h

private theorem zero_of {t : Nat} {q : LatticeHalfEdge} (h : ¬ OnGamma (lapIter t Parity.blank) q) : ind t 0 q = 0 :=
  (ind_zero_iff t 0 q).mpr h

private theorem ind_mate {t : Nat} {x : Cell} {c : Rotor} {s s' : Side}
    (hr : rotorOf (lapIter t Parity.blank x) = c) (hm : (Tile.ofRotor (oddColour x) c).mate s = s') :
    ind t 0 ⟨x,s'⟩ = ind t 0 ⟨x,s⟩ := by
  have k := onGamma_mate (lapIter t Parity.blank) x s
  rw [tiling_apply, hr, hm] at k
  by_cases g : OnGamma (lapIter t Parity.blank) ⟨x,s⟩
  · rw [one_of g, one_of (k.mpr g)]
  · rw [zero_of g, zero_of fun g' => g (k.mp g')]

/-- One lap at a cell whose block b pairs south with m and north with m', the other block the other way round. -/
private theorem cell_lap (t : Nat) (x : Cell) (b : Rotor) (m m' : Side)
    (h1 : (Tile.ofRotor (oddColour x) b).mate Side.south = m) (h2 : (Tile.ofRotor (oddColour x) b).mate Side.north = m')
    (h3 : (Tile.ofRotor (oddColour x) (otherBlock b)).mate Side.south = m')
    (h4 : (Tile.ofRotor (oddColour x) (otherBlock b)).mate Side.north = m) :
    rs b x t < 4 ∧ ind t 0 ⟨x,Side.north⟩ ≤ 1 ∧ ind t 0 ⟨x,Side.south⟩ ≤ 1 ∧
    (rs b x t < 2 → ind t 0 ⟨x,m⟩ = ind t 0 ⟨x,Side.south⟩ ∧ ind t 0 ⟨x,m'⟩ = ind t 0 ⟨x,Side.north⟩) ∧
    (2 ≤ rs b x t → ind t 0 ⟨x,m'⟩ = ind t 0 ⟨x,Side.south⟩ ∧ ind t 0 ⟨x,m⟩ = ind t 0 ⟨x,Side.north⟩) ∧
    (ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩ = 2 → rs b x t % 2 = 0) := by
  obtain ⟨r1, r2, r3, r4⟩ := res_table b (lapIter t Parity.blank x)
  refine ⟨r1, ind_le_one t 0 _, ind_le_one t 0 _, fun g => ?_, fun g => ?_, fun g => ?_⟩
  · exact ⟨ind_mate (r2.mpr g) h1, ind_mate (r2.mpr g) h2⟩
  · exact ⟨ind_mate (r3.mpr g) h3, ind_mate (r3.mpr g) h4⟩
  · have e : ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩ = visitCount (lapIter t Parity.blank) x := ind_ns t 0 x
    exact r4.trans (congrArg Fin.val (stageH1 Parity.blank blank_blockAligned t x (e.symm.trans g)))

/-- One lap at U or V: a is the residue, n and s are the north and south uses, m is the use of the link U-V and z the use of
the other horizontal side. In the block b south is paired with z, in the other block with m. -/
private def Lap (a n s m z : Nat) : Prop :=
  a < 4 ∧ n ≤ 1 ∧ s ≤ 1 ∧ (a < 2 → z = s ∧ m = n) ∧ (2 ≤ a → m = s ∧ z = n) ∧ (n + s = 2 → a % 2 = 0)

private theorem lapU (b : Rotor) (t : Nat) : Lap (aU b t) (un t) (us t) (um b t) (uz b t) :=
  cell_lap t cellU18 b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)

private theorem lapV (b : Rotor) (t : Nat) : Lap (aV b t) (vn b t) (vs b t) (um b t) (vo b t) := by
  have k := cell_lap t (cellV18 b) b (pairSide b) (pairSide b).opposite
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨cellU18,pairSide b⟩ = ⟨cellV18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross] at k
  exact k

private theorem visitU (t : Nat) : visitCount (lapIter t Parity.blank) cellU18 = un t + us t := (ind_ns t 0 _).symm

private theorem visitV (b : Rotor) (t : Nat) : visitCount (lapIter t Parity.blank) (cellV18 b) = vn b t + vs b t :=
  (ind_ns t 0 _).symm

private theorem link_iff (b : Rotor) (t : Nat) :
    OnGamma (lapIter t Parity.blank) ⟨cellU18,pairSide b⟩ ↔ um b t = 1 := (ind_one_iff t 0 _).symm

private theorem rotorU (b : Rotor) (t : Nat) :
    rotorOf (lapIter t Parity.blank cellU18) = otherBlock b ↔ 2 ≤ aU b t := (res_table b _).2.2.1


/-- The step of the residue at an arbitrary cell from one lap to the next. -/
private theorem rs_step (b : Rotor) (x : Cell) (t : Nat) :
    rs b x (t+1) = (rs b x t + visitCount (lapIter t Parity.blank) x) % 4 := by
  have e : lapIter (t+1) Parity.blank x = _ := symbol_step t 0 x
  show res b _ = _
  rw [e]
  exact res_visit b _ _ _

/-! ## Sequences: arithmetic only -/

/-- The two lists of offsets, in terms of the number ν of visits to V at E. -/
private def Lists (E ν : Nat) (LU LV : List Nat) : Prop :=
  (E = 0 ∧ 0 < ν ∧ LU = [0,3,16,17] ∧ LV = [2,3,8,9]) ∨
  (E = 0 ∧ ν = 0 ∧ LU = [2,3,8,9] ∧ LV = [2,3,16,17]) ∨
  (E = 3 ∧ 0 < ν ∧ LU = [0,3,4,5] ∧ LV = [0,1,12,13]) ∨
  (E = 3 ∧ ν = 0 ∧ LU = [0,1,12,13] ∧ LV = [0,1,4,5])

private theorem lists_iff {E ν : Nat} {LU LV : List Nat} (h : Lists E ν LU LV) (k : Nat) :
    (F1UVOffsets18 E (0 < ν) k ↔ k ∈ LU) ∧ (F1VJOffsets18 E (0 < ν) k ↔ k ∈ LV) := by
  unfold F1UVOffsets18 F1VJOffsets18
  rcases h with ⟨rfl, h, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ <;> simp [h]

private theorem all18 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
    (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) : ∀ k, k < 18 → P k := by
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
    k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

private theorem sum18 (f : Nat → Nat) : slotSum f 18 =
    0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 +
      f 17 := rfl

/-- Without the south side and the link U-Z, the capped residue grows by the use of U-V. -/
private theorem cap_quiet {a n s m z : Nat} (h : Lap a n s m z) (hs : s = 0) (hz : z = 0) :
    min ((a + (n + s)) % 4) 2 = min a 2 + m := by
  unfold Lap at h; omega

/-- A south use with U-V from the block b is a double visit from the residue 0. -/
private theorem cap_double {a n s m z : Nat} (h : Lap a n s m z) (hs : s = 1) (hm : m = 1) (ha : a < 2) :
    a = 0 ∧ min ((a + (n + s)) % 4) 2 = 2 := by
  unfold Lap at h; omega

/-- A south use without U-V is a single visit from the block b. -/
private theorem cap_single {a n s m z : Nat} (h : Lap a n s m z) (hs : s = 1) (hm : m = 0) :
    min ((a + (n + s)) % 4) 2 = min a 2 + 1 := by
  unfold Lap at h; omega

/-- The offsets 0, 1, 2, 3 at U: the uses of U-V, and the block at the offset with a south use that is needed below. -/
private def Start (E ν m0 m1 m2 m3 a0 a3 : Nat) : Prop :=
  (E = 0 ∧ 0 < ν ∧ m0 = 1 ∧ m1 = 0 ∧ m2 = 0 ∧ m3 = 1 ∧ a3 < 2) ∨
  (E = 0 ∧ ν = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 1 ∧ m3 = 1) ∨
  (E = 3 ∧ 0 < ν ∧ m0 = 1 ∧ m1 = 0 ∧ m2 = 0 ∧ m3 = 1 ∧ a0 < 2) ∨
  (E = 3 ∧ ν = 0 ∧ m0 = 1 ∧ m1 = 1 ∧ m2 = 0 ∧ m3 = 0)

/-- **The uses of U-V.** a is the residue of U, m and z are the uses of U-V and U-Z. The step is assumed only for the capped
residue. -/
private theorem u_lists {a n s m z : Nat → Nat} {E ν : Nat} {slots : List Nat} (tab : F1Table18 E slots)
    (lap : ∀ k, Lap (a k) (n k) (s k) (m k) (z k))
    (step : ∀ k, min (a (k+1)) 2 = min ((a k + (n k + s k)) % 4) 2) (cyc : a 18 = a 0)
    (s0 : s 0 = 1) (s3 : s 3 = 1) (qs : ∀ k, k < 18 → k ≠ 0 → k ≠ 3 → s k = 0)
    (qz : ∀ k, k < 18 → k ∉ [0,3,10,11] → z k = 0) (mz : ∀ k, k < 18 → k ≠ E → k ∉ slots → m k = 0)
    (start : Start E ν (m 0) (m 1) (m 2) (m 3) (a 0) (a 3)) (sum : slotSum m 18 = 4) :
    ∃ LU LV, Lists E ν LU LV ∧ ∀ k, k < 18 → m k = if k ∈ LU then 1 else 0 := by
  have quiet : ∀ k, k < 18 → k ∉ [0,3,10,11] → min (a (k+1)) 2 = min (a k) 2 + m k := fun k hk g =>
    (step k).trans (cap_quiet (lap k) (qs k hk (fun e => g (by rw [e]; decide)) fun e => g (by rw [e]; decide)) (qz k hk g))
  have one : ∀ k, m k ≤ 1 := fun k => by have := lap k; unfold Lap at this; omega
  have st0 : min (a 1) 2 = _ := step 0
  have st3 : min (a 4) 2 = _ := step 3
  have q1 : min (a 2) 2 = _ := quiet 1 (by decide) (by decide)
  have q2 : min (a 3) 2 = _ := quiet 2 (by decide) (by decide)
  have q4 : min (a 5) 2 = _ := quiet 4 (by decide) (by decide)
  have q5 : min (a 6) 2 = _ := quiet 5 (by decide) (by decide)
  have q6 : min (a 7) 2 = _ := quiet 6 (by decide) (by decide)
  have q7 : min (a 8) 2 = _ := quiet 7 (by decide) (by decide)
  have q8 : min (a 9) 2 = _ := quiet 8 (by decide) (by decide)
  have q9 : min (a 10) 2 = _ := quiet 9 (by decide) (by decide)
  have q12 : min (a 13) 2 = _ := quiet 12 (by decide) (by decide)
  have q13 : min (a 14) 2 = _ := quiet 13 (by decide) (by decide)
  have q14 : min (a 15) 2 = _ := quiet 14 (by decide) (by decide)
  have q15 : min (a 16) 2 = _ := quiet 15 (by decide) (by decide)
  have q16 : min (a 17) 2 = _ := quiet 16 (by decide) (by decide)
  have q17 : min (a 18) 2 = _ := quiet 17 (by decide) (by decide)
  rw [cyc] at q17
  rw [sum18] at sum
  have o4 := one 4
  have o5 := one 5
  have o8 := one 8
  have o9 := one 9
  have o12 := one 12
  have o13 := one 13
  have o16 := one 16
  have o17 := one 17
  have z6 := mz 6 (by decide)
  have z7 := mz 7 (by decide)
  have z10 := mz 10 (by decide)
  have z11 := mz 11 (by decide)
  have z14 := mz 14 (by decide)
  have z15 := mz 15 (by decide)
  have L0 := lap 0
  have L3 := lap 3
  clear step quiet one lap qs qz
  rcases tab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · replace z6 := z6 (by decide) (by decide)
    replace z7 := z7 (by decide) (by decide)
    replace z10 := z10 (by decide) (by decide)
    replace z11 := z11 (by decide) (by decide)
    replace z14 := z14 (by decide) (by decide)
    replace z15 := z15 (by decide) (by decide)
    have z4 := mz 4 (by decide) (by decide) (by decide)
    have z5 := mz 5 (by decide) (by decide) (by decide)
    have z12 := mz 12 (by decide) (by decide) (by decide)
    have z13 := mz 13 (by decide) (by decide) (by decide)
    rcases start with ⟨-, hν, m0, m1, m2, m3, a3⟩ | ⟨-, hν, m0, m1, m2, m3⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · refine ⟨_, _, Or.inl ⟨rfl, hν, rfl, rfl⟩, ?_⟩
      have d := (cap_double L3 s3 m3 a3).2
      rw [d] at st3
      clear L0 L3 st0 d q1 q2 q12 q13 q14 q15 q16 q17
      have m8 : m 8 = 0 := by omega
      have m9 : m 9 = 0 := by omega
      have m16 : m 16 = 1 := by omega
      have m17 : m 17 = 1 := by omega
      exact all18 m0 m1 m2 m3 z4 z5 z6 z7 m8 m9 z10 z11 z12 z13 z14 z15 m16 m17
    · refine ⟨_, _, Or.inr (Or.inl ⟨rfl, hν, rfl, rfl⟩), ?_⟩
      have d := cap_single L0 s0 m0
      rw [d] at st0
      clear L0 L3 st3 d q4 q5 q6 q7 q8 q9
      have m16 : m 16 = 0 := by omega
      have m17 : m 17 = 0 := by omega
      have m8 : m 8 = 1 := by omega
      have m9 : m 9 = 1 := by omega
      exact all18 m0 m1 m2 m3 z4 z5 z6 z7 m8 m9 z10 z11 z12 z13 z14 z15 m16 m17
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  · replace z6 := z6 (by decide) (by decide)
    replace z7 := z7 (by decide) (by decide)
    replace z10 := z10 (by decide) (by decide)
    replace z11 := z11 (by decide) (by decide)
    replace z14 := z14 (by decide) (by decide)
    replace z15 := z15 (by decide) (by decide)
    have z8 := mz 8 (by decide) (by decide) (by decide)
    have z9 := mz 9 (by decide) (by decide) (by decide)
    have z16 := mz 16 (by decide) (by decide) (by decide)
    have z17 := mz 17 (by decide) (by decide) (by decide)
    rcases start with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, hν, m0, m1, m2, m3, a0⟩ | ⟨-, hν, m0, m1, m2, m3⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · refine ⟨_, _, Or.inr (Or.inr (Or.inl ⟨rfl, hν, rfl, rfl⟩)), ?_⟩
      have d := (cap_double L0 s0 m0 a0).1
      rw [d] at q17
      clear L0 L3 st0 st3 q1 q2 q4 q5 q6 q7 q8 q9
      have m12 : m 12 = 0 := by omega
      have m13 : m 13 = 0 := by omega
      have m4 : m 4 = 1 := by omega
      have m5 : m 5 = 1 := by omega
      exact all18 m0 m1 m2 m3 m4 m5 z6 z7 z8 z9 z10 z11 m12 m13 z14 z15 z16 z17
    · refine ⟨_, _, Or.inr (Or.inr (Or.inr ⟨rfl, hν, rfl, rfl⟩)), ?_⟩
      have d := cap_single L3 s3 m3
      rw [d] at st3
      clear L0 L3 st0 d q12 q13 q14 q15 q16 q17
      have m4 : m 4 = 0 := by omega
      have m5 : m 5 = 0 := by omega
      have m12 : m 12 = 1 := by omega
      have m13 : m 13 = 1 := by omega
      exact all18 m0 m1 m2 m3 m4 m5 z6 z7 z8 z9 z10 z11 m12 m13 z14 z15 z16 z17

/-- Two south uses with U-V and no north use from the block b: from the residue 2 to 0, without V-J. -/
private theorem pair_used {a n s m z a' n' s' m' z' c : Nat} (h : Lap a n s m z) (h' : Lap a' n' s' m' z')
    (g : a < 2 → n = 0) (g' : a' < 2 → n' = 0) (hs : s = 1) (hs' : s' = 1) (hm : m = 1) (hm' : m' = 1)
    (t : a' = (a + (n + s)) % 4) (t' : c = (a' + (n' + s')) % 4) : a = 2 ∧ z = 0 ∧ z' = 0 ∧ c = 0 := by
  unfold Lap at h h'
  have i : 2 ≤ a := by omega
  have i' : 2 ≤ a' := by omega
  have k : a = 2 ∧ n = 0 := by omega
  omega

/-- Two south uses without U-V: from the residue 0 to 2, with V-J twice. -/
private theorem pair_unused {a n s m z a' n' s' m' z' c : Nat} (h : Lap a n s m z) (h' : Lap a' n' s' m' z')
    (hs : s = 1) (hs' : s' = 1) (hm : m = 0) (hm' : m' = 0)
    (t : a' = (a + (n + s)) % 4) (t' : c = (a' + (n' + s')) % 4) : a = 0 ∧ z = 1 ∧ z' = 1 ∧ c = 2 := by
  unfold Lap at h h'
  have i : a < 2 ∧ n = 0 := by omega
  have i' : a' < 2 ∧ n' = 0 := by omega
  omega

/-- Two laps without south use and with the same residue before and after them are silent. -/
private theorem gap {a n s m z a' n' s' m' z' c : Nat} (h : Lap a n s m z) (h' : Lap a' n' s' m' z')
    (hs : s = 0) (hs' : s' = 0) (t : a' = (a + (n + s)) % 4) (t' : c = (a' + (n' + s')) % 4) (e : c = a) :
    z = 0 ∧ z' = 0 := by
  unfold Lap at h h'
  have i : n = 0 ∧ n' = 0 := by omega
  omega

private theorem silent {a n s m z c : Nat} (h : Lap a n s m z) (hn : n = 0) (hs : s = 0) (t : c = (a + (n + s)) % 4) :
    z = 0 ∧ c = a := by
  unfold Lap at h; omega

/-- **The uses of V-J.** a is the residue of V, m and z are the uses of U-V and V-J, and from the offset 4 on there is no
north use from the block b. -/
private theorem v_lists {a n s m z : Nat → Nat} {E ν : Nat} {slots LU LV : List Nat} (tab : F1Table18 E slots)
    (L : Lists E ν LU LV) (lap : ∀ k, Lap (a k) (n k) (s k) (m k) (z k))
    (step : ∀ k, a (k+1) = (a k + (n k + s k)) % 4) (s1 : ∀ k, k < 18 → k ∈ slots → s k = 1)
    (s0 : ∀ k, k < 18 → k ∉ slots → s k = 0) (mv : ∀ k, k < 18 → m k = if k ∈ LU then 1 else 0)
    (loop : ∀ k, k < 18 → k ≠ E → k ∉ slots → k ≠ 10 → k ≠ 11 → n k = 0)
    (north : ∀ k, 4 ≤ k → k < 18 → a k < 2 → n k = 0) (zE : z E = 0) (sum : slotSum z 18 = 4) :
    ∀ k, k < 18 → z k = if k ∈ LV then 1 else 0 := by
  have quiet : ∀ k, k < 18 → k ≠ E → k ∉ slots → k ≠ 10 → k ≠ 11 → z k = 0 ∧ a (k+1) = a k :=
    fun k hk h1 h2 h3 h4 => silent (lap k) (loop k hk h1 h2 h3 h4) (s0 k hk h2) (step k)
  have used : ∀ k, 4 ≤ k → k + 1 < 18 → k ∈ slots → k+1 ∈ slots → m k = 1 → m (k+1) = 1 →
      a k = 2 ∧ z k = 0 ∧ z (k+1) = 0 ∧ a (k+1+1) = 0 := fun k h4 hk i i' e e' =>
    pair_used (lap k) (lap (k+1)) (north k h4 (by omega)) (north (k+1) (by omega) hk) (s1 k (by omega) i) (s1 _ hk i')
      e e' (step k) (step (k+1))
  have unused : ∀ k, k + 1 < 18 → k ∈ slots → k+1 ∈ slots → m k = 0 → m (k+1) = 0 →
      a k = 0 ∧ z k = 1 ∧ z (k+1) = 1 ∧ a (k+1+1) = 2 := fun k hk i i' e e' =>
    pair_unused (lap k) (lap (k+1)) (s1 k (by omega) i) (s1 _ hk i') e e' (step k) (step (k+1))
  have mid : 10 ∉ slots → 11 ∉ slots → a 12 = a 10 → z 10 = 0 ∧ z 11 = 0 := fun i i' e =>
    gap (lap 10) (lap 11) (s0 10 (by decide) i) (s0 11 (by decide) i') (step 10) (step 11) e
  have one : ∀ k, z k ≤ 1 := fun k => by have := lap k; unfold Lap at this; omega
  have b0 := one 0
  have b1 := one 1
  have b2 := one 2
  have b3 := one 3
  rw [sum18] at sum
  clear lap step s1 s0 loop north one
  rcases tab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · replace mid := mid (by decide) (by decide)
    have z1 := (quiet 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have z4 := (quiet 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have z5 := (quiet 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have z6 := (quiet 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have z7 := (quiet 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    obtain ⟨z12, e12⟩ := quiet 12 (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨z13, e13⟩ := quiet 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨z14, e14⟩ := quiet 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨z15, e15⟩ := quiet 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e : a 16 = a 12 := e15.trans (e14.trans (e13.trans e12))
    rcases L with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · obtain ⟨-, z8, z9, f⟩ := unused 8 (by decide) (by decide) (by decide) (mv 8 (by decide)) (mv 9 (by decide))
      obtain ⟨g, z16, z17, -⟩ := used 16 (by decide) (by decide) (by decide) (by decide) (mv 16 (by decide)) (mv 17 (by decide))
      obtain ⟨z10, z11⟩ := mid ((e.symm.trans g).trans f.symm)
      simp only [Nat.reduceAdd] at z9 z17
      clear quiet used unused mid mv
      have z2 : z 2 = 1 := by omega
      have z3 : z 3 = 1 := by omega
      exact all18 zE z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17
    · obtain ⟨-, z8, z9, f⟩ := used 8 (by decide) (by decide) (by decide) (by decide) (mv 8 (by decide)) (mv 9 (by decide))
      obtain ⟨g, z16, z17, -⟩ := unused 16 (by decide) (by decide) (by decide) (mv 16 (by decide)) (mv 17 (by decide))
      obtain ⟨z10, z11⟩ := mid ((e.symm.trans g).trans f.symm)
      simp only [Nat.reduceAdd] at z9 z17
      clear quiet used unused mid mv
      have z2 : z 2 = 1 := by omega
      have z3 : z 3 = 1 := by omega
      exact all18 zE z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  · replace mid := mid (by decide) (by decide)
    have z2 := (quiet 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have z14 := (quiet 14 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have z15 := (quiet 15 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have z16 := (quiet 16 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have z17 := (quiet 17 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    obtain ⟨z6, e6⟩ := quiet 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨z7, e7⟩ := quiet 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨z8, e8⟩ := quiet 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨z9, e9⟩ := quiet 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e : a 10 = a 6 := e9.trans (e8.trans (e7.trans e6))
    rcases L with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · obtain ⟨-, z4, z5, f⟩ := used 4 (by decide) (by decide) (by decide) (by decide) (mv 4 (by decide)) (mv 5 (by decide))
      obtain ⟨g, z12, z13, -⟩ := unused 12 (by decide) (by decide) (by decide) (mv 12 (by decide)) (mv 13 (by decide))
      obtain ⟨z10, z11⟩ := mid (g.trans (e.trans f).symm)
      simp only [Nat.reduceAdd] at z5 z13
      clear quiet used unused mid mv
      have z0 : z 0 = 1 := by omega
      have z1 : z 1 = 1 := by omega
      exact all18 z0 z1 z2 zE z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17
    · obtain ⟨-, z4, z5, f⟩ := unused 4 (by decide) (by decide) (by decide) (mv 4 (by decide)) (mv 5 (by decide))
      obtain ⟨g, z12, z13, -⟩ := used 12 (by decide) (by decide) (by decide) (by decide) (mv 12 (by decide)) (mv 13 (by decide))
      obtain ⟨z10, z11⟩ := mid (g.trans (e.trans f).symm)
      simp only [Nat.reduceAdd] at z5 z13
      clear quiet used unused mid mv
      have z0 : z 0 = 1 := by omega
      have z1 : z 1 = 1 := by omega
      exact all18 z0 z1 z2 zE z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17

/-! ## The uses by offsets -/

section offsets
variable {u p : Nat} {b : Rotor} {E : Nat} {slots : List Nat} (hl : F1LinksAt u p b E slots)
include hl

private theorem us_one (k : Nat) (h : k = 0 ∨ k = 3) : us (lap18 u p k) = 1 :=
  one_of ((hl.2 k (by omega)).1.mpr h)

private theorem us_zero (k : Nat) (hk : k < 18) (h0 : k ≠ 0) (h3 : k ≠ 3) : us (lap18 u p k) = 0 :=
  zero_of fun g => by have := (hl.2 k hk).1.mp g; omega

private theorem vs_one (k : Nat) (hk : k < 18) (h : k ∈ slots) : vs b (lap18 u p k) = 1 :=
  one_of ((hl.2 k hk).2.1.mpr h)

private theorem vs_zero (k : Nat) (hk : k < 18) (h : k ∉ slots) : vs b (lap18 u p k) = 0 :=
  zero_of fun g => h ((hl.2 k hk).2.1.mp g)

private theorem um_zero (k : Nat) (hk : k < 18) (hE : k ≠ E) (h : k ∉ slots) : um b (lap18 u p k) = 0 :=
  zero_of fun g => ((hl.2 k hk).2.2.2.1 g).elim hE h

private theorem uz_zero (k : Nat) (hk : k < 18) (h : k ∉ [0,3,10,11]) : uz b (lap18 u p k) = 0 :=
  zero_of fun g => h ((hl.2 k hk).2.2.2.2.1 g)

/-- V is not visited on a reflected loop. -/
private theorem vn_loop (k : Nat) (hk : k < 18) (hE : k ≠ E) (h : k ∉ slots) (h10 : k ≠ 10) (h11 : k ≠ 11) :
    vn b (lap18 u p k) = 0 := by
  have na : ¬ ActiveLap (lap18 u p k) := fun g => by
    rcases (hl.2 k hk).2.2.2.2.2.2.1.mp g with g | g | g
    · exact h g
    · exact h10 g
    · exact h11 g
  have loop : ∀ c, Loop18 c (lap18 u p k) → WestLoopAt (lap18 u p k) ∨ EastLoopAt (lap18 u p k) := by
    intro c g
    cases c
    · exact Or.inl g
    · exact Or.inr g
  have z := reflected_loop_above_zero _ (((hl.2 k hk).2.2.2.2.2.2.2.1 hE na).elim (loop _) (loop _)) (cellV18 b)
    (Int.le_refl 1)
  rw [visitV] at z
  omega

end offsets

/-- The exceptional lap in terms of the uses and the residue of V. -/
private theorem exceptional_uses {u p : Nat} {b : Rotor} {E : Nat} (hx : F1Exceptional18 u p b E) :
    vn b (lap18 u p E) + vs b (lap18 u p E) = 0 ∨
      (vn b (lap18 u p E) = 1 ∧ aV b (lap18 u p E) < 2 ∧ aV b (lap18 u p E) % 2 = E % 2) := by
  refine hx.2.imp (fun z => (visitV b _).symm.trans z) fun ⟨_, n, _, r, e⟩ => ?_
  exact ⟨one_of n, (res_table b _).2.1.mp r, (res_table b _).2.2.2.trans e⟩

/-- The square in terms of the uses and residues. -/
private theorem square_uses {u v : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h18 : v = u + 18)
    (h : BlankReturnDataEq u v) {b : Rotor} {p : Nat} (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (k : Nat) (hk : k = 0 ∨ k = 3) (hs : vs b (lap18 u p k) = 1) :
    2 ≤ aU b (lap18 u p k) → aV b (lap18 u p k) < 2 ∧ vn b (lap18 u p k) + vs b (lap18 u p k) = 2 := by
  intro a
  obtain ⟨r, d⟩ := f1_square u v hu hv huv h18 h b p hb hc hz k hk ((rotorU b _).mpr a) ((ind_one_iff _ 0 _).mp hs)
  exact ⟨(res_table b _).2.1.mp r, (visitV b _).symm.trans d⟩


/-! ## The step from v - 1 to u -/

/-- If the two horizontal weights of a cell add up to a multiple of four, its symbol is the same at u and v. -/
private theorem same_symbol {u v : Nat} (huv : u < v) (x : Cell) (b : Rotor)
    (h4 : (edgeWeight u v ⟨x,pairSide b⟩ + edgeWeight u v ⟨x,(pairSide b).opposite⟩) % 4 = 0) :
    lapIter v Parity.blank x = lapIter u Parity.blank x := by
  have tot : ∀ t, blankVisitTotal t x = countAt t ⟨x,pairSide b⟩ + countAt t ⟨x,(pairSide b).opposite⟩ := by
    intro t
    have e := blankVisitTotal_eq_count t x
    cases b
    · exact e.trans (Nat.add_comm _ _)
    · exact e
  have w1 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨x,pairSide b⟩
  have w2 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨x,(pairSide b).opposite⟩
  apply Fin.ext
  rw [blank_symbol_val_eq_visitTotal_mod_four, blank_symbol_val_eq_visitTotal_mod_four, tot, tot]
  omega

/-- The south weight of U is two. -/
private theorem south_U {u v p : Nat} {b : Rotor} {E : Nat} {slots : List Nat} (h18 : v = u + 18)
    (hl : F1LinksAt u p b E slots) : edgeWeight u v ⟨cellU18,Side.south⟩ = 2 := by
  rw [edgeWeight_slots u v p h18]
  refine (slotSum_congr _ (fun k => if k = 0 ∨ k = 3 then 1 else 0) 18 fun k hk => ?_).trans (by decide)
  show us (lap18 u p k) = if k = 0 ∨ k = 3 then 1 else 0
  by_cases g : k = 0 ∨ k = 3
  · rw [ite_eq_left g]; exact us_one hl k g
  · rw [ite_eq_right g]; exact us_zero hl k hk (fun e => g (Or.inl e)) (fun e => g (Or.inr e))

/-- **The seam at U.** For r = 4 and q = 4 the symbol of U is the same at u and v. For q = 3 the block of U is the other one at
both. -/
private theorem seam_U {u v p : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h18 : v = u + 18)
    (h : BlankReturnDataEq u v) {b : Rotor} {E : Nat} {slots : List Nat} (hl : F1LinksAt u p b E slots)
    (r4 : r18 u v b = 4) (hq : q18 u v b = 3 ∨ q18 u v b = 4) : aU b v = aU b u ∨ (2 ≤ aU b v ∧ 2 ≤ aU b u) := by
  rcases hq with q | q
  · have south := south_U h18 hl
    have nr : rotorOf (lapIter u Parity.blank cellU18) ≠ b := fun r => by
      refine (unequal_weight_parities_mask u v hu hv huv h cellU18 Side.south (pairSide b).opposite ?_).2 ?_
      · have e : edgeWeight u v ⟨cellU18,(pairSide b).opposite⟩ = q18 u v b := rfl
        rw [south, e, q]
        decide
      · rw [tiling_apply, r]
        cases b <;> decide
    have start : 2 ≤ aU b u := Nat.le_of_not_lt fun g => nr ((res_table b _).2.1.mpr g)
    refine Or.inr ⟨(rotorU b v).mp ?_, start⟩
    rw [h.2.1 cellU18]
    exact (rotorU b u).mpr start
  · refine Or.inl (congrArg (res b) (same_symbol huv cellU18 b ?_))
    have e1 : edgeWeight u v ⟨cellU18,pairSide b⟩ = 4 := r4
    have e2 : edgeWeight u v ⟨cellU18,(pairSide b).opposite⟩ = 4 := q
    rw [e1, e2]

/-- The capped residue of U from one offset to the next. -/
private theorem step_U {u v : Nat} (h18 : v = u + 18) {b : Rotor}
    (seam : aU b v = aU b u ∨ (2 ≤ aU b v ∧ 2 ≤ aU b u)) (p k : Nat) :
    min (aU b (lap18 u p (k+1))) 2 = min ((aU b (lap18 u p k) + (un (lap18 u p k) + us (lap18 u p k))) % 4) 2 := by
  have o : aU b (lap18 u p k + 1) = _ := rs_step b cellU18 (lap18 u p k)
  rw [visitU] at o
  have o' : aU b (lap18 u p k + 1) = (aU b (lap18 u p k) + (un (lap18 u p k) + us (lap18 u p k))) % 4 := o
  rw [← o', lap18_succ u v p k h18]
  split
  · next e => rw [e]; omega
  · rfl

/-- The residue of V from one offset to the next, when its symbol is the same at u and v. -/
private theorem step_V {u v : Nat} (h18 : v = u + 18) {b : Rotor}
    (seam : lapIter v Parity.blank (cellV18 b) = lapIter u Parity.blank (cellV18 b)) (p k : Nat) :
    aV b (lap18 u p (k+1)) = (aV b (lap18 u p k) + (vn b (lap18 u p k) + vs b (lap18 u p k))) % 4 := by
  have o : aV b (lap18 u p k + 1) = _ := rs_step b (cellV18 b) (lap18 u p k)
  rw [visitV] at o
  have o' : aV b (lap18 u p k + 1) = (aV b (lap18 u p k) + (vn b (lap18 u p k) + vs b (lap18 u p k))) % 4 := o
  rw [← o', lap18_succ u v p k h18]
  split
  · next e => rw [e]; exact congrArg (res b) seam.symm
  · rfl

/-! ## The link U-V -/

/-- The timing in terms of the uses and residues. -/
private theorem start_of_timing {u p : Nat} {b : Rotor} {E : Nat} {slots : List Nat} (tab : F1Table18 E slots)
    (T : F1Timing18 u p b E) : Start E (visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b))
      (um b (lap18 u p 0)) (um b (lap18 u p 1)) (um b (lap18 u p 2)) (um b (lap18 u p 3)) (aU b (lap18 u p 0))
      (aU b (lap18 u p 3)) := by
  unfold F1Timing18 at T
  simp only [link_iff, rotorU] at T
  obtain ⟨T1, T2⟩ := T
  have t0 := T1 0 (by decide)
  have t1 := T1 1 (by decide)
  have t2 := T1 2 (by decide)
  have t3 := T1 3 (by decide)
  have b0 := T2 0 (Or.inl rfl)
  have b3 := T2 3 (Or.inr rfl)
  have l0 : um b (lap18 u p 0) ≤ 1 := ind_le_one _ 0 _
  have l1 : um b (lap18 u p 1) ≤ 1 := ind_le_one _ 0 _
  have l2 : um b (lap18 u p 2) ≤ 1 := ind_le_one _ 0 _
  have l3 : um b (lap18 u p 3) ≤ 1 := ind_le_one _ 0 _
  clear T1 T2
  generalize visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b) = ν at t0 t1 t2 t3 b0 b3 ⊢
  unfold Start
  rcases tab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases Nat.eq_zero_or_pos ν with z | z <;>
    simp [z] at t0 t1 t2 t3 b0 b3
  · exact Or.inr (Or.inl ⟨rfl, z, by omega, by omega, t2, t3⟩)
  · exact Or.inl ⟨rfl, z, t0, by omega, by omega, t3, b3⟩
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, z, t0, t1, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, z, t0, by omega, by omega, t3, b0⟩))

/-- The two lists for the actual visit to V at E, with all uses of U-V. -/
private theorem uv_lists (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots) :
    ∃ LU LV, Lists E (visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b)) LU LV ∧
      ∀ k, k < 18 → um b (lap18 u p k) = if k ∈ LU then 1 else 0 := by
  obtain ⟨r4, -, -, hq, -⟩ := f1_four_uses u v hu hv huv h18 h b p hb hc hz
  have T := (f1_timing u v hu hv huv h18 h b p hb hc hz E slots hl).1
  have cyc : lap18 u p 18 = lap18 u p 0 := by unfold lap18; omega
  exact u_lists (a := fun k => aU b (lap18 u p k)) (n := fun k => un (lap18 u p k)) (s := fun k => us (lap18 u p k))
    (m := fun k => um b (lap18 u p k)) (z := fun k => uz b (lap18 u p k)) hl.1 (fun k => lapU b _)
    (step_U h18 (seam_U hu hv huv h18 h hl r4 hq) p) (congrArg (aU b) cyc) (us_one hl 0 (Or.inl rfl))
    (us_one hl 3 (Or.inr rfl)) (us_zero hl) (uz_zero hl) (um_zero hl) (start_of_timing hl.1 T)
    ((edgeWeight_slots u v p h18 _).symm.trans r4)

/-- A side is used exactly at the offsets of its list. -/
private theorem used_iff {t k : Nat} {q : LatticeHalfEdge} {L : List Nat} (h : ind t 0 q = if k ∈ L then 1 else 0) :
    OnGamma (lapIter t Parity.blank) q ↔ k ∈ L := by
  refine (ind_one_iff t 0 q).symm.trans ?_
  rw [h]
  split
  · next g => exact ⟨fun _ => g, fun _ => rfl⟩
  · next g => exact ⟨fun e => absurd e (by decide), fun e => absurd e g⟩

/-- **The uses of the link U-V.** All of them, by offsets, in terms of E and the actual visit to V at E. The weight of V-J is
not used. -/
theorem f1_uv_offsets (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots) :
    let hit := 0 < visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b)
    ∀ k, k < 18 →
      (OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellU18,pairSide b⟩ ↔ F1UVOffsets18 E hit k) := by
  intro hit k hk
  obtain ⟨LU, LV, L, m⟩ := uv_lists u v hu hv huv h18 h b p hb hc hz E slots hl
  exact (used_iff (m k hk)).trans (lists_iff L k).1.symm

/-! ## The link V-J -/

/-- The only north use of V from the block b is at the offset 0 or 3. -/
private theorem north_early {u v : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h18 : v = u + 18)
    (h : BlankReturnDataEq u v) {b : Rotor} {p : Nat} (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) {E : Nat} {slots : List Nat} (hl : F1LinksAt u p b E slots) :
    ∀ k, 4 ≤ k → k < 18 → aV b (lap18 u p k) < 2 → vn b (lap18 u p k) = 0 := by
  have g1 := (f1_four_uses u v hu hv huv h18 h b p hb hc hz).2.2.1
  have T := (f1_timing u v hu hv huv h18 h b p hb hc hz E slots hl).1.2
  -- the early one
  have early : ∃ j, (j = 0 ∨ j = 3) ∧ aV b (lap18 u p j) < 2 ∧ vn b (lap18 u p j) = 1 := by
    have silentE : visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b) = 0 → ∀ j, (j = 0 ∨ j = 3) → j ≠ E →
        j ∈ slots → ∃ j, (j = 0 ∨ j = 3) ∧ aV b (lap18 u p j) < 2 ∧ vn b (lap18 u p j) = 1 := by
      intro z j hj ne hs
      have rot := (T j hj).mpr (Or.inr ⟨by omega, ne⟩)
      have s := vs_one hl j (by omega) hs
      obtain ⟨a, d⟩ := square_uses hu hv huv h18 h hb hc hz j hj s ((rotorU b _).mp rot)
      exact ⟨j, hj, a, by omega⟩
    have hE : E = 0 ∨ E = 3 := hl.1.imp (fun g => g.1) (fun g => g.1)
    rcases exceptional_uses (f1_exceptional_parity u v hu hv huv h18 h b p hb hc hz E slots hl) with x | ⟨x, y, -⟩
    · rw [← visitV] at x
      rcases hl.1 with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact silentE x 3 (Or.inr rfl) (by omega) (by rw [e']; decide)
      · exact silentE x 0 (Or.inl rfl) (by omega) (by rw [e']; decide)
    · exact ⟨E, hE, y, x⟩
  -- each one contributes to g
  have bit : ∀ t, aV b t < 2 → vn b t = 1 → 0 < lapBit (fun s => rotorOf (lapIter s Parity.blank (cellV18 b)) = b ∧
      OnGamma (lapIter s Parity.blank) ⟨cellV18 b,Side.north⟩) t := fun t a n => by
    rw [lapBit_of (P := fun s => rotorOf (lapIter s Parity.blank (cellV18 b)) = b ∧
      OnGamma (lapIter s Parity.blank) ⟨cellV18 b,Side.north⟩) ⟨(res_table b _).2.1.mpr a, (ind_one_iff t 0 _).mp n⟩]
    exact Nat.one_pos
  obtain ⟨i, -, -, only⟩ := slotSum_one _ 18 ((lapTally_slots u v p h18 (fun s =>
    rotorOf (lapIter s Parity.blank (cellV18 b)) = b ∧
      OnGamma (lapIter s Parity.blank) ⟨cellV18 b,Side.north⟩)).symm.trans g1)
  obtain ⟨j, hj, aj, nj⟩ := early
  have ej := only j (by omega) (bit _ aj nj)
  intro k h4 hk a
  have le : vn b (lap18 u p k) ≤ 1 := ind_le_one _ 0 _
  apply Classical.byContradiction
  intro ne
  have ek := only k hk (bit _ a (by omega))
  omega

/-- **The links for w = 4.** All uses of U-V and V-J, by offsets, in terms of E and the actual visit to V at E. -/
theorem f1_w_four_links (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots) :
    F1WFourLinks18 u p b E := by
  obtain ⟨LU, LV, L, m⟩ := uv_lists u v hu hv huv h18 h b p hb hc hz E slots hl
  have r4 : edgeWeight u v ⟨cellU18,pairSide b⟩ = 4 := (f1_four_uses u v hu hv huv h18 h b p hb hc hz).1
  have w4 : edgeWeight u v ⟨cellV18 b,pairSide b⟩ = 4 := hw
  have rV : edgeWeight u v ⟨cellV18 b,(pairSide b).opposite⟩ = 4 := by
    have e : cross ⟨cellU18,pairSide b⟩ = ⟨cellV18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
    rw [← e, edgeWeight_slots u v p h18]
    exact (slotSum_congr _ _ 18 fun k _ => ind_cross _ 0 _).trans ((edgeWeight_slots u v p h18 _).symm.trans r4)
  have seam := same_symbol huv (cellV18 b) b (by rw [w4, rV])
  have out := (f1_exceptional_parity u v hu hv huv h18 h b p hb hc hz E slots hl).1
  have z := v_lists (a := fun k => aV b (lap18 u p k)) (n := fun k => vn b (lap18 u p k))
    (s := fun k => vs b (lap18 u p k)) (m := fun k => um b (lap18 u p k)) (z := fun k => vo b (lap18 u p k)) hl.1 L
    (fun k => lapV b _) (step_V h18 seam p) (vs_one hl) (vs_zero hl) m (vn_loop hl)
    (north_early hu hv huv h18 h hb hc hz hl) (zero_of out) ((edgeWeight_slots u v p h18 _).symm.trans w4)
  intro k hk
  exact ⟨(used_iff (m k hk)).trans (lists_iff L k).1.symm, (used_iff (z k hk)).trans (lists_iff L k).2.symm⟩

/-- **The schedules for w = 4**: the profile of J and the two links, with the same E, `slots` and L in all statements. -/
theorem f1_w_four_schedules (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4) :
    ∃ E slots L a d n f, F1LinksAt u p b E slots ∧ F1Exceptional18 u p b E ∧
      F1PWitness18 u v b L ∧ F1JLinks18 u v p b E L ∧ F1JUnits18 u v b ∧
      F1WFourJ18 u v b ∧ F1JOrder18 u v p b E L a d n f ∧ F1WFourLinks18 u p b E := by
  obtain ⟨E, slots, L, a, d, n, f, hl, hx, hL, links, units, j, order⟩ :=
    f1_w_four_profile u v hu hv huv h18 h b p hb hc hz hw
  exact ⟨E, slots, L, a, d, n, f, hl, hx, hL, links, units, j, order,
    f1_w_four_links u v hu hv huv h18 h b p hb hc hz hw E slots hl⟩

end TurmiteLean.Highways.PlateauEighteenLap
