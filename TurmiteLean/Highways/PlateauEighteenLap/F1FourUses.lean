import TurmiteLean.Highways.PlateauEighteenLap.F1Bounds
import TurmiteLean.Highways.PlateauRowZero.BetaExchange

/-!
# Four uses of the link U-V when the heavy neighbour has no outward use

**Conditional scope.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return data. The
F1 conclusions are necessary conditions on such a hypothetical pair in the case where the outward weight of X is 0
(`ZeroOut18`). It is not shown that a pair exists or that none does. No periodicity of the
history is assumed, and no stage is evaluated.

**Cells and blocks.** As in `F1Links` and `F1Bounds`, in either physical orientation b: m = `pairSide b` points from
O = (0, 0) to X, the cells U and V lie above O and X, and Z is the neighbour of U on the other side. U pairs its south side
with the side towards Z in the block b and with m in `otherBlock b`. V pairs its south side with m, its outward side, in the
block b and with the side towards U in `otherBlock b`. r, q, w are the weights of the links U-V, U-Z, V-J, and t, g are the
tallies of `F1Bounds`. Offsets k refer to `lap18 u p k` and are not stages.

**Results.**
* `lap18_symbol_step_near_visit`: at any cell that is visited at one of the next three offsets, the symbol advances by the
  visit count from one offset to the next, also from v - 1 to u.
* `f1_timing`: the uses of the link U-V at the offsets 0, 1, 2, 3 and the block of U at 0 and 3, in terms of whether V is
  visited at the exceptional offset E (`F1Timing18`), and t = 1. Which alternative holds is left open.
* `f1_no_five`: r is not 5.
* `f1_four_uses`: r = 4, t = 1, g = 1, q is 3 or 4, and 3 ≤ w ≤ 5. The values of q and w are not determined.
* `f1_single_visit`: P has exactly the single visit described by `F1Single18`.

**Argument.** A cell on the return mask is not visited at u, u + 1, u + 2. So a visit soon after the cut shows that the
symbol there is the same at u and v. This gives the symbol steps of U and V between the offsets 0 and 3, and with the south
uses, the exceptional lap and the square they determine the links. If r = 5, then q = 4 and U uses the link U-Z at all of
0, 3, 10, 11. At U and at V the label difference is 1 on the link U-V and 0 on the south side. So both cells are on the
return mask, start at u in the block b, and are silent for three laps. This leaves two places for u in each table. The
nine units of U make its symbol odd at v, and each place contradicts that or the blocks of U and V at a later visit.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The uses of the link U-V at the offsets 0, 1, 2, 3 and the block of U at the offsets 0 and 3, according to whether V is
visited at the exceptional offset E. -/
def F1Timing18 (u p : Nat) (b : Rotor) (E : Nat) : Prop :=
  let e := 0 < visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b)
  let link := fun k => OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellU18,pairSide b⟩
  (∀ k, k < 4 →
    (link k ↔ (e ∧ (k = 0 ∨ k = 3)) ∨ (¬ e ∧
      ((E = 0 ∧ (k = 2 ∨ k = 3)) ∨ (E = 3 ∧ (k = 0 ∨ k = 1)))))) ∧
  (∀ k, (k = 0 ∨ k = 3) →
    (rotorOf (lapIter (lap18 u p k) Parity.blank cellU18) = otherBlock b ↔
      (e ∧ k = E) ∨ (¬ e ∧ k ≠ E)))

/-! ## The symbol step before a visit -/

/-- **The symbol step before a visit.** If x is visited at one of the next three offsets, its symbol advances by the visit
count from the offset k to the next, also from v - 1 to u. -/
theorem lap18_symbol_step_near_visit (u v p : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h18 : v = u+18) (h : BlankReturnDataEq u v) (x : Cell) (k j : Nat)
    (hj : 1 ≤ j ∧ j ≤ 3)
    (hvis : 0 < visitCount (lapIter (lap18 u p (k+j)) Parity.blank) x) :
    lapIter (lap18 u p (k+1)) Parity.blank x = lapIter (lap18 u p k) Parity.blank x +
      increment (visitCount (lapIter (lap18 u p k) Parity.blank) x) := by
  rw [lap18_succ u v p k h18]
  split
  · next e =>
    have hm : ¬ returnMask u v x := by
      intro hm
      have z0 := returnMask_visitCount_zero u v hu hv h x hm
      have z1 := returnMask_visitCount_one_zero u v hu hv h x hm
      have z2 := returnMask_visitCount_two_zero u v hu hv h x hm
      have at_j : lap18 u p (k+j) = u + (j-1) := by
        unfold lap18 at e ⊢
        omega
      rw [at_j] at hvis
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
      · exact Nat.ne_of_gt hvis z0
      · exact Nat.ne_of_gt hvis z1
      · exact Nat.ne_of_gt hvis z2
    have join : lapIter v Parity.blank x = lapIter u Parity.blank x := by
      rw [field_eq_toggle u v hu hv h]
      exact toggleOn_of_not _ hm
    rw [← join, ← e]
    exact symbol_step _ 0 _
  · exact symbol_step _ 0 _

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

/-! ### Consequences for residues and uses, by arithmetic only -/

private theorem lap_south {a n s m z : Nat} (h : Lap a n s m z) (hs : s = 1) (hm : m = 0) : a < 2 := by
  unfold Lap at h; omega

private theorem lap_north {a n s m z : Nat} (h : Lap a n s m z) (hs : s = 0) (hz : z = 1) : 2 ≤ a ∧ n = 1 := by
  unfold Lap at h; omega

private theorem lap_silent {a n s m z : Nat} (h : Lap a n s m z) (hm : m = 0) (hz : z = 0) : n + s = 0 := by
  unfold Lap at h; omega

private theorem lap_double {a n s m z : Nat} (h : Lap a n s m z) (hm : m = 1) (hz : z = 1) : n + s = 2 ∧ a % 2 = 0 := by
  unfold Lap at h; omega

/-- V with E = 0 and no visit at 0. -/
private theorem v_late {c2 n2 s2 m2 o2 c3 n3 s3 m3 o3 : Nat} (h2 : Lap c2 n2 s2 m2 o2) (h3 : Lap c3 n3 s3 m3 o3)
    (e2 : s2 = 1) (st : c3 = (c2 + (n2 + s2)) % 4) (hc : c3 < 2) (d : n3 + s3 = 2) : m2 = 1 ∧ m3 = 1 := by
  unfold Lap at h2 h3
  have : c3 = 0 := by omega
  have : 2 ≤ c2 := by omega
  omega

/-- V with E = 0 and a visit at 0. -/
private theorem v_early {c0 n0 s0 m0 o0 c1 n1 s1 c2 n2 s2 m2 o2 c3 n3 s3 m3 o3 : Nat} (h0 : Lap c0 n0 s0 m0 o0)
    (h2 : Lap c2 n2 s2 m2 o2) (h3 : Lap c3 n3 s3 m3 o3) (v0 : n0 = 1) (r0 : c0 < 2) (p0 : c0 % 2 = 0) (e0 : s0 = 0)
    (e1 : n1 = 0 ∧ s1 = 0) (e2 : s2 = 1) (e3 : s3 = 1) (t1 : c1 = (c0 + (n0 + s0)) % 4) (t2 : c2 = (c1 + (n1 + s1)) % 4)
    (t3 : c3 = (c2 + (n2 + s2)) % 4) : m0 = 1 ∧ m2 = 0 ∧ m3 = 1 ∧ 2 ≤ c3 := by
  have i2 : c2 = 1 := by omega
  clear t1 t2
  unfold Lap at h0 h2 h3
  have i3 : c3 = 2 := by omega
  omega

/-- V with E = 3 and a double visit at 0 from the block b. -/
private theorem v_double {c0 n0 s0 m0 o0 c1 n1 s1 m1 o1 : Nat} (h0 : Lap c0 n0 s0 m0 o0) (h1 : Lap c1 n1 s1 m1 o1)
    (e1 : s1 = 1) (hc : c0 < 2) (d : n0 + s0 = 2) (t1 : c1 = (c0 + (n0 + s0)) % 4) : m0 = 1 ∧ m1 = 1 := by
  unfold Lap at h0 h1
  have : c0 = 0 := by omega
  have : c1 = 2 := by omega
  omega

/-- V with E = 3 and a visit at 3. -/
private theorem v_last {c0 n0 s0 m0 o0 c1 n1 s1 m1 o1 c2 n2 s2 c3 n3 s3 m3 o3 : Nat} (h0 : Lap c0 n0 s0 m0 o0)
    (h1 : Lap c1 n1 s1 m1 o1) (h3 : Lap c3 n3 s3 m3 o3) (v3 : n3 = 1) (r3 : c3 < 2) (p3 : c3 % 2 = 1)
    (e0 : s0 = 1) (e1 : s1 = 1) (e2 : n2 = 0 ∧ s2 = 0) (t1 : c1 = (c0 + (n0 + s0)) % 4)
    (t2 : c2 = (c1 + (n1 + s1)) % 4) (t3 : c3 = (c2 + (n2 + s2)) % 4) : m0 = 1 ∧ m1 = 0 ∧ m3 = 1 ∧ 2 ≤ c0 := by
  have i2 : c2 = 1 := by unfold Lap at h1; omega
  clear t3
  unfold Lap at h0 h1 h3
  have i1 : c1 = 0 := by omega
  have i0 : 2 ≤ c0 := by omega
  omega

private theorem visitU (t : Nat) : visitCount (lapIter t Parity.blank) cellU18 = un t + us t := (ind_ns t 0 _).symm

private theorem visitV (b : Rotor) (t : Nat) : visitCount (lapIter t Parity.blank) (cellV18 b) = vn b t + vs b t :=
  (ind_ns t 0 _).symm

private theorem link_iff (b : Rotor) (t : Nat) :
    OnGamma (lapIter t Parity.blank) ⟨cellU18,pairSide b⟩ ↔ um b t = 1 := (ind_one_iff t 0 _).symm

private theorem rotorU (b : Rotor) (t : Nat) :
    rotorOf (lapIter t Parity.blank cellU18) = otherBlock b ↔ 2 ≤ aU b t := (res_table b _).2.2.1

/-- The ordinary step of U and V from one lap to the next. -/
private theorem step_abs (b : Rotor) (t : Nat) :
    aU b (t+1) = (aU b t + (un t + us t)) % 4 ∧ aV b (t+1) = (aV b t + (vn b t + vs b t)) % 4 := by
  rw [← visitU, ← visitV]
  have eU : lapIter (t+1) Parity.blank cellU18 = _ := symbol_step t 0 cellU18
  have eV : lapIter (t+1) Parity.blank (cellV18 b) = _ := symbol_step t 0 (cellV18 b)
  constructor
  · show res b _ = _
    rw [eU]
    exact res_visit b _ _ _
  · show res b _ = _
    rw [eV]
    exact res_visit b _ _ _

/-! ## The contribution of one lap to t -/

/-- The contribution of the lap t to `t18`. -/
private noncomputable def bit (b : Rotor) (t : Nat) : Nat :=
  lapBit (fun s => rotorOf (lapIter s Parity.blank cellU18) = otherBlock b ∧
    OnGamma (lapIter s Parity.blank) ⟨cellU18,Side.south⟩) t

private theorem bit_val (b : Rotor) (t : Nat) :
    (us t = 1 → 2 ≤ aU b t → bit b t = 1) ∧ (aU b t < 2 → bit b t = 0) ∧ (us t = 0 → bit b t = 0) := by
  refine ⟨fun s a => lapBit_of ⟨(rotorU b t).mpr a, (ind_one_iff t 0 _).mp s⟩, fun a => lapBit_of_not fun g => ?_,
    fun s => lapBit_of_not fun g => (ind_zero_iff t 0 _).mp s g.2⟩
  have := (rotorU b t).mp g.1
  omega

/-- Only the offsets 0 and 3 contribute to t. -/
private theorem t_bits {u v p : Nat} {b : Rotor} {E : Nat} {slots : List Nat} (h18 : v = u + 18)
    (hl : F1LinksAt u p b E slots) : t18 u v b = bit b (lap18 u p 0) + bit b (lap18 u p 3) := by
  have z : ∀ k, k < 18 → k ≠ 0 → k ≠ 3 → bit b (lap18 u p k) = 0 := fun k hk h0 h3 =>
    (bit_val b _).2.2 (zero_of fun g => by have := (hl.2 k hk).1.mp g; omega)
  have e : t18 u v b = slotSum (fun k => bit b (lap18 u p k)) 18 := lapTally_slots u v p h18 _
  have x : slotSum (fun k => bit b (lap18 u p k)) 18 =
      0 + bit b (lap18 u p 0) + bit b (lap18 u p 1) + bit b (lap18 u p 2) + bit b (lap18 u p 3) + bit b (lap18 u p 4) +
      bit b (lap18 u p 5) + bit b (lap18 u p 6) + bit b (lap18 u p 7) + bit b (lap18 u p 8) + bit b (lap18 u p 9) +
      bit b (lap18 u p 10) + bit b (lap18 u p 11) + bit b (lap18 u p 12) + bit b (lap18 u p 13) + bit b (lap18 u p 14) +
      bit b (lap18 u p 15) + bit b (lap18 u p 16) + bit b (lap18 u p 17) := rfl
  rw [e, x, z 1, z 2, z 4, z 5, z 6, z 7, z 8, z 9, z 10, z 11, z 12, z 13, z 14, z 15, z 16, z 17] <;> omega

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

/-- The step of U and V from the offset k when the cell is visited at one of the next three offsets. -/
private theorem step_near {u v p : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (k j : Nat) (hj : 1 ≤ j ∧ j ≤ 3) :
    (us (lap18 u p (k+j)) = 1 →
      aU b (lap18 u p (k+1)) = (aU b (lap18 u p k) + (un (lap18 u p k) + us (lap18 u p k))) % 4) ∧
    (vs b (lap18 u p (k+j)) = 1 →
      aV b (lap18 u p (k+1)) = (aV b (lap18 u p k) + (vn b (lap18 u p k) + vs b (lap18 u p k))) % 4) := by
  rw [← visitU, ← visitV]
  constructor
  · intro g
    have e := lap18_symbol_step_near_visit u v p hu hv h18 h cellU18 k j hj (by rw [visitU]; omega)
    show res b _ = _
    rw [e]
    exact res_visit b _ _ _
  · intro g
    have e := lap18_symbol_step_near_visit u v p hu hv h18 h (cellV18 b) k j hj (by rw [visitV]; omega)
    show res b _ = _
    rw [e]
    exact res_visit b _ _ _

/-! ## The offsets 0, 1, 2, 3 -/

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

/-- The links and the block of U at the offsets 0, 1, 2, 3, in terms of the visits n to V at E. -/
private def Window (E n m0 m1 m2 m3 a0 a3 : Nat) : Prop :=
  (0 < n ∧ m0 = 1 ∧ m1 = 0 ∧ m2 = 0 ∧ m3 = 1 ∧ (E = 0 ∧ 2 ≤ a0 ∧ a3 < 2 ∨ E = 3 ∧ a0 < 2 ∧ 2 ≤ a3)) ∨
  (n = 0 ∧ (E = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 1 ∧ m3 = 1 ∧ a0 < 2 ∧ 2 ≤ a3 ∨
    E = 3 ∧ m0 = 1 ∧ m1 = 1 ∧ m2 = 0 ∧ m3 = 0 ∧ 2 ≤ a0 ∧ a3 < 2))

private theorem window (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots) :
    Window E (vn b (lap18 u p E) + vs b (lap18 u p E)) (um b (lap18 u p 0)) (um b (lap18 u p 1)) (um b (lap18 u p 2))
      (um b (lap18 u p 3)) (aU b (lap18 u p 0)) (aU b (lap18 u p 3)) ∧ t18 u v b = 1 := by
  have T : 1 ≤ t18 u v b := (f1_bounds u v hu hv huv h18 h b p hb hc hz).2.2.2.2.2.2.2.1
  rw [t_bits h18 hl] at T ⊢
  have x2 := exceptional_uses (f1_exceptional_parity u v hu hv huv h18 h b p hb hc hz E slots hl)
  have s0 := us_one hl 0 (Or.inl rfl)
  have s3 := us_one hl 3 (Or.inr rfl)
  obtain ⟨p0, q0, -⟩ := bit_val b (lap18 u p 0)
  obtain ⟨p3, q3, -⟩ := bit_val b (lap18 u p 3)
  -- if U is in the block b at one of the offsets 0 and 3, it is in the other block at the other one
  have or3 : aU b (lap18 u p 0) < 2 → 2 ≤ aU b (lap18 u p 3) := fun a => Nat.le_of_not_lt fun c => by
    rw [q0 a, q3 c] at T
    exact absurd T (by decide)
  have or0 : aU b (lap18 u p 3) < 2 → 2 ≤ aU b (lap18 u p 0) := fun a => Nat.le_of_not_lt fun c => by
    rw [q0 c, q3 a] at T
    exact absurd T (by decide)
  have fin0 : aU b (lap18 u p 0) < 2 → bit b (lap18 u p 0) + bit b (lap18 u p 3) = 1 := fun a => by
    rw [q0 a, p3 s3 (or3 a)]
  have fin3 : aU b (lap18 u p 3) < 2 → bit b (lap18 u p 0) + bit b (lap18 u p 3) = 1 := fun a => by
    rw [q3 a, p0 s0 (or0 a)]
  clear p0 q0 p3 q3 T
  have U0 := lapU b (lap18 u p 0)
  have U3 := lapU b (lap18 u p 3)
  have V0 := lapV b (lap18 u p 0)
  have V1 := lapV b (lap18 u p 1)
  have V2 := lapV b (lap18 u p 2)
  have V3 := lapV b (lap18 u p 3)
  rcases hl.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have o0 := vs_zero hl 0 (by decide) (by decide)
    have o1 := vs_zero hl 1 (by decide) (by decide)
    have o2 := vs_one hl 2 (by decide) (by decide)
    have o3 := vs_one hl 3 (by decide) (by decide)
    have l1 := vn_loop hl 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have m1 := um_zero hl 1 (by decide) (by decide) (by decide)
    have sq := square_uses hu hv huv h18 h hb hc hz 3 (Or.inr rfl) o3
    have c1 := (step_near (p := p) hu hv h18 h b 0 3 (by decide)).2 o3
    have c2 := (step_near (p := p) hu hv h18 h b 1 2 (by decide)).2 o3
    have c3 := (step_near (p := p) hu hv h18 h b 2 1 (by decide)).2 o3
    rcases x2 with x2 | ⟨x2, x3, x4⟩
    · -- V is not visited at 0: U is in the other block at 3, and V is in the other block at 2
      have m0 : um b (lap18 u p 0) = 0 := by unfold Lap at V0; omega
      have a0 := lap_south U0 s0 m0
      obtain ⟨r, d⟩ := sq (or3 a0)
      obtain ⟨m2, m3⟩ := v_late V2 V3 o2 c3 r d
      exact ⟨Or.inr ⟨x2, Or.inl ⟨rfl, m0, m1, m2, m3, a0, or3 a0⟩⟩, fin0 a0⟩
    · -- V is visited once at 0 and once at 2, and is in the other block at 3
      obtain ⟨m0, m2, m3, d3⟩ := v_early V0 V2 V3 x2 x3 x4 o0 ⟨l1, o1⟩ o2 o3 c1 c2 c3
      have a3 : aU b (lap18 u p 3) < 2 := Nat.lt_of_not_le fun c => Nat.not_lt_of_le d3 (sq c).1
      exact ⟨Or.inl ⟨by rw [x2, o0]; decide, m0, m1, m2, m3, Or.inl ⟨rfl, or0 a3, a3⟩⟩, fin3 a3⟩
  · have o0 := vs_one hl 0 (by decide) (by decide)
    have o1 := vs_one hl 1 (by decide) (by decide)
    have o2 := vs_zero hl 2 (by decide) (by decide)
    have o3 := vs_zero hl 3 (by decide) (by decide)
    have o4 := vs_one hl 4 (by decide) (by decide)
    have l2 := vn_loop hl 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have m2 := um_zero hl 2 (by decide) (by decide) (by decide)
    have sq := square_uses hu hv huv h18 h hb hc hz 0 (Or.inl rfl) o0
    have c1 := (step_near (p := p) hu hv h18 h b 0 1 (by decide)).2 o1
    have c2 := (step_near (p := p) hu hv h18 h b 1 3 (by decide)).2 o4
    have c3 := (step_near (p := p) hu hv h18 h b 2 2 (by decide)).2 o4
    rcases x2 with x2 | ⟨x2, x3, x4⟩
    · -- V is not visited at 3: U is in the other block at 0, and V is in the other block at 1
      have m3 : um b (lap18 u p 3) = 0 := by unfold Lap at V3; omega
      have a3 := lap_south U3 s3 m3
      obtain ⟨r, d⟩ := sq (or0 a3)
      obtain ⟨m0, m1⟩ := v_double V0 V1 o1 r d c1
      exact ⟨Or.inr ⟨x2, Or.inr ⟨rfl, m0, m1, m2, m3, or0 a3, a3⟩⟩, fin3 a3⟩
    · -- V is visited once at 3 and once at 1, and is in the other block at 0
      obtain ⟨m0, m1, m3, d0⟩ := v_last V0 V1 V3 x2 x3 x4 o0 o1 ⟨l2, o2⟩ c1 c2 c3
      have a0 : aU b (lap18 u p 0) < 2 := Nat.lt_of_not_le fun c => Nat.not_lt_of_le d0 (sq c).1
      exact ⟨Or.inl ⟨by rw [x2, o3]; decide, m0, m1, m2, m3, Or.inr ⟨rfl, a0, or3 a0⟩⟩, fin0 a0⟩

/-- **The timing** of the link U-V at the offsets 0, 1, 2, 3, and exactly one south use of U from the other block. -/
theorem f1_timing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots) :
    F1Timing18 u p b E ∧ t18 u v b = 1 := by
  obtain ⟨W, T⟩ := window u v hu hv huv h18 h b p hb hc hz E slots hl
  refine ⟨?_, T⟩
  unfold Window at W
  unfold F1Timing18
  simp only [link_iff, visitV, rotorU]
  constructor
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    rcases hk with rfl | rfl <;> omega

/-! ## The exclusion of five uses -/

/-- If the weights of a side s and of the south side of x have different parities, then x is on the return mask, and at u the
side s is not paired with south. -/
private theorem masked_of_weights {u v : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (x : Cell) (s : Side) (h1 : edgeWeight u v ⟨x,s⟩ % 2 = 1) (h0 : edgeWeight u v ⟨x,Side.south⟩ % 2 = 0) :
    returnMask u v x ∧ (tiling (lapIter u Parity.blank) x).mate Side.south ≠ s := by
  have hδ := labelDifference_admissible u v hu hv h
  have ne : labelDifference u v ⟨x,s⟩ ≠ labelDifference u v ⟨x,Side.south⟩ := by
    intro e
    have e' := congrArg Fin.val e
    rw [delta_val, delta_val] at e'
    have w1 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨x,s⟩
    have w2 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨x,Side.south⟩
    omega
  refine ⟨betaExchange_changeMask_of_sides_ne hδ x s Side.south ne, fun e => ne ?_⟩
  have a : labelDifference u v ⟨x,(tiling (lapIter u Parity.blank) x).mate Side.south⟩ =
    labelDifference u v ⟨x,Side.south⟩ := hδ.arc_constant ⟨x,Side.south⟩
  rwa [e] at a

private theorem res_odd : ∀ (b : Rotor) (a c : Symbol), res b a < 2 → res b c < 2 → c.val = (a.val + 1) % 4 →
    res b c % 2 = 1 := by
  intro b
  cases b <;> decide

/-- What r = 5 forces at u: U and V are silent on the laps u, u + 1, u + 2 and still in the block b after them, the symbol of
U is odd at v, and the link U-Z is used at 3, 10 and 11. -/
private def FiveStart (u v p : Nat) (b : Rotor) : Prop :=
  (∀ i, i < 3 → un (u+i) + us (u+i) = 0 ∧ vn b (u+i) + vs b (u+i) = 0) ∧
  aU b (u+3) < 2 ∧ aV b (u+3) < 2 ∧ aU b v % 2 = 1 ∧
  uz b (lap18 u p 3) = 1 ∧ uz b (lap18 u p 10) = 1 ∧ uz b (lap18 u p 11) = 1

/-- Both cells are masked, from the weights 5, 4 and 2 at U and 5 and 6 at V. -/
private theorem start_of_weights {u v : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (b : Rotor) (rU : edgeWeight u v ⟨cellU18,pairSide b⟩ = 5) (zU : edgeWeight u v ⟨cellU18,(pairSide b).opposite⟩ = 4)
    (sU : edgeWeight u v ⟨cellU18,Side.south⟩ = 2) (rV : edgeWeight u v ⟨cellV18 b,(pairSide b).opposite⟩ = 5)
    (sV : edgeWeight u v ⟨cellV18 b,Side.south⟩ = 6) :
    (∀ i, i < 3 → un (u+i) + us (u+i) = 0 ∧ vn b (u+i) + vs b (u+i) = 0) ∧
    aU b (u+3) < 2 ∧ aV b (u+3) < 2 ∧ aU b v % 2 = 1 := by
  obtain ⟨mU, nU⟩ := masked_of_weights hu hv huv h cellU18 (pairSide b) (by rw [rU]) (by rw [sU])
  obtain ⟨mV, nV⟩ := masked_of_weights hu hv huv h (cellV18 b) (pairSide b).opposite (by rw [rV]) (by rw [sV])
  have startU : aU b u < 2 := by
    refine Nat.lt_of_not_le fun g => nU ?_
    rw [tiling_apply, (rotorU b u).mpr g]
    cases b <;> decide
  have startV : aV b u < 2 := by
    refine Nat.lt_of_not_le fun g => nV ?_
    rw [tiling_apply, (res_table b _).2.2.1.mpr g]
    cases b <;> decide
  have silent : ∀ i, i < 3 → un (u+i) + us (u+i) = 0 ∧ vn b (u+i) + vs b (u+i) = 0 := by
    intro i hi
    rw [← visitU, ← visitV]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact ⟨returnMask_visitCount_zero u v hu hv h _ mU, returnMask_visitCount_zero u v hu hv h _ mV⟩
    · exact ⟨returnMask_visitCount_one_zero u v hu hv h _ mU, returnMask_visitCount_one_zero u v hu hv h _ mV⟩
    · exact ⟨returnMask_visitCount_two_zero u v hu hv h _ mU, returnMask_visitCount_two_zero u v hu hv h _ mV⟩
  have keep : ∀ i, i ≤ 3 → aU b (u+i) < 2 ∧ aV b (u+i) < 2 := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨startU, startV⟩
    | succ i ih =>
      intro hi
      obtain ⟨g1, g2⟩ := ih (by omega)
      obtain ⟨z1, z2⟩ := silent i (by omega)
      obtain ⟨e1, e2⟩ := step_abs b (u+i)
      rw [z1] at e1
      rw [z2] at e2
      have e1' : aU b (u+(i+1)) = _ := e1
      have e2' : aV b (u+(i+1)) = _ := e2
      rw [e1', e2']
      omega
  refine ⟨silent, (keep 3 (Nat.le_refl 3)).1, (keep 3 (Nat.le_refl 3)).2, ?_⟩
  -- the nine units of U make the symbol odd at v
  have tot : ∀ t, blankVisitTotal t cellU18 =
      countAt t ⟨cellU18,pairSide b⟩ + countAt t ⟨cellU18,(pairSide b).opposite⟩ := by
    intro t
    have e := blankVisitTotal_eq_count t cellU18
    cases b
    · exact e.trans (Nat.add_comm _ _)
    · exact e
  have same : aU b v < 2 := by
    refine Nat.lt_of_not_le fun g => ?_
    have k := (rotorU b v).mpr g
    rw [h.2.1 cellU18] at k
    exact Nat.not_lt_of_le ((rotorU b u).mp k) startU
  refine res_odd b (lapIter u Parity.blank cellU18) _ startU same ?_
  rw [blank_symbol_val_eq_visitTotal_mod_four, blank_symbol_val_eq_visitTotal_mod_four, tot, tot]
  have w1 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨cellU18,pairSide b⟩
  have w2 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨cellU18,(pairSide b).opposite⟩
  rw [rU] at w1
  rw [zU] at w2
  omega

private theorem five_start {u v p : Nat} {b : Rotor} {E : Nat} {slots : List Nat} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v) (hl : F1LinksAt u p b E slots)
    (r5 : r18 u v b = 5) (q4 : q18 u v b = 4) : FiveStart u v p b := by
  -- the link U-Z is saturated
  have eq : q18 u v b = slotSum (fun k => uz b (lap18 u p k)) 18 := edgeWeight_slots u v p h18 _
  have four : slotSum (fun k => if k ∈ [0,3,10,11] then 1 else 0) 18 = 4 := by decide
  have sat := slotSum_saturated (fun k => uz b (lap18 u p k)) (fun k => if k ∈ [0,3,10,11] then 1 else 0) 18
    (fun k hk => by
      show uz b (lap18 u p k) ≤ if k ∈ [0,3,10,11] then 1 else 0
      by_cases g : k ∈ [0,3,10,11]
      · rw [ite_eq_left g]; exact ind_le_one _ 0 _
      · rw [uz_zero hl k hk g]; exact Nat.zero_le _) (by rw [four, ← eq, q4]; exact Nat.le_refl 4)
  -- the south weights
  have sU : edgeWeight u v ⟨cellU18,Side.south⟩ = 2 := by
    rw [edgeWeight_slots u v p h18]
    refine (slotSum_congr _ (fun k => if k = 0 ∨ k = 3 then 1 else 0) 18 fun k hk => ?_).trans (by decide)
    show us (lap18 u p k) = if k = 0 ∨ k = 3 then 1 else 0
    by_cases g : k = 0 ∨ k = 3
    · rw [ite_eq_left g]; exact us_one hl k g
    · rw [ite_eq_right g]; exact us_zero hl k hk (fun e => g (Or.inl e)) (fun e => g (Or.inr e))
  have sV : edgeWeight u v ⟨cellV18 b,Side.south⟩ = 6 := by
    rw [edgeWeight_slots u v p h18]
    refine (slotSum_congr _ (fun k => if k ∈ slots then 1 else 0) 18 fun k hk => ?_).trans
      (by rcases hl.1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide)
    show vs b (lap18 u p k) = if k ∈ slots then 1 else 0
    by_cases g : k ∈ slots
    · rw [ite_eq_left g]; exact vs_one hl k hk g
    · rw [ite_eq_right g]; exact vs_zero hl k hk g
  have rV : edgeWeight u v ⟨cellV18 b,(pairSide b).opposite⟩ = 5 := by
    have e : cross ⟨cellU18,pairSide b⟩ = ⟨cellV18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
    rw [← e, edgeWeight_slots u v p h18]
    exact (slotSum_congr _ _ 18 fun k _ => ind_cross _ 0 _).trans ((edgeWeight_slots u v p h18 _).symm.trans r5)
  obtain ⟨f1, f2, f3, f4⟩ := start_of_weights hu hv huv h b r5 q4 sU rV sV
  exact ⟨f1, f2, f3, f4, sat 3 (by decide), sat 10 (by decide), sat 11 (by decide)⟩

/-- The places c of u, for E = 0, for which c, c + 1, c + 2 avoid the offsets 0, 3, 8, 11 and 16 modulo 18. -/
private theorem place_zero (c : Nat) (hc : c < 18) (oc : c % 2 = 1) (h0 : 3 ≤ (18 - c + 0) % 18)
    (h3 : 3 ≤ (18 - c + 3) % 18) (h8 : 3 ≤ (18 - c + 8) % 18) (h11 : 3 ≤ (18 - c + 11) % 18)
    (h16 : 3 ≤ (18 - c + 16) % 18) : c = 5 ∨ c = 13 := by
  rcases (show c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 9 ∨ c = 11 ∨ c = 13 ∨ c = 15 ∨ c = 17 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The places c of u, for E = 3, for which c, c + 1, c + 2 avoid the offsets 0, 3, 5, 11 and 13 modulo 18. -/
private theorem place_three (c : Nat) (hc : c < 18) (oc : c % 2 = 1) (h0 : 3 ≤ (18 - c + 0) % 18)
    (h3 : 3 ≤ (18 - c + 3) % 18) (h5 : 3 ≤ (18 - c + 5) % 18) (h11 : 3 ≤ (18 - c + 11) % 18)
    (h13 : 3 ≤ (18 - c + 13) % 18) : c = 7 ∨ c = 15 := by
  rcases (show c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 9 ∨ c = 11 ∨ c = 13 ∨ c = 15 ∨ c = 17 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **Five uses are impossible.** -/
theorem f1_no_five (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    r18 u v b ≠ 5 := by
  intro r5
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  obtain ⟨W, T⟩ := window u v hu hv huv h18 h b p hb hc hz E slots hl
  have q4 : q18 u v b = 4 := by
    have k := f1_bounds u v hu hv huv h18 h b p hb hc hz
    unfold F1Bounds18 at k
    dsimp only at k
    omega
  obtain ⟨silent, keepU, keepV, odd, z3, z10, z11⟩ := five_start hu hv huv h18 h hl r5 q4
  -- the place c of u among the offsets
  obtain ⟨-, win, sur⟩ := lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1
  obtain ⟨c, hc18, ec, -⟩ := sur u (Nat.le_refl u) huv
  have oc : c % 2 = 1 := by rw [← (win c hc18).2.2, ec]; exact hu
  have pc : p - u = 18 - c := by
    have i1 := hc.1
    have i2 := hc.2.1
    have i3 : (p - u + c) % 18 = 0 := by unfold lap18 at ec; omega
    omega
  have at_k : ∀ k, lap18 u p k = u + (18 - c + k) % 18 := fun k => by unfold lap18; rw [pc]
  have busyU : ∀ k, un (lap18 u p k) + us (lap18 u p k) ≠ 0 → 3 ≤ (18 - c + k) % 18 := fun k g =>
    Nat.le_of_not_lt fun l => g (by rw [at_k]; exact (silent _ l).1)
  have busyV : ∀ k, vs b (lap18 u p k) = 1 → 3 ≤ (18 - c + k) % 18 := fun k g =>
    Nat.le_of_not_lt fun l => by
      have z := (silent _ l).2
      rw [← at_k, g] at z
      exact absurd z (Nat.succ_ne_zero _)
  obtain ⟨b10, n10⟩ := lap_north (lapU b (lap18 u p 10)) (us_zero hl 10 (by decide) (by decide) (by decide)) z10
  obtain ⟨b11, n11⟩ := lap_north (lapU b (lap18 u p 11)) (us_zero hl 11 (by decide) (by decide) (by decide)) z11
  have y10 := us_zero hl 10 (by decide) (by decide) (by decide)
  have y11 := us_zero hl 11 (by decide) (by decide) (by decide)
  have B0 := busyU 0 (by rw [us_one hl 0 (Or.inl rfl)]; exact Nat.succ_ne_zero _)
  have B3 := busyU 3 (by rw [us_one hl 3 (Or.inr rfl)]; exact Nat.succ_ne_zero _)
  have B11 := busyU 11 (by rw [n11, y11]; decide)
  have ev : v = u + 17 + 1 := h18
  have last := (step_abs b (u+17)).1
  rw [← ev] at last
  rcases hl.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have B8 := busyV 8 (vs_one hl 8 (by decide) (by decide))
    have B16 := busyV 16 (vs_one hl 16 (by decide) (by decide))
    rcases place_zero c hc18 oc B0 B3 B8 B11 B16 with rfl | rfl
    · -- U is double at the offset 3 and silent at 4, so its symbol at v is even
      have L3 : lap18 u p 3 = u + 16 := at_k 3
      have L4 : lap18 u p 4 = u + 17 := at_k 4
      have m3 : um b (lap18 u p 3) = 1 := by unfold Window at W; omega
      obtain ⟨d3, e3⟩ := lap_double (lapU b (lap18 u p 3)) m3 z3
      have d4 := lap_silent (lapU b (lap18 u p 4)) (um_zero hl 4 (by decide) (by decide) (by decide))
        (uz_zero hl 4 (by decide) (by decide))
      have s3 : aU b (u+17) = _ := (step_abs b (u+16)).1
      rw [L3] at d3 e3
      rw [L4] at d4
      rw [d3] at s3
      rw [d4] at last
      omega
    · -- U is single at 10 and 11 from the other block and silent at 12, so its symbol at v is even
      have L10 : lap18 u p 10 = u + 15 := at_k 10
      have L11 : lap18 u p 11 = u + 16 := at_k 11
      have L12 : lap18 u p 12 = u + 17 := at_k 12
      have d12 := lap_silent (lapU b (lap18 u p 12)) (um_zero hl 12 (by decide) (by decide) (by decide))
        (uz_zero hl 12 (by decide) (by decide))
      have s10 : aU b (u+16) = _ := (step_abs b (u+15)).1
      have s11 : aU b (u+17) = _ := (step_abs b (u+16)).1
      have f10 : aU b (u+15) < 4 := (lapU b (u+15)).1
      rw [L10] at n10 y10 b10
      rw [L11] at n11 y11 b11
      rw [L12] at d12
      rw [n10, y10] at s10
      rw [n11, y11] at s11
      rw [d12] at last
      omega
  · have B5 := busyV 5 (vs_one hl 5 (by decide) (by decide))
    have B13 := busyV 13 (vs_one hl 13 (by decide) (by decide))
    rcases place_three c hc18 oc B0 B3 B5 B11 B13 with rfl | rfl
    · -- U is silent from 7 to 9 and still in the block b at 10
      have L10 : lap18 u p 10 = u + 3 := at_k 10
      rw [L10] at b10
      exact Nat.not_lt_of_le b10 keepU
    · -- U and V are silent from 15 to 17 and still in the block b at 0
      have L0 : lap18 u p 0 = u + 3 := at_k 0
      rw [← L0] at keepU keepV
      have o0 := vs_one hl 0 (by decide) (by decide)
      have o1 := vs_one hl 1 (by decide) (by decide)
      have m : um b (lap18 u p 0) = 1 ∧ um b (lap18 u p 1) = 0 := by unfold Window at W; omega
      have V0 := lapV b (lap18 u p 0)
      have n0 : vn b (lap18 u p 0) = 1 := (V0.2.2.2.1 keepV).2.symm.trans m.1
      have k := v_double V0 (lapV b (lap18 u p 1)) o1 keepV (by rw [n0, o0])
        ((step_near (p := p) hu hv h18 h b 0 1 (by decide)).2 o1)
      exact absurd (k.2.symm.trans m.2) (by decide)

/-! ## The final statements -/

/-- **Four uses.** The weights r, t and g are determined, and q and w are bounded. -/
theorem f1_four_uses (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    r18 u v b = 4 ∧ t18 u v b = 1 ∧ g18 u v b = 1 ∧
    (q18 u v b = 3 ∨ q18 u v b = 4) ∧ 3 ≤ w18 u v b ∧ w18 u v b ≤ 5 := by
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  have T := (f1_timing u v hu hv huv h18 h b p hb hc hz E slots hl).2
  have n5 := f1_no_five u v hu hv huv h18 h b p hb hc hz
  have B := f1_bounds u v hu hv huv h18 h b p hb hc hz
  unfold F1Bounds18 at B
  dsimp only at B
  omega

/-- **The single visit.** P is visited, since w is at least three. -/
theorem f1_single_visit (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    F1Single18 u v b := by
  obtain ⟨-, -, -, -, w3, -⟩ := f1_four_uses u v hu hv huv h18 h b p hb hc hz
  have o := (f1_outer_bounds u v hu hv huv h18 h b p hb hc hz).2.2
  exact f1_single_of_visit u v hu hv huv h18 h b p hb hc hz (Nat.pos_of_ne_zero fun z => by have := o z; omega)

end TurmiteLean.Highways.PlateauEighteenLap
