import TurmiteLean.Highways.PlateauEighteenLap.F1Links
import TurmiteLean.Highways.PlateauSixteenLap.RowOneTransitions

/-!
# Weights in row one when the heavy neighbour has no outward use

**Conditional scope.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return data. The
F1 conclusions are necessary conditions on such a hypothetical pair in the case where the outward weight of X is 0
(`ZeroOut18`). It is not shown that a pair exists or that none does. No periodicity of the
history is assumed, and no stage is evaluated.

**Cells.** As in `F1Links`: b is the rotor of the side of O = (0, 0) of weight 12, in either physical orientation, and
m = `pairSide b` points from O to X. P is two steps from O towards X, and U, V, Z, J lie above O, X, Y, P.

**Weights over [u, v).** r, q and w are the weights of the links U-V, U-Z and V-J. t counts the south uses of U that start
in the block `otherBlock b`, and g the north uses of V that start in the block b.

**Results.**
* `f1_outer_bounds`: P has at most one visit, w ≤ 5, and w ≤ 2 if P is not visited.
* `f1_single_of_visit`: if P is visited, then exactly once, on one even active lap, through north and the outward side, and
  P is on the return mask. The ray of the other crossing on that lap is not determined.
* `f1_square`: at the offsets 0 and 3, if U starts in `otherBlock b` and V uses its south side, V starts in b and is double.
* `f1_bounds`: the inequalities of `F1Bounds18`. The weights themselves are not determined.

**Argument.** Sums over [u, v) are sums over the 18 offsets of `lap18`. In one block a cell pairs south with one horizontal
side and north with the other, so the units of its two blocks are linear in the weights of its sides and in t or g. The
rotors at u and v agree, so by `block_balance` the units differ by at most one. At J the south use is the north use of P,
and an outward use forces one of P except at the exceptional offset E. For g ≥ 1, a south use of U from `otherBlock b`
enters V through its inward side, and by the square, or by the pairing if V does not use south, V uses its north side from b.

**Helpers for later use.** `slotSum` with `slotSum_add`, `slotSum_mono`, `slotSum_saturated` and `slotSum_one`, and
`edgeWeight_slots` and `lapTally_slots`, which express a weight and a tally as sums over the offsets.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The weight r of the link U-V. -/
noncomputable def r18 (u v : Nat) (b : Rotor) : Nat :=
  edgeWeight u v ⟨cellU18,pairSide b⟩

/-- The weight q of the link U-Z. -/
noncomputable def q18 (u v : Nat) (b : Rotor) : Nat :=
  edgeWeight u v ⟨cellU18,(pairSide b).opposite⟩

/-- The weight w of the link V-J. -/
noncomputable def w18 (u v : Nat) (b : Rotor) : Nat :=
  edgeWeight u v ⟨cellV18 b,pairSide b⟩

/-- The number t of south uses of U that start in the block `otherBlock b`. -/
noncomputable def t18 (u v : Nat) (b : Rotor) : Nat :=
  lapTally u (fun s => rotorOf (lapIter s Parity.blank cellU18) = otherBlock b ∧
    OnGamma (lapIter s Parity.blank) ⟨cellU18,Side.south⟩) (v-u)

/-- The number g of north uses of V that start in the block b. -/
noncomputable def g18 (u v : Nat) (b : Rotor) : Nat :=
  lapTally u (fun s => rotorOf (lapIter s Parity.blank (cellV18 b)) = b ∧
    OnGamma (lapIter s Parity.blank) ⟨cellV18 b,Side.north⟩) (v-u)

/-- P is on the return mask and has one visit in [u, v), a single visit through north and the outward side on an even active
lap. -/
def F1Single18 (u v : Nat) (b : Rotor) : Prop :=
  let x := cellP18 b
  visitTotal u v x = 1 ∧ returnMask u v x ∧
    ∃ s, u ≤ s ∧ s < v ∧ s % 2 = 0 ∧ ActiveLap s ∧
      visitCount (lapIter s Parity.blank) x = 1 ∧
      OnGamma (lapIter s Parity.blank) ⟨x,Side.north⟩ ∧
      OnGamma (lapIter s Parity.blank) ⟨x,pairSide b⟩ ∧
      ∀ j, u ≤ j → j < v → (0 < visitCount (lapIter j Parity.blank) x ↔ j = s)

/-- The bounds on the visits to P and on r, q, w, t and g. -/
def F1Bounds18 (u v : Nat) (b : Rotor) : Prop :=
  let r := r18 u v b
  let q := q18 u v b
  let w := w18 u v b
  let t := t18 u v b
  let g := g18 u v b
  visitTotal u v (cellP18 b) ≤ 1 ∧ w ≤ 5 ∧ (visitTotal u v (cellP18 b) = 0 → w ≤ 2) ∧
  q ≤ 4 ∧ q + 4*t ≤ r + 5 ∧ r + 3 ≤ q + 4*t ∧ 11 + 4*g ≤ 3*r + w ∧
  1 ≤ t ∧ 1 ≤ g ∧ 4 ≤ r

/-! ## Sums over the offsets -/

/-- The sum f 0 + ... + f (n-1). -/
def slotSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => slotSum f n + f n

/-- Sums add termwise. -/
theorem slotSum_add (f g : Nat → Nat) (n : Nat) :
    slotSum (fun k => f k + g k) n = slotSum f n + slotSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show slotSum (fun k => f k + g k) n + (f n + g n) = (slotSum f n + f n) + (slotSum g n + g n)
    omega

/-- A termwise bound gives a bound of the sums. -/
theorem slotSum_mono (f g : Nat → Nat) (n : Nat) (h : ∀ k, k < n → f k ≤ g k) : slotSum f n ≤ slotSum g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have a := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have c := h n (Nat.lt_succ_self n)
    show slotSum f n + f n ≤ slotSum g n + g n
    omega

/-- Termwise equality gives equal sums. -/
theorem slotSum_congr (f g : Nat → Nat) (n : Nat) (h : ∀ k, k < n → f k = g k) : slotSum f n = slotSum g n :=
  Nat.le_antisymm (slotSum_mono f g n fun k hk => Nat.le_of_eq (h k hk))
    (slotSum_mono g f n fun k hk => Nat.le_of_eq (h k hk).symm)

/-- **Saturation.** If f is bounded termwise by g and its sum is not smaller, then f and g agree on the range. -/
theorem slotSum_saturated (f g : Nat → Nat) (n : Nat) (h : ∀ k, k < n → f k ≤ g k)
    (hs : slotSum g n ≤ slotSum f n) : ∀ k, k < n → f k = g k := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have a := slotSum_mono f g n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have c := h n (Nat.lt_succ_self n)
    have hs' : slotSum g n + g n ≤ slotSum f n + f n := hs
    intro k hk
    by_cases e : k = n
    · subst e; omega
    · exact ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) (by omega) k (by omega)

/-- A sum of one has exactly one nonzero term, and that term is one. -/
theorem slotSum_one (f : Nat → Nat) (n : Nat) (h : slotSum f n = 1) :
    ∃ k, k < n ∧ f k = 1 ∧ ∀ j, j < n → 0 < f j → j = k := by
  induction n with
  | zero => exact absurd h (by show ¬ (0 = 1); decide)
  | succ n ih =>
    have h' : slotSum f n + f n = 1 := h
    by_cases c : f n = 0
    · obtain ⟨k, hk, e, only⟩ := ih (by omega)
      refine ⟨k, by omega, e, fun j hj pj => ?_⟩
      by_cases ej : j = n
      · subst ej; omega
      · exact only j (by omega) pj
    · refine ⟨n, by omega, by omega, fun j hj pj => ?_⟩
      apply Classical.byContradiction
      intro ne
      have z := slotSum_saturated (fun _ => 0) f n (fun _ _ => Nat.zero_le _) (by omega) j (by omega)
      omega

/-- Moving the range by one place exchanges the first term for the next one. -/
private theorem slotSum_shift (h : Nat → Nat) (n : Nat) :
    slotSum (fun k => h (k+1)) n + h 0 = slotSum h n + h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show slotSum (fun k => h (k+1)) n + h (n+1) + h 0 = slotSum h n + h n + h (n+1)
    omega

/-- A sum over the residues modulo 18 does not depend on the starting place. -/
private theorem slotSum_cycle (g : Nat → Nat) (d : Nat) :
    slotSum (fun k => g ((d + k) % 18)) 18 = slotSum g 18 := by
  induction d with
  | zero =>
    refine slotSum_congr _ _ _ fun k hk => ?_
    show g ((0 + k) % 18) = g k
    rw [show (0 + k) % 18 = k by omega]
  | succ d ih =>
    have s := slotSum_shift (fun k => g ((d + k) % 18)) 18
    have e : slotSum (fun k => g ((d + 1 + k) % 18)) 18 = slotSum (fun k => g ((d + (k + 1)) % 18)) 18 := by
      refine slotSum_congr _ _ _ fun k _ => ?_
      show g ((d + 1 + k) % 18) = g ((d + (k + 1)) % 18)
      rw [show d + 1 + k = d + (k + 1) by omega]
    have z : g ((d + 18) % 18) = g ((d + 0) % 18) := by rw [show (d + 18) % 18 = (d + 0) % 18 by omega]
    omega

/-- Sums over the laps u, ..., u + 17 are sums over the offsets. -/
private theorem window_slots (f : Nat → Nat) (u p : Nat) :
    slotSum (fun j => f (u+j)) 18 = slotSum (fun k => f (lap18 u p k)) 18 :=
  (slotSum_cycle (fun j => f (u+j)) (p-u)).symm

/-- **Weights by offsets.** -/
theorem edgeWeight_slots (u v p : Nat) (h18 : v = u + 18) (q : LatticeHalfEdge) :
    edgeWeight u v q = slotSum (fun k => ind (lap18 u p k) 0 q) 18 := by
  have e : ∀ n, indSum u q n = slotSum (fun j => ind (u+j) 0 q) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show indSum u q n + ind u n q = slotSum (fun j => ind (u+j) 0 q) n + ind (u+n) 0 q
      rw [ih]
      rfl
  rw [edgeWeight_eq u v (by omega), show v - u = 18 by omega, e]
  exact window_slots (fun t => ind t 0 q) u p

open Classical in
/-- The contribution of the lap at t to a tally. -/
noncomputable def lapBit (P : Nat → Prop) (t : Nat) : Nat := if P t then 1 else 0

/-- The contribution of a lap with P is one. -/
theorem lapBit_of {P : Nat → Prop} {t : Nat} (h : P t) : lapBit P t = 1 := by
  unfold lapBit; exact ite_eq_left h

/-- The contribution of a lap without P is zero. -/
theorem lapBit_of_not {P : Nat → Prop} {t : Nat} (h : ¬ P t) : lapBit P t = 0 := by
  unfold lapBit; exact ite_eq_right h

/-- **Tallies by offsets.** -/
theorem lapTally_slots (u v p : Nat) (h18 : v = u + 18) (P : Nat → Prop) :
    lapTally u P (v-u) = slotSum (fun k => lapBit P (lap18 u p k)) 18 := by
  have e : ∀ n, lapTally u P n = slotSum (fun j => lapBit P (u+j)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show lapTally u P n + _ = slotSum (fun j => lapBit P (u+j)) n + lapBit P (u+n)
      rw [ih]
      rfl
  rw [show v - u = 18 by omega, e]
  exact window_slots (lapBit P) u p

private theorem slot_two (a b c d : Nat → Nat) (n : Nat) (h : ∀ k, k < n → a k + b k = c k + (d k + d k)) :
    slotSum a n + slotSum b n = slotSum c n + 2 * slotSum d n := by
  have e := slotSum_congr (fun k => a k + b k) (fun k => c k + (d k + d k)) n h
  rw [slotSum_add, slotSum_add c, slotSum_add d] at e
  omega

private theorem slot_sum (a b c d : Nat → Nat) (n : Nat) (h : ∀ k, k < n → a k + b k = c k + d k) :
    slotSum a n + slotSum b n = slotSum c n + slotSum d n := by
  have e := slotSum_congr (fun k => a k + b k) (fun k => c k + d k) n h
  rwa [slotSum_add, slotSum_add c] at e

private theorem slot_le (a b c : Nat → Nat) (n : Nat) (h : ∀ k, k < n → a k ≤ b k + c k) :
    slotSum a n ≤ slotSum b n + slotSum c n := by
  have e := slotSum_mono a (fun k => b k + c k) n h
  rwa [slotSum_add] at e

/-! ## One lap at one cell -/

private theorem ind_eq_ite {t : Nat} {q : LatticeHalfEdge} {C : Prop} [Decidable C]
    (h : OnGamma (lapIter t Parity.blank) q ↔ C) : ind t 0 q = if C then 1 else 0 := by
  by_cases c : C
  · rw [ite_eq_left c]; exact (ind_one_iff t 0 q).mpr (h.mpr c)
  · rw [ite_eq_right c]; exact (ind_zero_iff t 0 q).mpr fun g => c (h.mp g)

private theorem ind_le_ind {t : Nat} {q q' : LatticeHalfEdge}
    (h : OnGamma (lapIter t Parity.blank) q → OnGamma (lapIter t Parity.blank) q') : ind t 0 q ≤ ind t 0 q' := by
  by_cases g : OnGamma (lapIter t Parity.blank) q
  · rw [(ind_one_iff t 0 q).mpr g, (ind_one_iff t 0 q').mpr (h g)]
    exact Nat.le_refl 1
  · rw [(ind_zero_iff t 0 q).mpr g]
    exact Nat.zero_le _

private theorem rotor_cases (b r : Rotor) : r = b ∨ r = otherBlock b := by cases b <;> cases r <;> decide

private theorem other_ne (b : Rotor) : b ≠ otherBlock b := by cases b <;> decide

/-- The units of the lap at t in the block c at x. -/
private noncomputable def unitAt (x : Cell) (c : Rotor) (t : Nat) : Nat :=
  lapBit (blockVisit x c) t + lapBit (blockDouble x c) t

private theorem unitAt_in {x : Cell} {c : Rotor} {t : Nat} (h : rotorOf (lapIter t Parity.blank x) = c) :
    unitAt x c t = visitCount (lapIter t Parity.blank) x := by
  unfold unitAt
  rcases visitCount_cases (lapIter t Parity.blank) x with e | e | e
  · rw [e, lapBit_of_not fun g => Nat.ne_of_gt g.2 e, lapBit_of_not fun g => by have := e.symm.trans g.2; omega]
  · rw [e, lapBit_of ⟨h, by omega⟩, lapBit_of_not fun g => by have := e.symm.trans g.2; omega]
  · rw [e, lapBit_of ⟨h, by omega⟩, lapBit_of ⟨h, e⟩]

private theorem unitAt_out {x : Cell} {c : Rotor} {t : Nat} (h : rotorOf (lapIter t Parity.blank x) ≠ c) :
    unitAt x c t = 0 := by
  unfold unitAt
  rw [lapBit_of_not fun g => h g.1, lapBit_of_not fun g => h g.1]

private theorem units_slots (u v p : Nat) (h18 : v = u + 18) (x : Cell) (c : Rotor) :
    blockUnits u v x c = slotSum (fun k => unitAt x c (lap18 u p k)) 18 := by
  unfold blockUnits
  rw [lapTally_slots u v p h18, lapTally_slots u v p h18]
  exact (slotSum_add _ _ _).symm

/-- The side paired with s is used exactly when s is used. -/
private theorem ind_mate {t : Nat} {x : Cell} {c : Rotor} {s s' : Side}
    (hr : rotorOf (lapIter t Parity.blank x) = c) (hm : (Tile.ofRotor (oddColour x) c).mate s = s') :
    ind t 0 ⟨x,s'⟩ = ind t 0 ⟨x,s⟩ := by
  have k := onGamma_mate (lapIter t Parity.blank) x s
  rw [tiling_apply, hr, hm] at k
  exact Nat.le_antisymm (ind_le_ind k.mp) (ind_le_ind k.mpr)

/-- **One lap at a cell** whose block b pairs south with m and north with m', the other block the other way round. -/
private theorem block_lap (t : Nat) (x : Cell) (b : Rotor) (m m' : Side)
    (h1 : (Tile.ofRotor (oddColour x) b).mate Side.south = m) (h2 : (Tile.ofRotor (oddColour x) b).mate Side.north = m')
    (h3 : (Tile.ofRotor (oddColour x) (otherBlock b)).mate Side.south = m')
    (h4 : (Tile.ofRotor (oddColour x) (otherBlock b)).mate Side.north = m) :
    (rotorOf (lapIter t Parity.blank x) = b ∧
      ind t 0 ⟨x,m⟩ = ind t 0 ⟨x,Side.south⟩ ∧ ind t 0 ⟨x,m'⟩ = ind t 0 ⟨x,Side.north⟩ ∧
      unitAt x b t = ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩ ∧ unitAt x (otherBlock b) t = 0) ∨
    (rotorOf (lapIter t Parity.blank x) = otherBlock b ∧
      ind t 0 ⟨x,m'⟩ = ind t 0 ⟨x,Side.south⟩ ∧ ind t 0 ⟨x,m⟩ = ind t 0 ⟨x,Side.north⟩ ∧
      unitAt x b t = 0 ∧ unitAt x (otherBlock b) t = ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩) := by
  have e : ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩ = visitCount (lapIter t Parity.blank) x := ind_ns t 0 x
  rw [e]
  rcases rotor_cases b (rotorOf (lapIter t Parity.blank x)) with r | r
  · exact Or.inl ⟨r, ind_mate r h1, ind_mate r h2, unitAt_in r, unitAt_out fun g => other_ne b (r.symm.trans g)⟩
  · exact Or.inr ⟨r, ind_mate r h3, ind_mate r h4, unitAt_out fun g => other_ne b (g.symm.trans r), unitAt_in r⟩

/-- A tally of uses in one block counts the use in that block. -/
private theorem bit_in {x : Cell} {c : Rotor} {s : Side} {t : Nat} (h : rotorOf (lapIter t Parity.blank x) = c) :
    lapBit (fun j => rotorOf (lapIter j Parity.blank x) = c ∧ OnGamma (lapIter j Parity.blank) ⟨x,s⟩) t =
      ind t 0 ⟨x,s⟩ := by
  by_cases g : OnGamma (lapIter t Parity.blank) ⟨x,s⟩
  · rw [lapBit_of ⟨h, g⟩]; exact ((ind_one_iff t 0 _).mpr g).symm
  · rw [lapBit_of_not fun k => g k.2]; exact ((ind_zero_iff t 0 _).mpr g).symm

private theorem bit_out {x : Cell} {c : Rotor} {s : Side} {t : Nat} (h : rotorOf (lapIter t Parity.blank x) ≠ c) :
    lapBit (fun j => rotorOf (lapIter j Parity.blank x) = c ∧ OnGamma (lapIter j Parity.blank) ⟨x,s⟩) t = 0 :=
  lapBit_of_not fun k => h k.1

/-- Block balance for b and the other block. -/
private theorem balance (u v : Nat) (huv : u < v) (h : BlankReturnDataEq u v) (x : Cell) (b : Rotor) :
    blockUnits u v x b ≤ blockUnits u v x (otherBlock b) + 1 ∧
    blockUnits u v x (otherBlock b) ≤ blockUnits u v x b + 1 := by
  have k := block_balance u v (Nat.le_of_lt huv) x (h.2.1 x)
  cases b
  · exact k
  · exact k.symm

/-! ## Shared sides -/

/-- The link U-V, seen from V. -/
private theorem ind_UV (t : Nat) (b : Rotor) :
    ind t 0 ⟨cellV18 b,(pairSide b).opposite⟩ = ind t 0 ⟨cellU18,pairSide b⟩ := by
  have e : cross ⟨cellU18,pairSide b⟩ = ⟨cellV18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross]

/-- The link V-J, seen from J. -/
private theorem ind_VJ (t : Nat) (b : Rotor) :
    ind t 0 ⟨cellJ18 b,(pairSide b).opposite⟩ = ind t 0 ⟨cellV18 b,pairSide b⟩ := by
  have e : cross ⟨cellV18 b,pairSide b⟩ = ⟨cellJ18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross]

/-- The south side of J is the north side of P. -/
private theorem ind_PJ (t : Nat) (b : Rotor) : ind t 0 ⟨cellJ18 b,Side.south⟩ = ind t 0 ⟨cellP18 b,Side.north⟩ := by
  have e : cross ⟨cellP18 b,Side.north⟩ = ⟨cellJ18 b,Side.south⟩ := by cases b <;> rfl
  rw [← e, ind_cross]

/-- The inward side of P is the outward side of X. -/
private theorem ind_XP (t : Nat) (b : Rotor) :
    ind t 0 ⟨cellP18 b,(pairSide b).opposite⟩ = ind t 0 ⟨pairCell b,pairSide b⟩ := by
  have e : cross ⟨pairCell b,pairSide b⟩ = ⟨cellP18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross]

private theorem south_VX (σ : SymbolField) (b : Rotor) :
    OnGamma σ ⟨cellV18 b,Side.south⟩ ↔ OnGamma σ ⟨pairCell b,Side.north⟩ := by
  have e : cross ⟨pairCell b,Side.north⟩ = ⟨cellV18 b,Side.south⟩ := by cases b <;> rfl
  rw [← e]
  exact onGamma_cross σ _

/-! ## The cells P and J -/

private theorem table_facts {E : Nat} {slots : List Nat} (h : F1Table18 E slots) :
    E < 18 ∧ slotSum (fun k => if k ∈ slots then 1 else 0) 18 = 6 ∧ slotSum (fun k => if k = E then 1 else 0) 18 = 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- P lies in an even column, so the laps do not use its south side. -/
private theorem P_south (t : Nat) (b : Rotor) : ¬ OnGamma (lapIter t Parity.blank) ⟨cellP18 b,Side.south⟩ := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  intro g
  cases b
  · have := (hc (-2)).mp g
    omega
  · have := (hc 2).mp g
    omega

/-- On an active lap an outward use of J forces the outward use of P. -/
private theorem J_active (t : Nat) (b : Rotor) (h : ActiveLap t)
    (g : OnGamma (lapIter t Parity.blank) ⟨cellJ18 b,pairSide b⟩) :
    OnGamma (lapIter t Parity.blank) ⟨cellP18 b,pairSide b⟩ := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  obtain ⟨z, hz, gz⟩ := h
  have e : z = a := by have := (hc z).mp gz; omega
  subst e
  apply Classical.byContradiction
  intro n
  cases b
  · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge z ha hc (-2) (by decide) (by decide)).1
      (by unfold WestOK; omega) n g
  · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge z ha hc 2 (by decide) (by decide)).2
      (by unfold EastOK; omega) n g

/-- If the lap crosses row zero at X, it does not use the outward side of P. -/
private theorem P_crossing (t : Nat) (b : Rotor) (hs : OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨cellP18 b,pairSide b⟩ := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  intro g
  cases b
  · have e : a = -1 := by have := (hc (-1)).mp hs; omega
    have k := (signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc (-2) (by decide) (by decide)).1 g
    unfold WestOK at k
    omega
  · have e : a = 1 := by have := (hc 1).mp hs; omega
    have k := (signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc 2 (by decide) (by decide)).2 g
    unfold EastOK at k
    omega

private theorem loop_or (c : Rotor) (t : Nat) (h : Loop18 c t) : WestLoopAt t ∨ EastLoopAt t := by
  cases c
  · exact Or.inl h
  · exact Or.inr h

/-- A reflected loop uses no side of P. -/
private theorem P_loop (t : Nat) (b : Rotor) (s : Side) (h : WestLoopAt t ∨ EastLoopAt t) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨cellP18 b,s⟩ := by
  rcases h with h | h
  · rw [west_loop_ports_iff t h]
    cases b <;> cases s <;> decide
  · rw [east_loop_ports_iff t h]
    cases b <;> cases s <;> decide

/-- A reflected loop uses no side of J. -/
private theorem J_loop (t : Nat) (b : Rotor) (s : Side) (h : WestLoopAt t ∨ EastLoopAt t) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨cellJ18 b,s⟩ :=
  (visitCount_zero_iff _ _).mp (reflected_loop_above_zero t h (cellJ18 b) (Int.le_refl 1)) s

private theorem P_column (b : Rotor) : ∃ i : Int, i % 2 = 0 ∧ i ≠ 0 ∧ cellP18 b = (i,0) := by
  cases b
  · exact ⟨-2, by decide, by decide, rfl⟩
  · exact ⟨2, by decide, by decide, rfl⟩

/-- The uses of P by offsets: the inward side is never used, so the visits are the outward uses and the north uses. -/
private theorem P_uses {u p E : Nat} {b : Rotor} {slots : List Nat} (hl : F1LinksAt u p b E slots) (k : Nat) (hk : k < 18) :
    ind (lap18 u p k) 0 ⟨cellP18 b,(pairSide b).opposite⟩ = 0 ∧
    ind (lap18 u p k) 0 ⟨cellP18 b,pairSide b⟩ = visitCount (lapIter (lap18 u p k) Parity.blank) (cellP18 b) ∧
    ind (lap18 u p k) 0 ⟨cellP18 b,Side.north⟩ = visitCount (lapIter (lap18 u p k) Parity.blank) (cellP18 b) := by
  have z : ind (lap18 u p k) 0 ⟨cellP18 b,(pairSide b).opposite⟩ = 0 := by
    rw [ind_XP]
    exact (ind_zero_iff _ 0 _).mpr (hl.2 k hk).2.2.2.2.2.2.2.2
  have s : ind (lap18 u p k) 0 ⟨cellP18 b,Side.south⟩ = 0 := (ind_zero_iff _ 0 _).mpr (P_south _ b)
  have e1 : ind (lap18 u p k) 0 ⟨cellP18 b,pairSide b⟩ + ind (lap18 u p k) 0 ⟨cellP18 b,(pairSide b).opposite⟩ =
    visitCount (lapIter (lap18 u p k) Parity.blank) (cellP18 b) := ind_opp _ 0 _ _
  have e2 : ind (lap18 u p k) 0 ⟨cellP18 b,Side.north⟩ + ind (lap18 u p k) 0 ⟨cellP18 b,Side.south⟩ =
    visitCount (lapIter (lap18 u p k) Parity.blank) (cellP18 b) := ind_ns _ 0 _
  exact ⟨z, by omega, by omega⟩

/-- The visits to P are the sum of the visit counts by offsets, and there is at most one. -/
private theorem P_total {u v p E : Nat} {b : Rotor} {slots : List Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h18 : v = u + 18) (h : BlankReturnDataEq u v) (hl : F1LinksAt u p b E slots) :
    visitTotal u v (cellP18 b) = slotSum (fun k => ind (lap18 u p k) 0 ⟨cellP18 b,pairSide b⟩) 18 ∧
    visitTotal u v (cellP18 b) ≤ 1 := by
  have z : edgeWeight u v ⟨cellP18 b,(pairSide b).opposite⟩ = 0 := by
    rw [edgeWeight_slots u v p h18]
    have e := slotSum_mono (fun k => ind (lap18 u p k) 0 ⟨cellP18 b,(pairSide b).opposite⟩) (fun _ => 0) 18
      fun k hk => Nat.le_of_eq (P_uses hl k hk).1
    exact Nat.le_zero.mp e
  have t := visitTotal_eq_east_add_west (Nat.le_of_lt huv) (cellP18 b)
  rw [← edgeWeight_slots u v p h18]
  cases b
  · have d := even_column_dichotomy u v hu hv huv h (-2) (by decide) (by decide)
    have z' : edgeWeight u v ⟨(-2,0),Side.east⟩ = 0 := z
    have t' : visitTotal u v (cellP18 .left) = edgeWeight u v ⟨(-2,0),Side.east⟩ + edgeWeight u v ⟨(-2,0),Side.west⟩ := t
    show _ = edgeWeight u v ⟨(-2,0),Side.west⟩ ∧ _
    omega
  · have d := even_column_dichotomy u v hu hv huv h 2 (by decide) (by decide)
    have z' : edgeWeight u v ⟨(2,0),Side.west⟩ = 0 := z
    have t' : visitTotal u v (cellP18 .right) = edgeWeight u v ⟨(2,0),Side.east⟩ + edgeWeight u v ⟨(2,0),Side.west⟩ := t
    show _ = edgeWeight u v ⟨(2,0),Side.east⟩ ∧ _
    omega

/-- **The outer bounds.** P has at most one visit. The link V-J has weight at most five, and at most two if P has none. -/
theorem f1_outer_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    visitTotal u v (cellP18 b) ≤ 1 ∧ w18 u v b ≤ 5 ∧
      (visitTotal u v (cellP18 b) = 0 → w18 u v b ≤ 2) := by
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  obtain ⟨T, le1⟩ := P_total hu hv huv h18 h hl
  -- the units of J
  have J := fun k => block_lap (lap18 u p k) (cellJ18 b) b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have inner := slotSum_mono (fun k => unitAt (cellJ18 b) b (lap18 u p k))
    (fun k => ind (lap18 u p k) 0 ⟨cellJ18 b,Side.south⟩ + ind (lap18 u p k) 0 ⟨cellJ18 b,pairSide b⟩) 18
    fun k _ => by have := J k; omega
  rw [slotSum_add] at inner
  have all := slot_sum (fun k => unitAt (cellJ18 b) b (lap18 u p k)) (fun k => unitAt (cellJ18 b) (otherBlock b) (lap18 u p k))
    (fun k => ind (lap18 u p k) 0 ⟨cellJ18 b,(pairSide b).opposite⟩) (fun k => ind (lap18 u p k) 0 ⟨cellJ18 b,pairSide b⟩) 18
    fun k _ => by have := J k; omega
  -- its south side is the north side of P, and an outward use forces one of P outside the offset E
  have south := slotSum_congr (fun k => ind (lap18 u p k) 0 ⟨cellJ18 b,Side.south⟩)
    (fun k => ind (lap18 u p k) 0 ⟨cellP18 b,pairSide b⟩) 18
    fun k hk => by
      have e := P_uses hl k hk
      exact (ind_PJ _ b).trans (e.2.2.trans e.2.1.symm)
  have out := slot_le (fun k => ind (lap18 u p k) 0 ⟨cellJ18 b,pairSide b⟩)
    (fun k => ind (lap18 u p k) 0 ⟨cellP18 b,pairSide b⟩) (fun k => if k = E then 1 else 0) 18
    fun k hk => by
      show ind (lap18 u p k) 0 ⟨cellJ18 b,pairSide b⟩ ≤ ind (lap18 u p k) 0 ⟨cellP18 b,pairSide b⟩ + if k = E then 1 else 0
      by_cases e : k = E
      · rw [ite_eq_left e]
        exact Nat.le_trans (ind_le_one _ 0 _) (Nat.le_add_left _ _)
      · rw [ite_eq_right e]
        refine ind_le_ind fun g => ?_
        by_cases act : ActiveLap (lap18 u p k)
        · exact J_active _ b act g
        · exact absurd g (J_loop _ b _ (((hl.2 k hk).2.2.2.2.2.2.2.1 e act).elim (loop_or _ _) (loop_or _ _)))
  have w := slotSum_congr (fun k => ind (lap18 u p k) 0 ⟨cellJ18 b,(pairSide b).opposite⟩)
    (fun k => ind (lap18 u p k) 0 ⟨cellV18 b,pairSide b⟩) 18 fun k _ => ind_VJ _ b
  have bal := balance u v huv h (cellJ18 b) b
  rw [units_slots u v p h18, units_slots u v p h18] at bal
  have one := (table_facts hl.1).2.2
  have ew : w18 u v b = _ := edgeWeight_slots u v p h18 ⟨cellV18 b,pairSide b⟩
  clear J hl hc hz hb h
  omega

/-! ## The single visit to P -/

private theorem total_unvisited (u : Nat) (x : Cell) (n : Nat)
    (h : ∀ j, j < n → visitCount (lapIter (u+j) Parity.blank) x = 0) : blankVisitTotal (u+n) x = blankVisitTotal u x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : blankVisitTotal (u+(n+1)) x = _ := PlateauSixLap.blankVisitTotal_succ (u+n) x
    rw [e, h n (Nat.lt_succ_self n), ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    rfl

/-- **The single visit.** If P is visited, its only visit is single, through north and the outward side, on an even active
lap, and P is on the return mask. -/
theorem f1_single_of_visit (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (hP : 0 < visitTotal u v (cellP18 b)) :
    F1Single18 u v b := by
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  obtain ⟨T, le1⟩ := P_total hu hv huv h18 h hl
  have one : visitTotal u v (cellP18 b) = 1 := by omega
  obtain ⟨i, hi, hne, ei⟩ := P_column b
  have mask : returnMask u v (cellP18 b) := by
    apply Classical.byContradiction
    intro hm
    rw [ei] at hm one
    have d := off_mask_eight_dvd u v hu hv huv h i hi hne hm
    omega
  have even : (lapIter u Parity.blank (cellP18 b)).val % 2 = 0 := by
    apply Classical.byContradiction
    intro ho
    have o := one
    have m := mask
    rw [ei] at ho o m
    have d := mask_odd_visit_mod_eight u v hu hv huv h i hi hne m (by omega)
    omega
  obtain ⟨-, win, sur⟩ := lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1
  rw [one] at T
  obtain ⟨k, hk, ek, only⟩ := slotSum_one _ _ T.symm
  obtain ⟨-, e1, e2⟩ := P_uses hl k hk
  have vis : visitCount (lapIter (lap18 u p k) Parity.blank) (cellP18 b) = 1 := e1.symm.trans ek
  have out := (ind_one_iff (lap18 u p k) 0 _).mp ek
  have north := (ind_one_iff (lap18 u p k) 0 _).mp (e2.trans vis)
  have uniq : ∀ j, u ≤ j → j < v → (0 < visitCount (lapIter j Parity.blank) (cellP18 b) ↔ j = lap18 u p k) := by
    intro j hj hjv
    refine ⟨fun g => ?_, fun e => by rw [e, vis]; exact Nat.zero_lt_one⟩
    obtain ⟨l, hl', e, -⟩ := sur j hj hjv
    have f := only l hl' (by
      show 0 < ind (lap18 u p l) 0 ⟨cellP18 b,pairSide b⟩
      rw [(P_uses hl l hl').2.1, e]
      exact g)
    rw [← e, f]
  refine ⟨one, mask, lap18 u p k, (win k hk).1, (win k hk).2.1, ?_, ?_, vis, north, out, uniq⟩
  · -- the symbol is still that at u, and a north-only visit starts from a symbol of the parity of the lap
    have par : (lapIter (lap18 u p k) Parity.blank (cellP18 b)).val % 2 = lap18 u p k % 2 := by
      have s := P_south (lap18 u p k) b
      have n := north
      rw [ei] at s n ⊢
      exact north_only_parity _ i n s
    have same := total_unvisited u (cellP18 b) (lap18 u p k - u) fun j hj => by
      apply Classical.byContradiction
      intro g
      have := (uniq (u+j) (by omega) (by have := (win k hk).2.1; omega)).mp (by omega)
      omega
    rw [Nat.add_sub_cancel' (win k hk).1] at same
    rw [blank_symbol_val_eq_visitTotal_mod_four] at even par
    rw [same] at par
    omega
  · -- the lap is not a loop, and at the exceptional offset it crosses row zero at X
    apply Classical.byContradiction
    intro act
    by_cases e : k = E
    · exact P_crossing _ b ((hl.2 k hk).2.2.2.2.2.1.mpr e).1 out
    · exact P_loop _ b _ (((hl.2 k hk).2.2.2.2.2.2.2.1 e act).elim (loop_or _ _) (loop_or _ _)) out

/-! ## The square above O and X -/

private theorem U_other (b : Rotor) :
    (Tile.ofRotor (oddColour cellU18) (otherBlock b)).mate Side.south = pairSide b := by cases b <;> decide

private theorem O_other (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) (otherBlock b)).mate Side.north = pairSide b := by cases b <;> decide

private theorem north_inward (b : Rotor) (T : Tile) : T.mate Side.north ≠ pairSide b →
    T.mate Side.north = (pairSide b).opposite := by cases b <;> cases T <;> decide

private theorem V_block (b r : Rotor) :
    (Tile.ofRotor (oddColour (cellV18 b)) r).mate Side.south = pairSide b → r = b := by
  cases b <;> cases r <;> decide

/-- **The square.** At the offsets 0 and 3 the origin pairs north towards X. If U starts in `otherBlock b` and V uses its
south side, then V starts in the block b and is visited twice. -/
theorem f1_square (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (k : Nat) (hk : k = 0 ∨ k = 3)
    (hB : rotorOf (lapIter (lap18 u p k) Parity.blank cellU18) = otherBlock b)
    (hs : OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellV18 b,Side.south⟩) :
    rotorOf (lapIter (lap18 u p k) Parity.blank (cellV18 b)) = b ∧
    visitCount (lapIter (lap18 u p k) Parity.blank) (cellV18 b) = 2 := by
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  have hk' : k < 18 := by omega
  obtain ⟨gU, -, -, -, -, -, -, -, nX⟩ := hl.2 k hk'
  have hO : rotorOf (lapIter (lap18 u p k) Parity.blank (0,0)) = otherBlock b :=
    (hc.2.2.2 k hk').1.mpr (by rcases hk with rfl | rfl <;> decide)
  have tO : (tiling (lapIter (lap18 u p k) Parity.blank) (0,0)).mate Side.north = pairSide b := by
    rw [tiling_apply, hO]
    exact O_other b
  have tX : (tiling (lapIter (lap18 u p k) Parity.blank) (pairCell b)).mate Side.north = (pairSide b).opposite := by
    refine north_inward b _ fun e => nX ?_
    have m := (onGamma_mate (lapIter (lap18 u p k) Parity.blank) (pairCell b) Side.north).mpr ((south_VX _ b).mp hs)
    rwa [e] at m
  have tU : (tiling (lapIter (lap18 u p k) Parity.blank) cellU18).mate Side.south = pairSide b := by
    rw [tiling_apply, hB]
    exact U_other b
  have key : (tiling (lapIter (lap18 u p k) Parity.blank) (cellV18 b)).mate Side.south = pairSide b ∧
      visitCount (lapIter (lap18 u p k) Parity.blank) (cellV18 b) = 2 := by
    cases b
    · exact upper_square_double (lap18 u p k) 0 (-1) Side.west (Or.inr ⟨by decide, rfl⟩) tO tX tU (gU.mpr hk) hs
    · exact upper_square_double (lap18 u p k) 0 1 Side.east (Or.inl ⟨by decide, rfl⟩) tO tX tU (gU.mpr hk) hs
  refine ⟨V_block b _ ?_, key.2⟩
  have e := key.1
  rwa [tiling_apply] at e

/-! ## The balances at U and V -/

/-- **The bounds in row one.** -/
theorem f1_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    F1Bounds18 u v b := by
  obtain ⟨o1, o2, o3⟩ := f1_outer_bounds u v hu hv huv h18 h b p hb hc hz
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  have er : r18 u v b = _ := edgeWeight_slots u v p h18 ⟨cellU18,pairSide b⟩
  have eq : q18 u v b = _ := edgeWeight_slots u v p h18 ⟨cellU18,(pairSide b).opposite⟩
  have ew : w18 u v b = _ := edgeWeight_slots u v p h18 ⟨cellV18 b,pairSide b⟩
  have et : t18 u v b = _ := lapTally_slots u v p h18 _
  have eg : g18 u v b = _ := lapTally_slots u v p h18 _
  -- one lap at U and at V
  have LU := fun k => block_lap (lap18 u p k) cellU18 b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have LV := fun k => block_lap (lap18 u p k) (cellV18 b) b (pairSide b) (pairSide b).opposite
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have bt : ∀ k, (rotorOf (lapIter (lap18 u p k) Parity.blank cellU18) = b →
        lapBit (fun s => rotorOf (lapIter s Parity.blank cellU18) = otherBlock b ∧
          OnGamma (lapIter s Parity.blank) ⟨cellU18,Side.south⟩) (lap18 u p k) = 0) ∧
      (rotorOf (lapIter (lap18 u p k) Parity.blank cellU18) = otherBlock b →
        lapBit (fun s => rotorOf (lapIter s Parity.blank cellU18) = otherBlock b ∧
          OnGamma (lapIter s Parity.blank) ⟨cellU18,Side.south⟩) (lap18 u p k) = ind (lap18 u p k) 0 ⟨cellU18,Side.south⟩) :=
    fun k => ⟨fun r => bit_out fun g => other_ne b (r.symm.trans g), bit_in⟩
  have bg : ∀ k, (rotorOf (lapIter (lap18 u p k) Parity.blank (cellV18 b)) = b →
        lapBit (fun s => rotorOf (lapIter s Parity.blank (cellV18 b)) = b ∧
          OnGamma (lapIter s Parity.blank) ⟨cellV18 b,Side.north⟩) (lap18 u p k) =
            ind (lap18 u p k) 0 ⟨cellV18 b,Side.north⟩) ∧
      (rotorOf (lapIter (lap18 u p k) Parity.blank (cellV18 b)) = otherBlock b →
        lapBit (fun s => rotorOf (lapIter s Parity.blank (cellV18 b)) = b ∧
          OnGamma (lapIter s Parity.blank) ⟨cellV18 b,Side.north⟩) (lap18 u p k) = 0) :=
    fun k => ⟨bit_in, fun r => bit_out fun g => other_ne b (g.symm.trans r)⟩
  -- the south uses
  have sU := slotSum_congr (fun k => ind (lap18 u p k) 0 ⟨cellU18,Side.south⟩) (fun k => if k = 0 ∨ k = 3 then 1 else 0) 18
    fun k hk => ind_eq_ite (hl.2 k hk).1
  have sV := slotSum_congr (fun k => ind (lap18 u p k) 0 ⟨cellV18 b,Side.south⟩) (fun k => if k ∈ slots then 1 else 0) 18
    fun k hk => ind_eq_ite (hl.2 k hk).2.1
  have two : slotSum (fun k => if k = 0 ∨ k = 3 then 1 else 0) 18 = 2 := by decide
  have six := (table_facts hl.1).2.1
  have q4 := slotSum_mono (fun k => ind (lap18 u p k) 0 ⟨cellU18,(pairSide b).opposite⟩)
    (fun k => if k ∈ [0,3,10,11] then 1 else 0) 18 fun k hk => by
      show ind (lap18 u p k) 0 ⟨cellU18,(pairSide b).opposite⟩ ≤ if k ∈ [0,3,10,11] then 1 else 0
      by_cases g : OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellU18,(pairSide b).opposite⟩
      · rw [ite_eq_left ((hl.2 k hk).2.2.2.2.1 g)]
        exact ind_le_one _ 0 _
      · rw [(ind_zero_iff (lap18 u p k) 0 _).mpr g]
        exact Nat.zero_le _
  have four : slotSum (fun k => if k ∈ [0,3,10,11] then 1 else 0) 18 = 4 := by decide
  -- the units of U and V
  have uB := slot_two (fun k => unitAt cellU18 (otherBlock b) (lap18 u p k))
    (fun k => ind (lap18 u p k) 0 ⟨cellU18,Side.south⟩) (fun k => ind (lap18 u p k) 0 ⟨cellU18,(pairSide b).opposite⟩)
    (fun k => lapBit (fun s => rotorOf (lapIter s Parity.blank cellU18) = otherBlock b ∧
      OnGamma (lapIter s Parity.blank) ⟨cellU18,Side.south⟩) (lap18 u p k)) 18 fun k _ => by
      rcases LU k with ⟨r, e⟩ | ⟨r, e⟩
      · have := (bt k).1 r; omega
      · have := (bt k).2 r; omega
  have uA := slot_two (fun k => ind (lap18 u p k) 0 ⟨cellU18,pairSide b⟩)
    (fun k => ind (lap18 u p k) 0 ⟨cellU18,Side.south⟩) (fun k => unitAt cellU18 b (lap18 u p k))
    (fun k => lapBit (fun s => rotorOf (lapIter s Parity.blank cellU18) = otherBlock b ∧
      OnGamma (lapIter s Parity.blank) ⟨cellU18,Side.south⟩) (lap18 u p k)) 18 fun k _ => by
      rcases LU k with ⟨r, e⟩ | ⟨r, e⟩
      · have := (bt k).1 r; omega
      · have := (bt k).2 r; omega
  have uG := slot_two (fun k => unitAt (cellV18 b) b (lap18 u p k))
    (fun k => ind (lap18 u p k) 0 ⟨cellU18,pairSide b⟩) (fun k => ind (lap18 u p k) 0 ⟨cellV18 b,Side.south⟩)
    (fun k => lapBit (fun s => rotorOf (lapIter s Parity.blank (cellV18 b)) = b ∧
      OnGamma (lapIter s Parity.blank) ⟨cellV18 b,Side.north⟩) (lap18 u p k)) 18 fun k _ => by
      have x := ind_UV (lap18 u p k) b
      rcases LV k with ⟨r, e⟩ | ⟨r, e⟩
      · have := (bg k).1 r; omega
      · have := (bg k).2 r; omega
  have uV := slot_sum (fun k => unitAt (cellV18 b) b (lap18 u p k)) (fun k => unitAt (cellV18 b) (otherBlock b) (lap18 u p k))
    (fun k => ind (lap18 u p k) 0 ⟨cellU18,pairSide b⟩) (fun k => ind (lap18 u p k) 0 ⟨cellV18 b,pairSide b⟩) 18 fun k _ => by
      have x := ind_UV (lap18 u p k) b
      have := LV k
      omega
  have balU := balance u v huv h cellU18 b
  have balV := balance u v huv h (cellV18 b) b
  rw [units_slots u v p h18, units_slots u v p h18] at balU balV
  rw [← er, ← et] at uA
  rw [← eq, ← et] at uB
  rw [← er, ← eg] at uG
  rw [← er, ← ew] at uV
  rw [← eq] at q4
  have hq : q18 u v b ≤ 4 := by omega
  have b1 : q18 u v b + 4 * t18 u v b ≤ r18 u v b + 5 := by omega
  have b2 : r18 u v b + 3 ≤ q18 u v b + 4 * t18 u v b := by omega
  have b3 : 11 + 4 * g18 u v b ≤ 3 * r18 u v b + w18 u v b := by omega
  have ht : 1 ≤ t18 u v b := by omega
  -- a south use of U from the other block gives a north use of V from b
  have hg : 1 ≤ g18 u v b := by
    apply Classical.byContradiction
    intro g0
    have gz : slotSum (fun k => lapBit (fun s => rotorOf (lapIter s Parity.blank (cellV18 b)) = b ∧
        OnGamma (lapIter s Parity.blank) ⟨cellV18 b,Side.north⟩) (lap18 u p k)) 18 = 0 := by omega
    have none := slotSum_mono (fun k => lapBit (fun s => rotorOf (lapIter s Parity.blank cellU18) = otherBlock b ∧
      OnGamma (lapIter s Parity.blank) ⟨cellU18,Side.south⟩) (lap18 u p k))
      (fun k => lapBit (fun s => rotorOf (lapIter s Parity.blank (cellV18 b)) = b ∧
        OnGamma (lapIter s Parity.blank) ⟨cellV18 b,Side.north⟩) (lap18 u p k)) 18 fun k hk => by
        show lapBit _ _ ≤ lapBit _ _
        by_cases c : rotorOf (lapIter (lap18 u p k) Parity.blank cellU18) = otherBlock b ∧
            OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellU18,Side.south⟩
        · have goal : rotorOf (lapIter (lap18 u p k) Parity.blank (cellV18 b)) = b ∧
              OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellV18 b,Side.north⟩ := by
            by_cases s : OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellV18 b,Side.south⟩
            · obtain ⟨r, d⟩ := f1_square u v hu hv huv h18 h b p hb hc hz k ((hl.2 k hk).1.mp c.2) c.1 s
              exact ⟨r, (visitCount_two_iff _ _).mp d _⟩
            · have s0 := (ind_zero_iff (lap18 u p k) 0 _).mpr s
              have s1 := (ind_one_iff (lap18 u p k) 0 _).mpr c.2
              have x := ind_UV (lap18 u p k) b
              have y : ind (lap18 u p k) 0 ⟨cellU18,pairSide b⟩ = ind (lap18 u p k) 0 ⟨cellU18,Side.south⟩ :=
                ind_mate c.1 (U_other b)
              rcases LV k with ⟨r, e⟩ | ⟨r, e⟩
              · exact ⟨r, (ind_one_iff (lap18 u p k) 0 _).mp (by omega)⟩
              · omega
          rw [lapBit_of (P := fun s => rotorOf (lapIter s Parity.blank cellU18) = otherBlock b ∧
            OnGamma (lapIter s Parity.blank) ⟨cellU18,Side.south⟩) c, lapBit_of (P := fun s => rotorOf (lapIter s Parity.blank (cellV18 b)) = b ∧
            OnGamma (lapIter s Parity.blank) ⟨cellV18 b,Side.north⟩) goal]
          exact Nat.le_refl 1
        · rw [lapBit_of_not (P := fun s => rotorOf (lapIter s Parity.blank cellU18) = otherBlock b ∧
            OnGamma (lapIter s Parity.blank) ⟨cellU18,Side.south⟩) c]
          exact Nat.zero_le _
    omega
  exact ⟨o1, o2, o3, hq, b1, b2, b3, ht, hg, by omega⟩

end TurmiteLean.Highways.PlateauEighteenLap
