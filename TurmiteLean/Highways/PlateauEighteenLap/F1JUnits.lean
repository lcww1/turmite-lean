import TurmiteLean.Highways.PlateauEighteenLap.F1FourUses

/-!
# The units of J when the heavy neighbour has no outward use

**General helpers.** The first three results are not restricted to laps 18 apart or to the case F1.
* `unequal_weight_parities_mask`: for odd returns u < v with equal return data, two sides of one cell whose weights have
  different parities put the cell on the return mask, and at u these two sides are not paired.
* `two_uses_opposite_parity`: if a side is used at exactly two laps of a range, these laps have different parities. This
  holds for the actual blank history without any assumption on the ends of the range.
* `edgeWeight_two_uses`: a side of weight 2 whose uses are confined to two laps is used at both. Not used here, and meant
  for later steps.

**Conditional scope of the F1 results.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return
data. The conclusions are necessary conditions on such a hypothetical pair in the case where the outward weight of X is 0
(`ZeroOut18`), for both tables of that case and both physical orientations b. It is not shown that a pair exists or that
none does. No periodicity of the history is assumed, and no stage is evaluated.

**Notation.** As in `F1Links`: m = `pairSide b` points from O to X, P is two steps from O towards X, J lies above P, and V
lies between U and J. w is the weight of the link V-J, which is the inward side of J, and o is the weight of the outward
side of J. L is the lap of the single visit to P, and e = `lap18 u p E` is the lap of the exceptional offset E, which is 0 or
3. L and e are laps, while E is an offset.

**F1 results.**
* `f1_j_at_L`: for every such E and L, the south side of J is used exactly at L, and its outward side at most at L and e. J
  starts the lap L in the block b, so that lap uses the link V-J.
* `f1_j_units`: J has 1 + o units in the block b and w - 1 in the other block, with o ≤ 2 and o + 1 ≤ w ≤ o + 3.
* `f1_j_profile`: all of this with common witnesses E, `slots` and L.
It is not shown that either possible outward use of J occurs, or that the visit to J at L is single. w and o are not
determined, and the order of L and e is left open.

**Argument.** The south side of J is the north side of P. On an active lap an outward use of J forces one of P, by the signed
column test, and a reflected loop does not reach J. In the block b, J pairs south with its inward side. If J started L in the
other block, that block would have w + 1 units and the block b at most the one unit at e, against `block_balance`, since
w ≥ 3. Thus on any lap other than L, a visit to J uses its north side and does not use its south side. The units of the
two blocks follow term by term.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The weight o of the outward side of J. -/
noncomputable def o18 (u v : Nat) (b : Rotor) : Nat :=
  edgeWeight u v ⟨cellJ18 b,pairSide b⟩

/-- L is the lap of the single visit to P: the inner statement of `F1Single18`. -/
def F1PWitness18 (u v : Nat) (b : Rotor) (L : Nat) : Prop :=
  let x := cellP18 b
  u ≤ L ∧ L < v ∧ L % 2 = 0 ∧ ActiveLap L ∧
    visitCount (lapIter L Parity.blank) x = 1 ∧
    OnGamma (lapIter L Parity.blank) ⟨x,Side.north⟩ ∧
    OnGamma (lapIter L Parity.blank) ⟨x,pairSide b⟩ ∧
    ∀ j, u ≤ j → j < v → (0 < visitCount (lapIter j Parity.blank) x ↔ j = L)

/-- The uses of J at the exceptional lap e and at the lap L of the visit to P. The outward use is only bounded: it is not
claimed at L or at e. -/
def F1JLinks18 (u v p : Nat) (b : Rotor) (E L : Nat) : Prop :=
  let e := lap18 u p E
  let x := cellJ18 b
  let m := pairSide b
  u ≤ e ∧ e < v ∧ e ≠ L ∧
    ¬ OnGamma (lapIter e Parity.blank) ⟨x,m.opposite⟩ ∧
    (∀ j, u ≤ j → j < v →
      (OnGamma (lapIter j Parity.blank) ⟨x,Side.south⟩ ↔ j = L) ∧
      (OnGamma (lapIter j Parity.blank) ⟨x,m⟩ → j = L ∨ j = e)) ∧
    rotorOf (lapIter L Parity.blank x) = b ∧
    OnGamma (lapIter L Parity.blank) ⟨x,m.opposite⟩ ∧
    OnGamma (lapIter L Parity.blank) ⟨cellV18 b,m⟩

/-- The weights of the sides of J and the units of its two blocks, in terms of w and o. -/
def F1JUnits18 (u v : Nat) (b : Rotor) : Prop :=
  let x := cellJ18 b
  let o := o18 u v b
  let w := w18 u v b
  edgeWeight u v ⟨x,Side.south⟩ = 1 ∧
    edgeWeight u v ⟨x,(pairSide b).opposite⟩ = w ∧
    o ≤ 2 ∧ blockUnits u v x b = 1 + o ∧
    blockUnits u v x (otherBlock b) + 1 = w ∧
    visitTotal u v x = w + o ∧ o + 1 ≤ w ∧ w ≤ o + 3

/-! ## Two general parity statements -/

/-- **Weights of different parities.** If the weights of the sides s and t of x have different parities, then x is on the
return mask, and at u the side s is not paired with t. -/
theorem unequal_weight_parities_mask (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (x : Cell) (s t : Side)
    (hne : edgeWeight u v ⟨x,s⟩ % 2 ≠ edgeWeight u v ⟨x,t⟩ % 2) :
    returnMask u v x ∧ (tiling (lapIter u Parity.blank) x).mate s ≠ t := by
  have hδ := labelDifference_admissible u v hu hv h
  have ne : labelDifference u v ⟨x,s⟩ ≠ labelDifference u v ⟨x,t⟩ := by
    intro e
    have e' := congrArg Fin.val e
    rw [delta_val, delta_val] at e'
    have w1 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨x,s⟩
    have w2 := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨x,t⟩
    omega
  refine ⟨betaExchange_changeMask_of_sides_ne hδ x s t ne, fun e => ne ?_⟩
  have a : labelDifference u v ⟨x,(tiling (lapIter u Parity.blank) x).mate s⟩ = labelDifference u v ⟨x,s⟩ :=
    hδ.arc_constant ⟨x,s⟩
  rw [e] at a
  exact a.symm

/-- The counter of a side does not change over laps that do not use it. -/
private theorem countAt_silent (a : Nat) (q : LatticeHalfEdge) (n : Nat)
    (h : ∀ j, a ≤ j → j < a + n → ¬ OnGamma (lapIter j Parity.blank) q) : countAt (a+n) q = countAt a q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : countAt (a+(n+1)) q = countAt (a+n) q + ind (a+n) 0 q := countAt_step (a+n) q
    have z := (ind_zero_iff (a+n) 0 q).mpr (h (a+n) (Nat.le_add_right _ _) (by omega))
    rw [e, z, ih fun j h1 h2 => h j h1 (by omega)]
    rfl

/-- Two consecutive uses of a side have different parities. -/
private theorem consecutive_uses (q : LatticeHalfEdge) (a c : Nat) (hac : a < c)
    (ha : OnGamma (lapIter a Parity.blank) q) (hc : OnGamma (lapIter c Parity.blank) q)
    (h : ∀ j, a < j → j < c → ¬ OnGamma (lapIter j Parity.blank) q) : a % 2 ≠ c % 2 := by
  have s := countAt_silent (a+1) q (c-(a+1)) fun j h1 h2 => h j (by omega) (by omega)
  rw [show a + 1 + (c-(a+1)) = c by omega, countAt_step, (ind_one_iff a 0 q).mpr ha] at s
  have pa := countAt_mod_two_on_gamma a q ha
  have pc := countAt_mod_two_on_gamma c q hc
  omega

/-- **Two uses.** If the side q is used in [u, v) exactly at the two laps a and c, in either order, then a and c have
different parities. -/
theorem two_uses_opposite_parity (u v : Nat) (q : LatticeHalfEdge) (a c : Nat)
    (ha : u ≤ a ∧ a < v) (hc : u ≤ c ∧ c < v) (hne : a ≠ c)
    (huses : ∀ j, u ≤ j → j < v → (OnGamma (lapIter j Parity.blank) q ↔ j = a ∨ j = c)) :
    a % 2 ≠ c % 2 := by
  have ga := (huses a ha.1 ha.2).mpr (Or.inl rfl)
  have gc := (huses c hc.1 hc.2).mpr (Or.inr rfl)
  rcases Nat.lt_or_gt_of_ne hne with l | l
  · exact consecutive_uses q a c l ga gc fun j h1 h2 g => by
      have := (huses j (by omega) (by omega)).mp g
      omega
  · exact (consecutive_uses q c a l gc ga fun j h1 h2 g => by
      have := (huses j (by omega) (by omega)).mp g
      omega).symm

/-! ## Sums with one or two nonzero places -/

/-- The indicator of the place d. -/
private def at_ (d k : Nat) : Nat := if k = d then 1 else 0

private theorem at_val (d k : Nat) : (k = d → at_ d k = 1) ∧ (k ≠ d → at_ d k = 0) :=
  ⟨fun e => ite_eq_left e, fun e => ite_eq_right e⟩

private theorem at_sum (d n : Nat) : (d < n → slotSum (at_ d) n = 1) ∧ (n ≤ d → slotSum (at_ d) n = 0) := by
  induction n with
  | zero => exact ⟨fun l => absurd l (Nat.not_lt_zero d), fun _ => rfl⟩
  | succ n ih =>
    have e : slotSum (at_ d) (n+1) = slotSum (at_ d) n + at_ d n := rfl
    have k := at_val d n
    omega

/-- **Weight two.** If all uses of q in [u, v) are at the two distinct laps a and c and q has weight 2, then q is used at
both. With `two_uses_opposite_parity`, a and c then have different parities. -/
theorem edgeWeight_two_uses (u v : Nat) (q : LatticeHalfEdge) (a c : Nat)
    (ha : u ≤ a ∧ a < v) (hc : u ≤ c ∧ c < v) (hne : a ≠ c)
    (hconf : ∀ j, u ≤ j → j < v → OnGamma (lapIter j Parity.blank) q → j = a ∨ j = c)
    (h2 : edgeWeight u v q = 2) :
    ∀ j, u ≤ j → j < v → (OnGamma (lapIter j Parity.blank) q ↔ j = a ∨ j = c) := by
  have e : ∀ n, indSum u q n = slotSum (fun k => ind u k q) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show indSum u q n + ind u n q = slotSum (fun k => ind u k q) n + ind u n q
      rw [ih]
  rw [edgeWeight_eq u v (by omega), e] at h2
  have sat := slotSum_saturated (fun k => ind u k q) (fun k => at_ (a-u) k + at_ (c-u) k) (v-u)
    (fun k hk => by
      show ind u k q ≤ at_ (a-u) k + at_ (c-u) k
      have l := ind_le_one u k q
      have xa := at_val (a-u) k
      have xc := at_val (c-u) k
      by_cases g : OnGamma (lapIter (u+k) Parity.blank) q
      · have := hconf (u+k) (by omega) (by omega) g
        omega
      · rw [(ind_zero_iff u k q).mpr g]
        exact Nat.zero_le _)
    (by
      rw [slotSum_add, h2, (at_sum (a-u) (v-u)).1 (by omega), (at_sum (c-u) (v-u)).1 (by omega)]
      exact Nat.le_refl 2)
  intro j hj hjv
  refine ⟨hconf j hj hjv, fun g => ?_⟩
  have s : ind u (j-u) q = at_ (a-u) (j-u) + at_ (c-u) (j-u) := sat (j-u) (by omega)
  have xa := at_val (a-u) (j-u)
  have xc := at_val (c-u) (j-u)
  have k := (ind_one_iff u (j-u) q).mp (by omega)
  rwa [Nat.add_sub_cancel' hj] at k

/-! ## One lap at a cell -/

private theorem rotor_cases (b r : Rotor) : r = b ∨ r = otherBlock b := by cases b <;> cases r <;> decide

private theorem other_ne (b : Rotor) : b ≠ otherBlock b := by cases b <;> decide

private theorem ind_iff {t : Nat} {q q' : LatticeHalfEdge}
    (h : OnGamma (lapIter t Parity.blank) q ↔ OnGamma (lapIter t Parity.blank) q') : ind t 0 q = ind t 0 q' := by
  by_cases g : OnGamma (lapIter t Parity.blank) q'
  · rw [(ind_one_iff t 0 q').mpr g, (ind_one_iff t 0 q).mpr (h.mpr g)]
  · rw [(ind_zero_iff t 0 q').mpr g, (ind_zero_iff t 0 q).mpr fun k => g (h.mp k)]

/-- The side paired with s is used exactly when s is used. -/
private theorem ind_mate {t : Nat} {x : Cell} {c : Rotor} {s s' : Side}
    (hr : rotorOf (lapIter t Parity.blank x) = c) (hm : (Tile.ofRotor (oddColour x) c).mate s = s') :
    ind t 0 ⟨x,s'⟩ = ind t 0 ⟨x,s⟩ := by
  have k := onGamma_mate (lapIter t Parity.blank) x s
  rw [tiling_apply, hr, hm] at k
  exact ind_iff k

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

/-- Block balance for b and the other block. -/
private theorem balance (u v : Nat) (huv : u < v) (h : BlankReturnDataEq u v) (x : Cell) (b : Rotor) :
    blockUnits u v x b ≤ blockUnits u v x (otherBlock b) + 1 ∧
    blockUnits u v x (otherBlock b) ≤ blockUnits u v x b + 1 := by
  have k := block_balance u v (Nat.le_of_lt huv) x (h.2.1 x)
  cases b
  · exact k
  · exact k.symm

/-! ## The sides of J on one lap -/

/-- The south use of J at the lap t. -/
private noncomputable def js (b : Rotor) (t : Nat) : Nat := ind t 0 ⟨cellJ18 b,Side.south⟩
/-- The outward use of J. -/
private noncomputable def jo (b : Rotor) (t : Nat) : Nat := ind t 0 ⟨cellJ18 b,pairSide b⟩
/-- The inward use of J, that is, the use of the link V-J. -/
private noncomputable def ji (b : Rotor) (t : Nat) : Nat := ind t 0 ⟨cellJ18 b,(pairSide b).opposite⟩

/-- **One lap at J.** In the block b it pairs south with its inward side and north with its outward side, in the other block
south with outward and north with inward. -/
private theorem J_lap (t : Nat) (b : Rotor) :
    (rotorOf (lapIter t Parity.blank (cellJ18 b)) = b ∧ ji b t = js b t ∧
      unitAt (cellJ18 b) b t = js b t + jo b t ∧ unitAt (cellJ18 b) (otherBlock b) t = 0) ∨
    (rotorOf (lapIter t Parity.blank (cellJ18 b)) = otherBlock b ∧ jo b t = js b t ∧
      unitAt (cellJ18 b) b t = 0 ∧ unitAt (cellJ18 b) (otherBlock b) t = js b t + ji b t) := by
  have e : ind t 0 ⟨cellJ18 b,Side.north⟩ + js b t = visitCount (lapIter t Parity.blank) (cellJ18 b) := ind_ns t 0 _
  rcases rotor_cases b (rotorOf (lapIter t Parity.blank (cellJ18 b))) with r | r
  · have x1 : ji b t = js b t := ind_mate r (by cases b <;> decide)
    have x2 : jo b t = ind t 0 ⟨cellJ18 b,Side.north⟩ := ind_mate r (by cases b <;> decide)
    exact Or.inl ⟨r, x1, by rw [unitAt_in r]; omega, unitAt_out fun g => other_ne b (r.symm.trans g)⟩
  · have x1 : jo b t = js b t := ind_mate r (by cases b <;> decide)
    have x2 : ji b t = ind t 0 ⟨cellJ18 b,Side.north⟩ := ind_mate r (by cases b <;> decide)
    exact Or.inr ⟨r, x1, unitAt_out fun g => other_ne b (g.symm.trans r), by rw [unitAt_in r]; omega⟩

/-- The south side of J is the north side of P. -/
private theorem south_J (σ : SymbolField) (b : Rotor) :
    OnGamma σ ⟨cellJ18 b,Side.south⟩ ↔ OnGamma σ ⟨cellP18 b,Side.north⟩ := by
  have e : cross ⟨cellP18 b,Side.north⟩ = ⟨cellJ18 b,Side.south⟩ := by cases b <;> rfl
  rw [← e]
  exact onGamma_cross σ _

/-- The inward side of J is the outward side of V. -/
private theorem inward_J (σ : SymbolField) (b : Rotor) :
    OnGamma σ ⟨cellJ18 b,(pairSide b).opposite⟩ ↔ OnGamma σ ⟨cellV18 b,pairSide b⟩ := by
  have e : cross ⟨cellV18 b,pairSide b⟩ = ⟨cellJ18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e]
  exact onGamma_cross σ _

/-- On an active lap an outward use of J forces the outward use of P, on whichever ray the other crossing lies. -/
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

/-- A reflected loop uses no side of J. -/
private theorem J_loop (t : Nat) (b : Rotor) (s : Side) (h : WestLoopAt t ∨ EastLoopAt t) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨cellJ18 b,s⟩ :=
  (visitCount_zero_iff _ _).mp (reflected_loop_above_zero t h (cellJ18 b) (Int.le_refl 1)) s

private theorem visited {σ : SymbolField} {x : Cell} {s : Side} (g : OnGamma σ ⟨x,s⟩) : 0 < visitCount σ x :=
  Nat.pos_of_ne_zero fun z => (visitCount_zero_iff σ x).mp z s g

/-! ## The uses of J by laps and by offsets -/

/-- The uses of J at any lap, except the block at L. -/
private theorem J_uses {u v p : Nat} {b : Rotor} (h18 : v = u + 18) (hc : CommonClock18 u v b p) {E : Nat} {slots : List Nat}
    (hl : F1LinksAt u p b E slots) (hx : F1Exceptional18 u p b E) {L : Nat} (hL : F1PWitness18 u v b L) :
    E < 18 ∧ lap18 u p E ≠ L ∧
      ¬ OnGamma (lapIter (lap18 u p E) Parity.blank) ⟨cellJ18 b,(pairSide b).opposite⟩ ∧
      ∀ j, u ≤ j → j < v →
        (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,Side.south⟩ ↔ j = L) ∧
        (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,pairSide b⟩ → j = L ∨ j = lap18 u p E) := by
  obtain ⟨-, -, -, -, -, north, out, uniq⟩ := hL
  have hE : E < 18 := by
    rcases hl.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  refine ⟨hE, fun e => ?_, fun g => hx.1 ((inward_J _ b).mp g), fun j hj hjv => ⟨⟨fun g => ?_, fun g => ?_⟩, fun g => ?_⟩⟩
  · -- the exceptional lap crosses row zero at X, the lap L uses the outward side of P
    have k := P_crossing _ b ((hl.2 E hE).2.2.2.2.2.1.mpr rfl).1
    rw [e] at k
    exact k out
  · exact (uniq j hj hjv).mp (visited ((south_J _ b).mp g))
  · rw [g]
    exact (south_J _ b).mpr north
  · obtain ⟨k, hk, ek, -⟩ := (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.2 j hj hjv
    by_cases e : k = E
    · exact Or.inr (by rw [← ek, e])
    · refine Or.inl ?_
      by_cases act : ActiveLap j
      · exact (uniq j hj hjv).mp (visited (J_active j b act g))
      · rw [← ek] at act g
        exact absurd g (J_loop _ b _ (((hl.2 k hk).2.2.2.2.2.2.2.1 e act).elim (loop_or _ _) (loop_or _ _)))

/-- The offset l of L and the uses of J at each offset. -/
private theorem J_offsets {u v p : Nat} {b : Rotor} (h18 : v = u + 18) (hc : CommonClock18 u v b p) {E : Nat} {slots : List Nat}
    (hl : F1LinksAt u p b E slots) (hx : F1Exceptional18 u p b E) {L : Nat} (hL : F1PWitness18 u v b L) :
    ∃ l, l < 18 ∧ lap18 u p l = L ∧
      ∀ k, k < 18 → js b (lap18 u p k) = at_ l k ∧ jo b (lap18 u p k) ≤ at_ l k + at_ E k := by
  obtain ⟨hE, -, -, uses⟩ := J_uses h18 hc hl hx hL
  obtain ⟨-, win, sur⟩ := lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1
  obtain ⟨l, h1, el, only⟩ := sur L hL.1 hL.2.1
  obtain ⟨c, -, -, onlyE⟩ := sur (lap18 u p E) (win E hE).1 (win E hE).2.1
  refine ⟨l, h1, el, fun k hk => ?_⟩
  obtain ⟨a1, a2⟩ := uses _ (win k hk).1 (win k hk).2.1
  have x1 := at_val l k
  have x2 := at_val E k
  constructor
  · by_cases e : k = l
    · rw [x1.1 e]
      exact (ind_one_iff _ 0 _).mpr (a1.mpr (by rw [e, el]))
    · rw [x1.2 e]
      exact (ind_zero_iff _ 0 _).mpr fun g => e (only k hk (a1.mp g))
  · by_cases g : OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨cellJ18 b,pairSide b⟩
    · have b1 : jo b (lap18 u p k) ≤ 1 := ind_le_one _ 0 _
      rcases a2 g with e | e
      · have := x1.1 (only k hk e)
        omega
      · have := x2.1 ((onlyE k hk e).trans (onlyE E hE rfl).symm)
        omega
    · have z : jo b (lap18 u p k) = 0 := (ind_zero_iff _ 0 _).mpr g
      omega

private theorem w_slots (u v p : Nat) (h18 : v = u + 18) (b : Rotor) :
    w18 u v b = slotSum (fun k => ji b (lap18 u p k)) 18 :=
  (edgeWeight_slots u v p h18 _).trans (slotSum_congr _ _ 18 fun _ _ => (ind_iff (inward_J _ b)).symm)

/-! ## The final statements -/

/-- **J at the lap L.** For all E, `slots` and L with the stated properties, J starts the lap L in the block b, so this lap
uses the link V-J. An outward use of J is possible only at L and at the exceptional lap, and is not claimed at either. -/
theorem f1_j_at_L (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots)
    (L : Nat) (hL : F1PWitness18 u v b L) :
    F1JLinks18 u v p b E L := by
  have hx := f1_exceptional_parity u v hu hv huv h18 h b p hb hc hz E slots hl
  obtain ⟨hE, ne, inw, uses⟩ := J_uses h18 hc hl hx hL
  obtain ⟨l, h1, el, off⟩ := J_offsets h18 hc hl hx hL
  have win := (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1 E hE
  have w3 := (f1_four_uses u v hu hv huv h18 h b p hb hc hz).2.2.2.2.1
  have rot : rotorOf (lapIter L Parity.blank (cellJ18 b)) = b := by
    refine (rotor_cases b _).resolve_right fun r => ?_
    -- all w inward uses and the south use at L would start in the other block, and at most one unit in the block b
    have notb : ∀ k, rotorOf (lapIter (lap18 u p k) Parity.blank (cellJ18 b)) = b → k ≠ l := fun k g e => by
      rw [e, el] at g
      exact other_ne b (g.symm.trans r)
    have outer := slotSum_congr (fun k => unitAt (cellJ18 b) (otherBlock b) (lap18 u p k))
      (fun k => at_ l k + ji b (lap18 u p k)) 18 fun k hk => by
        show unitAt (cellJ18 b) (otherBlock b) (lap18 u p k) = at_ l k + ji b (lap18 u p k)
        obtain ⟨a1, -⟩ := off k hk
        rcases J_lap (lap18 u p k) b with ⟨g, e⟩ | ⟨-, e⟩
        · have := (at_val l k).2 (notb k g)
          omega
        · omega
    have inner := slotSum_mono (fun k => unitAt (cellJ18 b) b (lap18 u p k)) (at_ E) 18 fun k hk => by
      show unitAt (cellJ18 b) b (lap18 u p k) ≤ at_ E k
      obtain ⟨a1, a2⟩ := off k hk
      rcases J_lap (lap18 u p k) b with ⟨g, e⟩ | ⟨-, e⟩
      · have := (at_val l k).2 (notb k g)
        omega
      · omega
    have bal := (balance u v huv h (cellJ18 b) b).2
    rw [units_slots u v p h18, units_slots u v p h18, outer, slotSum_add, (at_sum l 18).1 h1, ← w_slots u v p h18] at bal
    rw [(at_sum E 18).1 hE] at inner
    omega
  have link : OnGamma (lapIter L Parity.blank) ⟨cellJ18 b,(pairSide b).opposite⟩ := by
    have s : js b L = 1 := (ind_one_iff L 0 _).mpr ((uses L hL.1 hL.2.1).1.mpr rfl)
    rcases J_lap L b with ⟨-, e, -⟩ | ⟨r, -⟩
    · exact (ind_one_iff L 0 _).mp (e.trans s)
    · exact absurd (rot.symm.trans r) (other_ne b)
  exact ⟨win.1, win.2.1, ne, inw, uses, rot, link, (inward_J _ b).mp link⟩

/-- **The units of J.** The block b has the south use at L and all outward uses, the other block the remaining w - 1 uses of
the link V-J. -/
theorem f1_j_units (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    F1JUnits18 u v b := by
  obtain ⟨E, slots, hl, hx⟩ := f1_links_and_exception u v hu hv huv h18 h b p hb hc hz
  obtain ⟨-, -, L, hL⟩ := f1_single_visit u v hu hv huv h18 h b p hb hc hz
  have rot := (f1_j_at_L u v hu hv huv h18 h b p hb hc hz E slots hl L hL).2.2.2.2.2.1
  obtain ⟨hE, -⟩ := J_uses h18 hc hl hx hL
  obtain ⟨l, h1, el, off⟩ := J_offsets h18 hc hl hx hL
  have one := (at_sum l 18).1 h1
  have ew := w_slots u v p h18 b
  have eo : o18 u v b = slotSum (fun k => jo b (lap18 u p k)) 18 := edgeWeight_slots u v p h18 _
  have ei : edgeWeight u v ⟨cellJ18 b,(pairSide b).opposite⟩ = w18 u v b := (edgeWeight_slots u v p h18 _).trans ew.symm
  have es : edgeWeight u v ⟨cellJ18 b,Side.south⟩ = 1 :=
    (edgeWeight_slots u v p h18 _).trans ((slotSum_congr _ _ 18 fun k hk => (off k hk).1).trans one)
  have o2 : o18 u v b ≤ 2 := by
    have k := slotSum_mono (fun k => jo b (lap18 u p k)) (fun k => at_ l k + at_ E k) 18 fun k hk => (off k hk).2
    rw [slotSum_add, one, (at_sum E 18).1 hE] at k
    omega
  -- a lap that starts in the other block is not L, so it does not use the south side
  have notl : ∀ k, rotorOf (lapIter (lap18 u p k) Parity.blank (cellJ18 b)) = otherBlock b → at_ l k = 0 :=
    fun k g => (at_val l k).2 fun e => by
      rw [e, el] at g
      exact other_ne b (rot.symm.trans g)
  have inner : blockUnits u v (cellJ18 b) b = 1 + o18 u v b := by
    rw [units_slots u v p h18, eo, ← one, ← slotSum_add]
    refine slotSum_congr _ _ 18 fun k hk => ?_
    show unitAt (cellJ18 b) b (lap18 u p k) = at_ l k + jo b (lap18 u p k)
    obtain ⟨a1, -⟩ := off k hk
    rcases J_lap (lap18 u p k) b with ⟨-, e⟩ | ⟨g, e⟩
    · omega
    · have := notl k g
      omega
  have outer : blockUnits u v (cellJ18 b) (otherBlock b) + 1 = w18 u v b := by
    rw [units_slots u v p h18, ew, ← one, ← slotSum_add]
    refine slotSum_congr _ _ 18 fun k hk => ?_
    show unitAt (cellJ18 b) (otherBlock b) (lap18 u p k) + at_ l k = ji b (lap18 u p k)
    obtain ⟨a1, -⟩ := off k hk
    rcases J_lap (lap18 u p k) b with ⟨-, e⟩ | ⟨g, e⟩
    · omega
    · have := notl k g
      omega
  have tot : visitTotal u v (cellJ18 b) = w18 u v b + o18 u v b := by
    rw [visitTotal_eq_east_add_west (Nat.le_of_lt huv), ← ei]
    cases b
    · rfl
    · exact Nat.add_comm _ _
  have bal := balance u v huv h (cellJ18 b) b
  exact ⟨es, ei, o2, inner, outer, tot, by omega, by omega⟩

/-- **The profile of J**, with the same E, `slots` and L in all statements. -/
theorem f1_j_profile (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    ∃ E slots L, F1LinksAt u p b E slots ∧ F1Exceptional18 u p b E ∧
      F1PWitness18 u v b L ∧ F1JLinks18 u v p b E L ∧ F1JUnits18 u v b := by
  obtain ⟨E, slots, hl, hx⟩ := f1_links_and_exception u v hu hv huv h18 h b p hb hc hz
  obtain ⟨-, -, L, hL⟩ := f1_single_visit u v hu hv huv h18 h b p hb hc hz
  exact ⟨E, slots, L, hl, hx, hL, f1_j_at_L u v hu hv huv h18 h b p hb hc hz E slots hl L hL,
    f1_j_units u v hu hv huv h18 h b p hb hc hz⟩

end TurmiteLean.Highways.PlateauEighteenLap
