import TurmiteLean.Highways.PlateauEighteenLap.Profiles
import TurmiteLean.Highways.PlateauSixteenLap.YBlockOrder
import TurmiteLean.Highways.PlateauSixteenLap.ActiveCrossings

/-!
# The common clock and the visits to the light neighbour at separation eighteen

**Conditional scope.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return data. All
statements about the history are necessary conditions on such a hypothetical pair. It is not shown that one exists or that
none does. No periodicity of the history is assumed, and no stage is evaluated.

**Cells and blocks.** b is the rotor of the side of O = (0, 0) of weight 12 (`Heavy18`), in the physical orientation. A is
the block b and B is `otherBlock b`. X = `pairCell b` is the neighbour on the side of weight 12 and Y = `lightCell b` the
one on the side of weight 8.

**Index.** `lap18 u p k` is the lap k places after p in the cyclic order of [u, v), where u follows v - 1. The number k is an
offset from the even lap p, not a stage. At O, X and Y the symbols at v and u agree, since these cells are off the return
mask. This is all that is used to pass from v - 1 to u, together with the equality of the two tilings for mirror pairing.

**The schedule.** N and S are single visits to Y through its north and its south side.

  offset        0   1 2   3   4 5   6 7   8 9   10 11   12 13   14 15   16 17
  block at O    B   A A   B   A A   B B   A A   B  B    A  A    B  B    A  A
  visits to O   2   1 1   2   1 1   1 1   1 1   1  1    1  1    1  1    1  1
  Y             N   - -   N   - -   S S   - -   N  N    -  -    S  S    -  -

The inward side of X is used exactly where O is in A and at the two double visits. Only this use is described at X.

**Argument.** O has two double visits in [u, v), both from the first symbol of B. Between them the number of single visits
is 2 modulo 4, so one of the two laps is even; it is p. There Y uses its north side only, hence starts from an even symbol.
A single visit to O at offset 3 would give a south use of Y at offset 4, where O is still in B. By mirror pairing Y would
use its south side at offset 5, but there O is in A and Y is not visited. So the second double visit is at offset 3, and the
symbols of O and Y determine the remaining offsets.

**Results.** `north_only_parity` holds for the blank history at every return. `lap18_window` is the arithmetic of the index.
`eighteen_lap_clock` is the schedule. `lap18_succ`, `lap18_symbol_step` and `lap18_south_pair` are the cyclic steps, stated
for further use at X.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The lap at the cyclic offset k from p, as an absolute lap in [u, u + 18). -/
def lap18 (u p k : Nat) : Nat := u + ((p - u + k) % 18)

/-- The side of the origin with rotor b has weight 12. -/
def Heavy18 (u v : Nat) (b : Rotor) : Prop :=
  edgeWeight u v ⟨(0,0), pairSide b⟩ = 12

/-- The schedule by offsets from the even lap p: the block and the visits at O, the inward use of X and all uses of Y. -/
def CommonClock18 (u v : Nat) (b : Rotor) (p : Nat) : Prop :=
  u ≤ p ∧ p < v ∧ p % 2 = 0 ∧
  ∀ k, k < 18 →
    let σ := lapIter (lap18 u p k) Parity.blank
    let y := lightCell b
    (rotorOf (σ (0,0)) = otherBlock b ↔ k ∈ [0,3,6,7,10,11,14,15]) ∧
    (visitCount σ (0,0) = 2 ↔ k = 0 ∨ k = 3) ∧
    (visitCount σ (0,0) = 1 ↔ k ≠ 0 ∧ k ≠ 3) ∧
    (OnGamma σ ⟨pairCell b,(pairSide b).opposite⟩ ↔ k ∈ [0,1,2,3,4,5,8,9,12,13,16,17]) ∧
    visitCount σ y ≤ 1 ∧
    ¬ OnGamma σ ⟨y,pairSide (otherBlock b)⟩ ∧
    (OnGamma σ ⟨y,(pairSide (otherBlock b)).opposite⟩ ↔ visitCount σ y = 1) ∧
    (OnGamma σ ⟨y,Side.north⟩ ↔ k ∈ [0,3,10,11]) ∧
    (OnGamma σ ⟨y,Side.south⟩ ↔ k ∈ [6,7,14,15])

/-! ## The symbol at a north-only visit -/

/-- **North-only visits.** If the lap at t uses the north and not the south side of a cell of row zero, the symbol there has
the parity of t: the south counter is even and the north counter has the parity of t. -/
theorem north_only_parity (t : Nat) (i : Int)
    (hn : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩)
    (hs : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.south⟩) :
    (lapIter t Parity.blank (i,0)).val % 2 = t % 2 := by
  have cn := countAt_mod_two_on_gamma t _ hn
  have cs : countAt t ⟨(i,0),Side.south⟩ % 2 = 0 := axis_bit_off t i hs
  have e := blankVisitTotal_eq_north_add_south t (i,0)
  rw [← countAt_eq, ← countAt_eq] at e
  rw [blank_symbol_val_eq_visitTotal_mod_four t (i,0)]
  omega

/-! ## The cyclic index -/

/-- **The index.** Offset 0 is p, the offsets keep the parity because p is even, and 0, ..., 17 enumerate [u, v). -/
theorem lap18_window (u v p : Nat) (h18 : v = u + 18)
    (hp : u ≤ p) (hpv : p < v) (he : p % 2 = 0) :
    lap18 u p 0 = p ∧
    (∀ k, k < 18 → u ≤ lap18 u p k ∧ lap18 u p k < v ∧ lap18 u p k % 2 = k % 2) ∧
    (∀ t, u ≤ t → t < v → ∃ k, k < 18 ∧ lap18 u p k = t ∧
      ∀ j, j < 18 → lap18 u p j = t → j = k) := by
  subst h18
  unfold lap18
  refine ⟨by omega, fun k _ => by omega, fun t ht htv => ⟨(t - u + 18 - (p - u)) % 18, by omega, by omega, ?_⟩⟩
  intro j hj e
  omega

/-- The next offset is the cyclic successor in [u, v), where u follows v - 1. -/
theorem lap18_succ (u v p k : Nat) (h18 : v = u + 18) :
    lap18 u p (k+1) = if lap18 u p k + 1 = v then u else lap18 u p k + 1 := by
  subst h18
  unfold lap18
  split <;> omega

/-- At (0, 0), (1, 0) and (-1, 0) the symbol at v is that at u. -/
private theorem join_symbol (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int)
    (hi : i = 0 ∨ i = 1 ∨ i = -1) : lapIter v Parity.blank (i,0) = lapIter u Parity.blank (i,0) := by
  rw [field_eq_toggle u v hu hv h]
  refine toggleOn_of_not _ fun hx => ?_
  have k := mask_ne u v hu hv h i hx
  omega

/-- **The symbol step.** At (0, 0), (1, 0) and (-1, 0) the symbol advances by the visit count from each offset to the next,
also from v - 1 to u. -/
theorem lap18_symbol_step (u v p : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i = 0 ∨ i = 1 ∨ i = -1) (k : Nat) :
    lapIter (lap18 u p (k+1)) Parity.blank (i,0) = lapIter (lap18 u p k) Parity.blank (i,0) +
      increment (visitCount (lapIter (lap18 u p k) Parity.blank) (i,0)) := by
  rw [lap18_succ u v p k h18]
  split
  · next e => rw [← join_symbol u v hu hv h i hi, ← e]; exact symbol_step _ 0 _
  · exact symbol_step _ 0 _

/-- **Mirror pairing.** An even offset and the next one use the south sides of the same cells of row zero, also from v - 1
to u, where the tilings at v and u agree. -/
theorem lap18_south_pair (u v p : Nat) (h18 : v = u + 18) (h : BlankReturnDataEq u v) (hp : u ≤ p) (he : p % 2 = 0)
    (k : Nat) (hk : k % 2 = 0) (i : Int) :
    OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨(i,0),Side.south⟩ ↔
      OnGamma (lapIter (lap18 u p (k+1)) Parity.blank) ⟨(i,0),Side.south⟩ := by
  have even : lap18 u p k % 2 = 0 := by unfold lap18; omega
  have m : OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨(i,0),Side.south⟩ ↔
      OnGamma (lapIter (lap18 u p k + 1) Parity.blank) ⟨(i,0),Side.south⟩ := mirror_pairing _ even i
  rw [lap18_succ u v p k h18]
  split
  · next e =>
    have ht : tiling (lapIter v Parity.blank) = tiling (lapIter u Parity.blank) := by
      funext x
      rw [tiling_apply, tiling_apply, h.2.1 x]
    rw [← onGamma_eq_of_tiling ht, ← e]
    exact m
  · exact m

/-! ## Residues relative to the block b -/

/-- The symbol relative to the block b: 0, 1 in the block b and 2, 3 in the other block. -/
private def res (b : Rotor) (a : Symbol) : Nat := (a.val + (if b = .left then 0 else 2)) % 4

private theorem res_table : ∀ (b : Rotor) (a : Symbol), res b a < 4 ∧ (res b a < 2 → rotorOf a = b) ∧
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

private theorem light_column (b : Rotor) : ∃ i : Int, (i = 0 ∨ i = 1 ∨ i = -1) ∧ lightCell b = (i,0) := by
  cases b
  · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨-1, Or.inr (Or.inr rfl), rfl⟩

/-! ## One lap -/

private theorem origin_same (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) b).mate Side.south = pairSide b := by cases b <;> decide

private theorem origin_other (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) (otherBlock b)).mate Side.south = pairSide (otherBlock b) := by cases b <;> decide

/-- In the block b the south side of Y is paired with its outward side. -/
private theorem light_same (b : Rotor) :
    (Tile.ofRotor (oddColour (lightCell b)) b).mate Side.south = pairSide (otherBlock b) := by cases b <;> decide

/-- In the other block the south side of Y is paired with its inward side. -/
private theorem light_other (b : Rotor) :
    (Tile.ofRotor (oddColour (lightCell b)) (otherBlock b)).mate Side.south = (pairSide (otherBlock b)).opposite := by
  cases b <;> decide

private theorem side_opposite (b : Rotor) : (pairSide b).opposite = pairSide (otherBlock b) := by cases b <;> rfl

private theorem heavy_edge (b : Rotor) :
    cross ⟨(0,0), pairSide b⟩ = ⟨pairCell b, (pairSide b).opposite⟩ := by cases b <;> rfl

private theorem light_edge (b : Rotor) :
    cross ⟨(0,0), pairSide (otherBlock b)⟩ = ⟨lightCell b, (pairSide (otherBlock b)).opposite⟩ := by cases b <;> rfl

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

/-- With O and Y both in the other block, the lap at row zero is the reflected loop through O and Y, which does not use the
side of O towards X. -/
private theorem light_loop (b : Rotor) (t : Nat) (hO : rotorOf (lapIter t Parity.blank (0,0)) = otherBlock b)
    (hY : rotorOf (lapIter t Parity.blank (lightCell b)) = otherBlock b) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(0,0),pairSide b⟩ := by
  cases b
  · have hY' : rotorOf (lapIter t Parity.blank (1,0)) = .right := hY
    have hO' : rotorOf (lapIter t Parity.blank (0,0)) = .right := hO
    have hl : EastLoopAt t := ⟨by rw [tiling_apply, hO']; decide, by rw [tiling_apply, hY']; decide⟩
    rw [east_loop_ports_iff t hl]
    decide
  · have hY' : rotorOf (lapIter t Parity.blank (-1,0)) = .left := hY
    have hO' : rotorOf (lapIter t Parity.blank (0,0)) = .left := hO
    have hl : WestLoopAt t := ⟨by rw [tiling_apply, hO']; decide, by rw [tiling_apply, hY']; decide⟩
    rw [west_loop_ports_iff t hl]
    decide

/-- One lap. a and y are the residues of O and Y, m and w their visit counts, x is the inward use of X, and i, s and n are the
uses of the inward, the south and the north side of Y. -/
private def LapFacts (a y m w x i s n : Nat) : Prop :=
  (a < 4 ∧ y < 4 ∧ i = w) ∧
  (a < 2 → m = 1 ∧ w = 0 ∧ x = 1 ∧ s = 0 ∧ n = 0) ∧
  (2 ≤ a → 1 ≤ m ∧ m ≤ 2 ∧ w = 1 ∧ m = x + 1) ∧
  (2 ≤ a → y < 2 → s = 0 ∧ n = 1) ∧ (2 ≤ a → 2 ≤ y → s = 1 ∧ n = 0) ∧
  (m = 2 → a = 2 ∧ y < 2)

private theorem lap_facts (b : Rotor) (t : Nat)
    (hout : ¬ OnGamma (lapIter t Parity.blank) ⟨lightCell b, pairSide (otherBlock b)⟩)
    (hA : ¬ blockDouble (0,0) b t) :
    LapFacts (res b (lapIter t Parity.blank (0,0))) (res b (lapIter t Parity.blank (lightCell b)))
      (visitCount (lapIter t Parity.blank) (0,0)) (visitCount (lapIter t Parity.blank) (lightCell b))
      (ind t 0 ⟨pairCell b,(pairSide b).opposite⟩)
      (ind t 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩) (ind t 0 ⟨lightCell b,Side.south⟩)
      (ind t 0 ⟨lightCell b,Side.north⟩) := by
  obtain ⟨a4, aS, aO, aP⟩ := res_table b (lapIter t Parity.blank (0,0))
  obtain ⟨y4, yS, yO, -⟩ := res_table b (lapIter t Parity.blank (lightCell b))
  have eO : ind t 0 ⟨(0,0),pairSide b⟩ + ind t 0 ⟨(0,0),(pairSide b).opposite⟩ =
    visitCount (lapIter t Parity.blank) (0,0) := ind_opp t 0 _ _
  rw [side_opposite] at eO
  have eY : ind t 0 ⟨lightCell b,pairSide (otherBlock b)⟩ + ind t 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩ =
    visitCount (lapIter t Parity.blank) (lightCell b) := ind_opp t 0 _ _
  have eN : ind t 0 ⟨lightCell b,Side.south⟩ + ind t 0 ⟨lightCell b,Side.north⟩ =
    visitCount (lapIter t Parity.blank) (lightCell b) := ind_opp t 0 _ Side.south
  have eC : ind t 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩ = ind t 0 ⟨(0,0),pairSide (otherBlock b)⟩ := by
    rw [← light_edge]
    exact ind_congr (onGamma_cross _ _)
  have eX : ind t 0 ⟨pairCell b,(pairSide b).opposite⟩ = ind t 0 ⟨(0,0),pairSide b⟩ := by
    rw [← heavy_edge]
    exact ind_congr (onGamma_cross _ _)
  have z : ind t 0 ⟨lightCell b,pairSide (otherBlock b)⟩ = 0 := (ind_zero_iff t 0 _).mpr hout
  have oS := origin_south_one t 0
  have l1 := ind_le_one t 0 ⟨(0,0),pairSide b⟩
  have l2 := ind_le_one t 0 ⟨(0,0),pairSide (otherBlock b)⟩
  have hO : visitCount (lapIter t Parity.blank) (0,0) = 2 → (lapIter t Parity.blank (0,0)).val % 2 = 0 :=
    fun h => congrArg Fin.val (stageH1 Parity.blank blank_blockAligned t (0,0) h)
  have h1 : res b (lapIter t Parity.blank (0,0)) < 2 → ind t 0 ⟨(0,0),pairSide b⟩ = 1 :=
    fun h => (ind_mate (aS h) (origin_same b)).trans oS
  have h2 : res b (lapIter t Parity.blank (0,0)) < 2 → visitCount (lapIter t Parity.blank) (0,0) ≠ 2 :=
    fun h k => hA ⟨aS h, k⟩
  have hB : 2 ≤ res b (lapIter t Parity.blank (0,0)) → ind t 0 ⟨(0,0),pairSide (otherBlock b)⟩ = 1 :=
    fun h => (ind_mate (aO.mpr h) (origin_other b)).trans oS
  have hYA : res b (lapIter t Parity.blank (lightCell b)) < 2 →
      ind t 0 ⟨lightCell b,pairSide (otherBlock b)⟩ = ind t 0 ⟨lightCell b,Side.south⟩ :=
    fun h => ind_mate (yS h) (light_same b)
  have hYB : 2 ≤ res b (lapIter t Parity.blank (lightCell b)) →
      ind t 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩ = ind t 0 ⟨lightCell b,Side.south⟩ :=
    fun h => ind_mate (yO.mpr h) (light_other b)
  have hL : 2 ≤ res b (lapIter t Parity.blank (0,0)) → 2 ≤ res b (lapIter t Parity.blank (lightCell b)) →
      ind t 0 ⟨(0,0),pairSide b⟩ = 0 :=
    fun h h' => (ind_zero_iff t 0 _).mpr (light_loop b t (aO.mpr h) (yO.mpr h'))
  clear aS aO yS yO hA hout
  unfold LapFacts
  refine ⟨by omega, fun h => ?_, fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩
  · have := h1 h; have := h2 h; clear h1 h2 hB hYA hYB hL hO; omega
  · have := hB h; clear h1 h2 hB hYA hYB hL hO; omega
  · have := hB h; have := hYA h'; clear h1 h2 hB hYA hYB hL hO; omega
  · have := hB h; have := hYB h'; clear h1 h2 hB hYA hYB hL hO; omega
  · have := hO h
    have a2 : 2 ≤ res b (lapIter t Parity.blank (0,0)) := Nat.le_of_not_lt fun k => h2 k h
    have := hB a2
    have hy : ¬ 2 ≤ res b (lapIter t Parity.blank (lightCell b)) := fun k => by
      have := hL a2 k
      clear h1 h2 hB hYA hYB hL hO; omega
    clear h1 h2 hB hYA hYB hL hO
    omega

/-! ## The inputs from the profiles -/

/-- A tally of zero has no witness in the window. -/
private theorem tally_zero (u : Nat) (P : Nat → Prop) : ∀ n, lapTally u P n = 0 → ∀ t, u ≤ t → t < u + n → ¬ P t := by
  intro n
  induction n with
  | zero => intro _ t _ _; omega
  | succ n ih =>
    intro h t ht htn Pt
    unfold lapTally at h
    by_cases e : t = u + n
    · subst e
      rw [ite_eq_left Pt] at h
      omega
    · exact ih (by omega) t ht (by omega) Pt

/-- A tally of one has exactly one witness. -/
private theorem tally_one (u : Nat) (P : Nat → Prop) : ∀ n, lapTally u P n = 1 →
    ∃ p, u ≤ p ∧ p < u + n ∧ ∀ t, u ≤ t → t < u + n → (P t ↔ t = p) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by show ¬ (0 = 1); decide)
  | succ n ih =>
    intro h
    unfold lapTally at h
    by_cases c : P (u+n)
    · rw [ite_eq_left c] at h
      refine ⟨u+n, by omega, by omega, fun t ht htn => ⟨fun Pt => ?_, fun e => e ▸ c⟩⟩
      apply Classical.byContradiction
      intro ne
      exact tally_zero u P n (by omega) t ht (by omega) Pt
    · rw [ite_eq_right c] at h
      obtain ⟨p, a, b, hp⟩ := ih (by omega)
      refine ⟨p, a, by omega, fun t ht htn => ?_⟩
      by_cases e : t = u + n
      · subst e
        exact ⟨fun k => absurd k c, fun k => by omega⟩
      · exact hp t ht (by omega)

/-- A tally of two has exactly two witnesses. -/
private theorem tally_two (u : Nat) (P : Nat → Prop) : ∀ n, lapTally u P n = 2 →
    ∃ p q, u ≤ p ∧ p < q ∧ q < u + n ∧ ∀ t, u ≤ t → t < u + n → (P t ↔ t = p ∨ t = q) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by show ¬ (0 = 2); decide)
  | succ n ih =>
    intro h
    unfold lapTally at h
    by_cases c : P (u+n)
    · rw [ite_eq_left c] at h
      obtain ⟨p, a, b, hp⟩ := tally_one u P n (by omega)
      refine ⟨p, u+n, a, b, by omega, fun t ht htn => ?_⟩
      by_cases e : t = u + n
      · subst e
        exact ⟨fun _ => Or.inr rfl, fun _ => c⟩
      · exact (hp t ht (by omega)).trans ⟨Or.inl, fun k => k.resolve_right e⟩
    · rw [ite_eq_right c] at h
      obtain ⟨p, q, a, b, d, hp⟩ := ih (by omega)
      refine ⟨p, q, a, b, by omega, fun t ht htn => ?_⟩
      by_cases e : t = u + n
      · subst e
        exact ⟨fun k => absurd k c, fun k => by omega⟩
      · exact hp t ht (by omega)

/-- The heavier side in either physical order: no double visit to O from A, two from B, and no outward use of Y. -/
private theorem heavy_side (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h18 : v = u + 18)
    (h : BlankReturnDataEq u v) :
    ∃ b, Heavy18 u v b ∧ lapTally u (blockDouble (0,0) b) 18 = 0 ∧
      lapTally u (blockDouble (0,0) (otherBlock b)) 18 = 2 ∧
      edgeWeight u v ⟨lightCell b, pairSide (otherBlock b)⟩ = 0 := by
  have hD : v - u = 18 := by omega
  rcases eighteen_lap_cases u v hu hv huv h18 h with ⟨⟨a, -, c, d⟩, -, ⟨e, -⟩⟩ | ⟨⟨-, a, c, d⟩, ⟨e, -⟩, -⟩
  · rw [hD] at c d
    exact ⟨.left, a, c, d, e⟩
  · rw [hD] at c d
    exact ⟨.right, a, d, c, e⟩

/-! ## The even double visit -/

/-- Two double visits at p < q without another one between them have opposite parities, since O goes from the first symbol of
A to the first symbol of B by single visits. Here a and m are the residue and the visit count by lap. -/
private theorem double_gap (a m : Nat → Nat) (p q : Nat) (hpq : p < q) (step : ∀ t, a (t+1) = (a t + m t) % 4)
    (ap : a p = 2) (mp : m p = 2) (aq : a q = 2) (one : ∀ t, p < t → t < q → m t = 1) : q % 2 ≠ p % 2 := by
  have run : ∀ j, p + 1 + j ≤ q → a (p + 1 + j) = j % 4 := by
    intro j
    induction j with
    | zero =>
      intro _
      have := step p
      rw [ap, mp] at this
      exact this
    | succ j ih =>
      intro hj
      have e := ih (by omega)
      have s := step (p + 1 + j)
      rw [one _ (by omega) (by omega), e] at s
      have s' : a (p + 1 + (j + 1)) = (j % 4 + 1) % 4 := s
      omega
  have k := run (q - (p + 1)) (by omega)
  rw [show p + 1 + (q - (p + 1)) = q by omega, aq] at k
  omega

/-! ## The numerical table -/

private def oT (k : Nat) : Nat := [2,0,1,2,0,1,2,3,0,1,2,3,0,1,2,3,0,1].getD k 0

private def yT (k : Nat) : Nat := [0,1,1,1,2,2,2,3,0,0,0,1,2,2,2,3,0,0].getD k 0

private def mT (k : Nat) : Nat := if k = 0 ∨ k = 3 then 2 else 1

private theorem table_step : ∀ k : Fin 17, oT (k.val + 1) = (oT k.val + mT k.val) % 4 ∧
    yT (k.val + 1) = (yT k.val + (if 2 ≤ oT k.val then 1 else 0)) % 4 := by decide

private theorem table_lists : ∀ k : Fin 18,
    (2 ≤ oT k.val ↔ k.val ∈ [0,3,6,7,10,11,14,15]) ∧
    (oT k.val < 2 ∨ mT k.val = 2 ↔ k.val ∈ [0,1,2,3,4,5,8,9,12,13,16,17]) ∧
    (2 ≤ oT k.val ∧ yT k.val < 2 ↔ k.val ∈ [0,3,10,11]) ∧
    (2 ≤ oT k.val ∧ 2 ≤ yT k.val ↔ k.val ∈ [6,7,14,15]) := by decide

section Table
variable (a y m w x i s n : Nat → Nat) (F : ∀ k, LapFacts (a k) (y k) (m k) (w k) (x k) (i k) (s k) (n k))
  (sa : ∀ k, a (k+1) = (a k + m k) % 4) (sy : ∀ k, y (k+1) = (y k + w k) % 4)
include F sa sy

/-- The second double visit is at offset 3. Otherwise Y would use its south side at offset 4 and, by pairing, at 5. -/
private theorem second_double (pair : s 4 = s 5) (m0 : m 0 = 2) (y0 : y 0 = 0) : m 3 = 2 := by
  have p1 : a 1 = 0 ∧ y 1 = 1 := by
    have f := F 0; have e : a 1 = _ := sa 0; have g : y 1 = _ := sy 0
    unfold LapFacts at f
    omega
  have p2 : a 2 = 1 ∧ y 2 = 1 := by
    have f := F 1; have e : a 2 = _ := sa 1; have g : y 2 = _ := sy 1
    unfold LapFacts at f
    omega
  have p3 : a 3 = 2 ∧ y 3 = 1 := by
    have f := F 2; have e : a 3 = _ := sa 2; have g : y 3 = _ := sy 2
    unfold LapFacts at f
    omega
  apply Classical.byContradiction
  intro hm
  have p4 : a 4 = 3 ∧ y 4 = 2 := by
    have f := F 3; have e : a 4 = _ := sa 3; have g : y 4 = _ := sy 3
    unfold LapFacts at f
    omega
  have p5 : a 5 = 0 ∧ s 4 = 1 := by
    have f := F 4; have e : a 5 = _ := sa 4
    unfold LapFacts at f
    omega
  have f := F 5
  unfold LapFacts at f
  omega

/-- The residues and the visits to O at all offsets. -/
private theorem table_values (m0 : m 0 = 2) (y0 : y 0 = 0) (m3 : m 3 = 2)
    (two : ∀ k, k < 18 → m k = 2 → k = 0 ∨ k = 3) : ∀ k, k < 18 → a k = oT k ∧ y k = yT k ∧ m k = mT k := by
  have hm : ∀ k, k < 18 → m k = mT k := by
    intro k hk
    unfold mT
    by_cases c : k = 0 ∨ k = 3
    · rw [ite_eq_left c]
      rcases c with rfl | rfl
      · exact m0
      · exact m3
    · rw [ite_eq_right c]
      have ne : m k ≠ 2 := fun e => c (two k hk e)
      have f := F k
      unfold LapFacts at f
      clear c two F sa sy
      omega
  have hr : ∀ k, k < 18 → a k = oT k ∧ y k = yT k := by
    intro k
    induction k with
    | zero =>
      intro _
      have f := F 0
      unfold LapFacts at f
      exact ⟨(f.2.2.2.2.2 m0).1, y0⟩
    | succ k ih =>
      intro hk
      obtain ⟨ia, iy⟩ := ih (by omega)
      obtain ⟨t1, t2⟩ := table_step ⟨k, by omega⟩
      have f := F k
      have hw : w k = if 2 ≤ a k then 1 else 0 := by
        unfold LapFacts at f
        split <;> omega
      exact ⟨by rw [sa, ia, hm k (by omega)]; exact t1.symm, by rw [sy, hw, ia, iy]; exact t2.symm⟩
  exact fun k hk => ⟨(hr k hk).1, (hr k hk).2, hm k hk⟩

end Table

/-! ## The clock -/

/-- **The common clock.** For the side b of weight 12 there is an even lap p in [u, v) from which the block and the visits at
O, the inward use of X and all uses of Y follow the table of the header. -/
theorem eighteen_lap_clock (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v) :
    ∃ b p, Heavy18 u v b ∧ CommonClock18 u v b p := by
  obtain ⟨b, hb, hA, hB, hY⟩ := heavy_side u v hu hv huv h18 h
  have out : ∀ t, u ≤ t → t < v → ¬ OnGamma (lapIter t Parity.blank) ⟨lightCell b, pairSide (otherBlock b)⟩ := by
    intro t ht htv
    rw [edgeWeight_eq u v (Nat.le_of_lt huv)] at hY
    have k := (ind_zero_iff _ _ _).mp (indSum_zero_terms u _ (v-u) hY (t-u) (by omega))
    rwa [Nat.add_sub_of_le ht] at k
  have facts := fun t (ht : u ≤ t) (htv : t < v) =>
    lap_facts b t (out t ht htv) (tally_zero u _ 18 hA t ht (by omega))
  obtain ⟨t1, t2, h1, h12, h2, only⟩ := tally_two u _ 18 hB
  -- the double visits of the window are the laps t1 and t2
  have dbl : ∀ t, u ≤ t → t < v → (visitCount (lapIter t Parity.blank) (0,0) = 2 ↔ t = t1 ∨ t = t2) := by
    intro t ht htv
    refine Iff.trans ⟨fun d => ⟨?_, d⟩, fun d => d.2⟩ (only t ht (by omega))
    have f := facts t ht htv
    unfold LapFacts at f
    exact (res_table b _).2.2.1.mpr (Nat.le_of_eq (f.2.2.2.2.2 d).1.symm)
  have first : ∀ t, u ≤ t → t < v → visitCount (lapIter t Parity.blank) (0,0) = 2 →
      res b (lapIter t Parity.blank (0,0)) = 2 := by
    intro t ht htv d
    have f := facts t ht htv
    unfold LapFacts at f
    exact (f.2.2.2.2.2 d).1
  -- one of them is even
  have even : ∃ p q, u ≤ p ∧ p < v ∧ p % 2 = 0 ∧ u ≤ q ∧ q < v ∧
      ∀ t, u ≤ t → t < v → (visitCount (lapIter t Parity.blank) (0,0) = 2 ↔ t = p ∨ t = q) := by
    have d1 := (dbl t1 h1 (by omega)).mpr (Or.inl rfl)
    have d2 := (dbl t2 (by omega) (by omega)).mpr (Or.inr rfl)
    have gap := double_gap (fun t => res b (lapIter t Parity.blank (0,0)))
      (fun t => visitCount (lapIter t Parity.blank) (0,0)) t1 t2 h12
      (fun t => (congrArg (res b) (symbol_step t 0 (0,0))).trans (res_visit b _ _ _))
      (first t1 h1 (by omega) d1) d1 (first t2 (by omega) (by omega) d2) (fun t g1 g2 => by
        have ne : visitCount (lapIter t Parity.blank) (0,0) ≠ 2 := fun d => by
          have := (dbl t (by omega) (by omega)).mp d
          omega
        have f := facts t (by omega) (by omega)
        unfold LapFacts at f
        show visitCount (lapIter t Parity.blank) (0,0) = 1
        omega)
    by_cases c : t1 % 2 = 0
    · exact ⟨t1, t2, h1, by omega, c, by omega, by omega, dbl⟩
    · exact ⟨t2, t1, by omega, by omega, by omega, h1, by omega, fun t ht htv => (dbl t ht htv).trans Or.comm⟩
  obtain ⟨p, q, hp, hpv, he, hq, hqv, dp⟩ := even
  obtain ⟨L0, win, sur⟩ := lap18_window u v p h18 hp hpv he
  have win' : ∀ k, u ≤ lap18 u p k ∧ lap18 u p k < v := fun k => by unfold lap18; omega
  have F := fun k => facts (lap18 u p k) (win' k).1 (win' k).2
  have sa : ∀ k, res b (lapIter (lap18 u p (k+1)) Parity.blank (0,0)) =
      (res b (lapIter (lap18 u p k) Parity.blank (0,0)) +
        visitCount (lapIter (lap18 u p k) Parity.blank) (0,0)) % 4 := fun k => by
    rw [lap18_symbol_step u v p hu hv h18 h 0 (Or.inl rfl) k]
    exact res_visit b _ _ _
  have sy : ∀ k, res b (lapIter (lap18 u p (k+1)) Parity.blank (lightCell b)) =
      (res b (lapIter (lap18 u p k) Parity.blank (lightCell b)) +
        visitCount (lapIter (lap18 u p k) Parity.blank) (lightCell b)) % 4 := fun k => by
    obtain ⟨i, hi, e⟩ := light_column b
    rw [e, lap18_symbol_step u v p hu hv h18 h i hi k]
    exact res_visit b _ _ _
  have pair : ind (lap18 u p 4) 0 ⟨lightCell b,Side.south⟩ = ind (lap18 u p 5) 0 ⟨lightCell b,Side.south⟩ := by
    obtain ⟨i, -, e⟩ := light_column b
    rw [e]
    exact ind_congr (lap18_south_pair u v p h18 h hp he 4 (by decide) i)
  have m0 : visitCount (lapIter (lap18 u p 0) Parity.blank) (0,0) = 2 := by
    rw [L0]
    exact (dp p hp hpv).mpr (Or.inl rfl)
  -- the visit to Y at p uses north only, so the symbol there is even
  have y0 : res b (lapIter (lap18 u p 0) Parity.blank (lightCell b)) = 0 := by
    have f := F 0
    unfold LapFacts at f
    obtain ⟨a2, y2⟩ := f.2.2.2.2.2 m0
    obtain ⟨s0, n0⟩ := f.2.2.2.1 (Nat.le_of_eq a2.symm) y2
    have hn := (ind_one_iff _ 0 _).mp n0
    have hs := (ind_zero_iff _ 0 _).mp s0
    have par : (lapIter (lap18 u p 0) Parity.blank (lightCell b)).val % 2 = lap18 u p 0 % 2 := by
      obtain ⟨i, -, e⟩ := light_column b
      rw [e] at hn hs ⊢
      exact north_only_parity _ i hn hs
    have r := (res_table b (lapIter (lap18 u p 0) Parity.blank (lightCell b))).2.2.2
    rw [par.trans ((congrArg (· % 2) L0).trans he)] at r
    clear f F sa sy facts
    omega
  have m3 := second_double _ _ _ _ _ _ _ _ F sa sy pair m0 y0
  have two : ∀ k, k < 18 → visitCount (lapIter (lap18 u p k) Parity.blank) (0,0) = 2 → k = 0 ∨ k = 3 := by
    intro k hk d
    have e3 := (dp _ (win' 3).1 (win' 3).2).mp m3
    have ek := (dp _ (win' k).1 (win' k).2).mp d
    clear F sa sy facts dp dbl only out first m3 m0 y0 d
    unfold lap18 at e3 ek
    omega
  have T := table_values _ _ _ _ _ _ _ _ F sa sy m0 y0 m3 two
  refine ⟨b, p, hb, hp, hpv, he, fun k hk => ?_⟩
  intro σ y
  obtain ⟨ta, ty, tm⟩ := T k hk
  obtain ⟨l1, l2, l3, l4⟩ := table_lists ⟨k, hk⟩
  have f := F k
  have hx := ind_one_iff (lap18 u p k) 0 ⟨pairCell b,(pairSide b).opposite⟩
  have hi := ind_one_iff (lap18 u p k) 0 ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩
  have hn := ind_one_iff (lap18 u p k) 0 ⟨lightCell b,Side.north⟩
  have hs := ind_one_iff (lap18 u p k) 0 ⟨lightCell b,Side.south⟩
  have ho := out _ (win' k).1 (win' k).2
  have hm : visitCount (lapIter (lap18 u p k) Parity.blank) (0,0) = if k = 0 ∨ k = 3 then 2 else 1 := tm
  rw [← ta, ← tm] at l2
  rw [← ta] at l1
  rw [← ta, ← ty] at l3 l4
  clear F sa sy facts dp dbl only out first m3 m0 y0 T two win win' sur ta ty tm
  unfold LapFacts at f
  refine ⟨(res_table b _).2.2.1.trans l1, ?_, ?_, hx.symm.trans (Iff.trans ?_ l2), ?_, ?_, hi.symm.trans ?_,
    hn.symm.trans (Iff.trans ?_ l3), hs.symm.trans (Iff.trans ?_ l4)⟩
  · show visitCount (lapIter (lap18 u p k) Parity.blank) (0,0) = 2 ↔ _
    rw [hm]
    split <;> omega
  · show visitCount (lapIter (lap18 u p k) Parity.blank) (0,0) = 1 ↔ _
    rw [hm]
    split <;> omega
  · clear hm hx hi hn hs ho l1 l2 l3 l4; omega
  · show visitCount (lapIter (lap18 u p k) Parity.blank) (lightCell b) ≤ 1
    clear hm hx hi hn hs ho l1 l2 l3 l4; omega
  · exact ho
  · show _ ↔ visitCount (lapIter (lap18 u p k) Parity.blank) (lightCell b) = 1
    rw [f.1.2.2]
  · clear hm hx hi hn hs ho l1 l2 l3 l4; omega
  · clear hm hx hi hn hs ho l1 l2 l3 l4; omega

end TurmiteLean.Highways.PlateauEighteenLap
