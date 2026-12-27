import TurmiteLean.Highways.PlateauEighteenLap.F1JUnits

/-!
# The link V-J does not have weight five when the heavy neighbour has no outward use

**General helpers.** The private lemmas of the first section concern finite tables of rotors and symbols, or one lap of the
actual blank history at an arbitrary cell. They assume no pair of returns and not the case F1. The private lemmas on the
sides and silent laps of J and V fix these cells but do not assume the case F1 either; of them only `J_at_u` assumes two odd
returns with equal data. `outward_twice` and the five public theorems are F1 statements.

**Conditional scope of the F1 results.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return
data. The conclusions are necessary conditions on such a hypothetical pair in the case where the outward weight of X is 0
(`ZeroOut18`), for both tables of that case and both physical orientations b. It is not shown that a pair exists or that
none does. No periodicity of the history is assumed, and no stage is evaluated.

**Notation.** As in `F1JUnits`: m = `pairSide b` points from O to X, J lies above P, and V lies between U and J. w is the
weight of the link V-J, which is the inward side of J, and o is the weight of the outward side m of J. J pairs south with
its inward side in the block b and with its outward side in the other block. L is the lap of the single visit to P, and
e = `lap18 u p E` is the lap of the exceptional offset E, which is 0 or 3.

**F1 results.**
* `f1_two_out_parity`: if o = 2, then E = 3, for every E with its table. Nothing is assumed about w.
* `f1_j_early`: if E = 3, then the link V-J is used at the offset 0 or at the offset 1. Nothing is assumed about w or o.
* `f1_w_five_start`: if w = 5, then J is on the return mask and starts at u in the block b with an odd symbol. Its first
  visit from u on is at e, it is single, and e is at least u + 3.
* `f1_no_w_five`: w is not 5.
* `f1_w_three_or_four`: w is 3 or 4. Neither value is excluded or shown to occur.

**Argument.** If o = 2, the outward side of J is used exactly at L and e. Two such laps have different parities and L is
even, so E = 3. If w = 5, then o = 2 and J has seven units. The weights 1 and 2 of its south and outward sides put J on the
mask, in the block b at u, and seven units between equal rotors make its symbol at u odd. As long as this symbol is
unchanged, a visit before e could only be at L and would be a double from an odd symbol. So the first visit is at e, with
E = 3 and e at least u + 3. Then the offsets 0 and 1 are laps from u on and before e, and one of them uses the link V-J.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-! ## General helpers -/

private theorem rotor_cases (b r : Rotor) : r = b ∨ r = otherBlock b := by cases b <;> cases r <;> decide

/-- Seven units between equal rotors start from an odd symbol. -/
private theorem seven_odd : ∀ a c : Symbol, rotorOf c = rotorOf a → c.val = (a.val + 7) % 4 → a.val % 2 = 1 := by
  decide

private theorem add_no_visit : ∀ a : Symbol, a + increment 0 = a := by decide

private theorem used {t : Nat} {q : LatticeHalfEdge} (g : OnGamma (lapIter t Parity.blank) q) : ind t 0 q = 1 :=
  (ind_one_iff t 0 q).mpr g

private theorem unused {t : Nat} {q : LatticeHalfEdge} (g : ¬ OnGamma (lapIter t Parity.blank) q) : ind t 0 q = 0 :=
  (ind_zero_iff t 0 q).mpr g

/-- The visit count of one lap is the number of its uses of north and south, and of two opposite sides. -/
private theorem visit_split (t : Nat) (x : Cell) (s : Side) :
    visitCount (lapIter t Parity.blank) x = ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩ ∧
    visitCount (lapIter t Parity.blank) x = ind t 0 ⟨x,s⟩ + ind t 0 ⟨x,s.opposite⟩ :=
  ⟨(ind_ns t 0 x).symm, (ind_opp t 0 x s).symm⟩

/-- A lap does not visit a cell with an odd symbol twice. -/
private theorem odd_not_double (t : Nat) (x : Cell) (h : (lapIter t Parity.blank x).val % 2 = 1) :
    visitCount (lapIter t Parity.blank) x ≠ 2 := by
  intro d
  have k : (lapIter t Parity.blank x).val % 2 = 0 := congrArg Fin.val (stageH1 Parity.blank blank_blockAligned t x d)
  omega

/-! ## The sides of J and V -/

/-- The inward side of J is the outward side of V. -/
private theorem inward_J (σ : SymbolField) (b : Rotor) :
    OnGamma σ ⟨cellJ18 b,(pairSide b).opposite⟩ ↔ OnGamma σ ⟨cellV18 b,pairSide b⟩ := by
  have e : cross ⟨cellV18 b,pairSide b⟩ = ⟨cellJ18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e]
  exact onGamma_cross σ _

/-- The inward side of V is the outward side of U. -/
private theorem inward_V (σ : SymbolField) (b : Rotor) :
    OnGamma σ ⟨cellV18 b,(pairSide b).opposite⟩ ↔ OnGamma σ ⟨cellU18,pairSide b⟩ := by
  have e : cross ⟨cellU18,pairSide b⟩ = ⟨cellV18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e]
  exact onGamma_cross σ _

/-- In the block b, J pairs its south side with its inward side. -/
private theorem J_south_inward (t : Nat) (b : Rotor) (hr : rotorOf (lapIter t Parity.blank (cellJ18 b)) = b) :
    OnGamma (lapIter t Parity.blank) ⟨cellJ18 b,(pairSide b).opposite⟩ ↔
      OnGamma (lapIter t Parity.blank) ⟨cellJ18 b,Side.south⟩ := by
  have k := onGamma_mate (lapIter t Parity.blank) (cellJ18 b) Side.south
  have hm : (Tile.ofRotor (oddColour (cellJ18 b)) b).mate Side.south = (pairSide b).opposite := by cases b <;> decide
  rwa [tiling_apply, hr, hm] at k

/-- In the other block, J pairs its south side with its outward side. -/
private theorem J_other_mate (b : Rotor) :
    (Tile.ofRotor (oddColour (cellJ18 b)) (otherBlock b)).mate Side.south = pairSide b := by cases b <;> decide

/-! ## Two outward uses of J -/

/-- If o = 2, the outward side of J is used exactly at L and at the exceptional lap. -/
private theorem outward_twice {u v p : Nat} {b : Rotor} {E L : Nat} (hL : F1PWitness18 u v b L)
    (hJ : F1JLinks18 u v p b E L) (ho : o18 u v b = 2) :
    ∀ j, u ≤ j → j < v →
      (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,pairSide b⟩ ↔ j = L ∨ j = lap18 u p E) := by
  obtain ⟨e1, e2, ne, -, uses, -⟩ := hJ
  exact edgeWeight_two_uses u v ⟨cellJ18 b,pairSide b⟩ L (lap18 u p E) ⟨hL.1, hL.2.1⟩ ⟨e1, e2⟩ (Ne.symm ne)
    (fun j hj hjv => (uses j hj hjv).2) ho

/-- **Two outward uses.** If the outward side of J has weight 2, then the exceptional offset is 3. The two uses are at the
even lap L and at the exceptional lap, which is therefore odd. -/
theorem f1_two_out_parity (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots)
    (ho : o18 u v b = 2) :
    E = 3 := by
  obtain ⟨-, -, L, hL⟩ := f1_single_visit u v hu hv huv h18 h b p hb hc hz
  have hJ := f1_j_at_L u v hu hv huv h18 h b p hb hc hz E slots hl L hL
  have par := two_uses_opposite_parity u v ⟨cellJ18 b,pairSide b⟩ L (lap18 u p E) ⟨hL.1, hL.2.1⟩ ⟨hJ.1, hJ.2.1⟩
    (Ne.symm hJ.2.2.1) (outward_twice hL hJ ho)
  have even := hL.2.2.1
  rcases hl.1 with ⟨e, -⟩ | ⟨e, -⟩
  · have k := ((lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1 E (by omega)).2.2
    omega
  · exact e

/-! ## An early use of the link V-J -/

/-- **An early use.** If the exceptional offset is 3, the link V-J is used at the offset 0 or at the offset 1. If V is not
visited at the exceptional lap, the square at U and V makes V a double at 0. If it is visited there, the link U-V is not
used at 1, so the visit to V at 1 leaves through its outward side. -/
theorem f1_j_early (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (slots : List Nat) (hl : F1LinksAt u p b 3 slots) :
    ∃ d, (d = 0 ∨ d = 1) ∧
      OnGamma (lapIter (lap18 u p d) Parity.blank) ⟨cellJ18 b,(pairSide b).opposite⟩ := by
  obtain ⟨links, blocks⟩ := (f1_timing u v hu hv huv h18 h b p hb hc hz 3 slots hl).1
  have es : slots = [0,1,4,5,12,13] := by
    rcases hl.1 with ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd e (by decide)
    · exact e
  by_cases vis3 : 0 < visitCount (lapIter (lap18 u p 3) Parity.blank) (cellV18 b)
  · refine ⟨1, Or.inr rfl, (inward_J _ b).mpr ?_⟩
    have south := used ((hl.2 1 (by decide)).2.1.mpr (by rw [es]; decide))
    have inward := unused (mt (inward_V (lapIter (lap18 u p 1) Parity.blank) b).mp fun g => by
      rcases (links 1 (by decide)).mp g with ⟨-, k⟩ | ⟨k, -⟩
      · omega
      · exact k vis3)
    obtain ⟨s1, s2⟩ := visit_split (lap18 u p 1) (cellV18 b) (pairSide b)
    have le := ind_le_one (lap18 u p 1) 0 ⟨cellV18 b,pairSide b⟩
    exact (ind_one_iff (lap18 u p 1) 0 _).mp (by omega)
  · refine ⟨0, Or.inl rfl, (inward_J _ b).mpr ?_⟩
    have other := (blocks 0 (Or.inl rfl)).mpr (Or.inr ⟨vis3, by decide⟩)
    have south := (hl.2 0 (by decide)).2.1.mpr (by rw [es]; decide)
    exact (visitCount_two_iff _ _).mp (f1_square u v hu hv huv h18 h b p hb hc hz 0 (Or.inl rfl) other south).2 _

/-! ## Weight five -/

/-- J at u when its south, outward and total weights are 1, 2 and 7. -/
private theorem J_at_u {u v : Nat} (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (b : Rotor)
    (hs : edgeWeight u v ⟨cellJ18 b,Side.south⟩ = 1) (ho : edgeWeight u v ⟨cellJ18 b,pairSide b⟩ = 2)
    (ht : visitTotal u v (cellJ18 b) = 7) :
    returnMask u v (cellJ18 b) ∧ rotorOf (lapIter u Parity.blank (cellJ18 b)) = b ∧
      (lapIter u Parity.blank (cellJ18 b)).val % 2 = 1 := by
  obtain ⟨mask, apart⟩ := unequal_weight_parities_mask u v hu hv huv h (cellJ18 b) Side.south (pairSide b)
    (by rw [hs, ho]; decide)
  refine ⟨mask, (rotor_cases b _).resolve_right fun r => apart ?_, ?_⟩
  · rw [tiling_apply, r]
    exact J_other_mate b
  · refine seven_odd _ _ (h.2.1 (cellJ18 b)) ?_
    have tot := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (cellJ18 b)
    rw [blank_symbol_val_eq_visitTotal_mod_four, blank_symbol_val_eq_visitTotal_mod_four]
    omega

/-- One lap that J starts in the block b with an odd symbol. If the lap uses the outward side
exactly when it uses the south side, it does not visit J: otherwise it would use both arcs of J. -/
private theorem J_silent_lap (t : Nat) (b : Rotor) (hr : rotorOf (lapIter t Parity.blank (cellJ18 b)) = b)
    (hodd : (lapIter t Parity.blank (cellJ18 b)).val % 2 = 1)
    (hso : OnGamma (lapIter t Parity.blank) ⟨cellJ18 b,pairSide b⟩ ↔
      OnGamma (lapIter t Parity.blank) ⟨cellJ18 b,Side.south⟩) :
    visitCount (lapIter t Parity.blank) (cellJ18 b) = 0 := by
  have two := odd_not_double t _ hodd
  have sum := (visit_split t (cellJ18 b) (pairSide b)).2
  have mate := J_south_inward t b hr
  by_cases g : OnGamma (lapIter t Parity.blank) ⟨cellJ18 b,Side.south⟩
  · have a1 := used (hso.mpr g)
    have a2 := used (mate.mpr g)
    omega
  · have a1 := unused (mt hso.mp g)
    have a2 := unused (mt mate.mp g)
    omega

/-- J is silent from u up to any lap e, if it starts u in the block b with an odd symbol and every earlier lap uses its
outward side exactly when it uses its south side. Induction over the actual laps from u. -/
private theorem J_silent_until (u e : Nat) (b : Rotor) (hr : rotorOf (lapIter u Parity.blank (cellJ18 b)) = b)
    (hodd : (lapIter u Parity.blank (cellJ18 b)).val % 2 = 1)
    (hso : ∀ j, u ≤ j → j < e → (OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,pairSide b⟩ ↔
      OnGamma (lapIter j Parity.blank) ⟨cellJ18 b,Side.south⟩)) :
    ∀ j, u ≤ j → j < e → visitCount (lapIter j Parity.blank) (cellJ18 b) = 0 := by
  have lap : ∀ n, u + n < e → lapIter (u+n) Parity.blank (cellJ18 b) = lapIter u Parity.blank (cellJ18 b) →
      visitCount (lapIter (u+n) Parity.blank) (cellJ18 b) = 0 := fun n hn same =>
    J_silent_lap (u+n) b (by rw [same]; exact hr) (by rw [same]; exact hodd) (hso (u+n) (Nat.le_add_right u n) hn)
  have keep : ∀ n, u + n ≤ e → lapIter (u+n) Parity.blank (cellJ18 b) = lapIter u Parity.blank (cellJ18 b) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      have same := ih (by omega)
      have z : vis u n (cellJ18 b) = 0 := lap n (by omega) same
      rw [symbol_step u n, z, add_no_visit, same]
  intro j hj hje
  have k := lap (j-u) (by omega) (keep (j-u) (by omega))
  rwa [Nat.add_sub_cancel' hj] at k

/-- **The start of J for w = 5.** J is on the return mask and starts at u in the block b with an odd symbol. The first lap
from u on that visits J is the exceptional one, for every E with its table. That visit is single and at least three laps
after u. -/
theorem f1_w_five_start (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots)
    (hw : w18 u v b = 5) :
    let e := lap18 u p E
    let x := cellJ18 b
    returnMask u v x ∧ rotorOf (lapIter u Parity.blank x) = b ∧
      (lapIter u Parity.blank x).val % 2 = 1 ∧
      u + 3 ≤ e ∧ e < v ∧ visitCount (lapIter e Parity.blank) x = 1 ∧
      ∀ j, u ≤ j → j < e → visitCount (lapIter j Parity.blank) x = 0 := by
  intro e x
  obtain ⟨-, -, L, hL⟩ := f1_single_visit u v hu hv huv h18 h b p hb hc hz
  have hJ := f1_j_at_L u v hu hv huv h18 h b p hb hc hz E slots hl L hL
  obtain ⟨south, -, o2, -, -, total, -, w3⟩ := f1_j_units u v hu hv huv h18 h b p hb hc hz
  have ho : o18 u v b = 2 := by omega
  have outward := outward_twice hL hJ ho
  obtain ⟨e1, e2, -, inward, uses, -⟩ := hJ
  obtain ⟨mask, rot, odd⟩ := J_at_u hu hv huv h b south ho (by omega)
  have single : visitCount (lapIter e Parity.blank) x = 1 := by
    rw [(visit_split e x (pairSide b)).2, used ((outward e e1 e2).mpr (Or.inr rfl)), unused inward]
  have late : u + 3 ≤ e := by
    refine Nat.le_of_not_lt fun l => ?_
    have z0 := returnMask_visitCount_zero u v hu hv h x mask
    have z1 := returnMask_visitCount_one_zero u v hu hv h x mask
    have z2 := returnMask_visitCount_two_zero u v hu hv h x mask
    have e1' : u ≤ e := e1
    rcases (show e = u ∨ e = u + 1 ∨ e = u + 2 by omega) with k | k | k <;> rw [k] at single <;> omega
  refine ⟨mask, rot, odd, late, e2, single, J_silent_until u e b rot odd fun j hj hje => ?_⟩
  -- before e both sides are used at L only
  have hjv : j < v := Nat.lt_trans hje e2
  rw [outward j hj hjv, (uses j hj hjv).1]
  exact ⟨fun k => k.resolve_right (Nat.ne_of_lt hje), Or.inl⟩

/-- **The weight w is not five.** Otherwise E = 3, and the exceptional lap is the first visit to J from u on and at least
u + 3. Then the offsets 0 and 1 are earlier laps from u on, and one of them uses the link V-J. -/
theorem f1_no_w_five (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    w18 u v b ≠ 5 := by
  intro hw
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  obtain ⟨-, -, o2, -, -, -, -, w3⟩ := f1_j_units u v hu hv huv h18 h b p hb hc hz
  have e3 := f1_two_out_parity u v hu hv huv h18 h b p hb hc hz E slots hl (by omega)
  subst e3
  obtain ⟨-, -, -, late, -, -, first⟩ := f1_w_five_start u v hu hv huv h18 h b p hb hc hz 3 slots hl hw
  obtain ⟨d, hd, use⟩ := f1_j_early u v hu hv huv h18 h b p hb hc hz slots hl
  have before : u ≤ lap18 u p d ∧ lap18 u p d < lap18 u p 3 := by
    unfold lap18 at late ⊢
    omega
  exact (visitCount_zero_iff _ _).mp (first _ before.1 before.2) _ use

/-- **Three or four.** The weight of the link V-J is 3 or 4. Which of them holds is left open. -/
theorem f1_w_three_or_four (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    w18 u v b = 3 ∨ w18 u v b = 4 := by
  obtain ⟨-, -, -, -, lo, hi⟩ := f1_four_uses u v hu hv huv h18 h b p hb hc hz
  have n5 := f1_no_w_five u v hu hv huv h18 h b p hb hc hz
  omega

end TurmiteLean.Highways.PlateauEighteenLap
