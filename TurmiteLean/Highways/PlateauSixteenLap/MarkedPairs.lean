import TurmiteLean.Highways.PlateauSixteenLap.Arithmetic

/-!
# Marked double visits and their cyclic mirror pairs

**Laps and the join.** `u` and `v` are odd returns of the actual blank history with equal return data, and every lap number
is absolute and lies in the half-open interval [u, v). `mirrorMate u v` pairs an even lap t with t + 1. The two laps left
over, v - 1 and u, form the boundary pair. That pair is obtained from the consecutive laps v - 1 and v: the lap at v has the
rotors, and therefore the tiling, of the lap at u. Only this one step is transferred. The history is not assumed periodic.

**Blocks and sides.** The block `left` holds the symbols 0 and 1, the block `right` the symbols 2 and 3, and the symbol of a
cell is read before the lap. O = (0, 0). For a rotor b the neighbour X = `pairCell b` of O is (-1, 0) with outward side
`pairSide b` = west if b = `left`, and (1, 0) with outward side east if b = `right`. These are physical sides, and both cases
are read from the rotor table, with no left-right symmetry of the history. A *mark* is a lap that starts with X in the block
b and visits X exactly twice. It is one lap in `lapTally`.

* `mirrorMate_window`: the mate is an involution of [u, v) without fixed points that changes the parity. Only u and v odd and
  u < v are used.
* `marked_double_pair`: pointwise, for any separation and either b. At a mark O is visited twice from the other block. At its
  mate X is visited twice from the other block and O is visited from the block b. Both laps use the outward side of X. It is
  left open whether the mate visits O once or twice.
* `twenty_marked_doubles`: at v = u + 16, with W = 20 for the sum of the two horizontal weights of O and with weight 12 on
  the side `pairSide b`, there are exactly two marks p < q in [u, v), and p, q and their mates are four distinct laps.
* `twenty_four_uses`: under the same hypotheses these four laps are the only ones that use the outward side of X, the two
  mates are the only laps that visit X twice from the other block, and every remaining lap that visits X does so once,
  through the inward side.
* At v = u + 16 and W = 20, `twenty_marked_pairs` gives one of the two physical alternatives, each with its own p and q.

**Counting.** Tallies and weights run over [u, v). The two marks and the outward weight 4 come from
`sixteen_lap_w20_counts`. Four distinct outward laps exhaust the weight 4.

**Conditional scope.** The statements with v = u + 16 are necessary conditions on a hypothetical pair with W = 20. It is not
shown that such a pair exists, nor that it does not, nor that either alternative occurs. Nothing is assumed about first
contacts, and no stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- The horizontal neighbour of the origin on the side of the block b. -/
def pairCell (b : Rotor) : Cell := if b = .left then (-1,0) else (1,0)

/-- The side of the origin towards `pairCell b`, which is also the outward side of `pairCell b`. -/
def pairSide (b : Rotor) : Side := if b = .left then .west else .east

/-- The other symbol block. -/
def otherBlock (b : Rotor) : Rotor := if b = .left then .right else .left

/-- The cyclic mirror mate in [u, v): t + 1 for even t and t - 1 for odd t, with v - 1 and u paired at the join. -/
def mirrorMate (u v t : Nat) : Nat :=
  if t % 2 = 0 then (if t + 1 = v then u else t + 1)
  else (if t = u then v - 1 else t - 1)

/-- p < q are exactly the marks in [u, v), and p, q and their mates are four distinct laps. -/
def TwoMarks (u v : Nat) (b : Rotor) (p q : Nat) : Prop :=
  u ≤ p ∧ p < q ∧ q < v ∧
  p ≠ mirrorMate u v p ∧ q ≠ mirrorMate u v q ∧
  p ≠ mirrorMate u v q ∧ q ≠ mirrorMate u v p ∧ mirrorMate u v p ≠ mirrorMate u v q ∧
  ∀ t, u ≤ t → t < v → (blockDouble (pairCell b) b t ↔ t = p ∨ t = q)

/-- The outward uses of `pairCell b` in [u, v) are at p, q and their mates, its double visits from the other block are at the
two mates, and any other visit is a single one through the inward side. -/
def FourUses (u v : Nat) (b : Rotor) (p q : Nat) : Prop :=
  ∀ t, u ≤ t → t < v →
    (OnGamma (lapIter t Parity.blank) ⟨pairCell b, pairSide b⟩ ↔
      t = p ∨ t = mirrorMate u v p ∨ t = q ∨ t = mirrorMate u v q) ∧
    (blockDouble (pairCell b) (otherBlock b) t ↔
      t = mirrorMate u v p ∨ t = mirrorMate u v q) ∧
    (¬OnGamma (lapIter t Parity.blank) ⟨pairCell b, pairSide b⟩ →
      0 < visitCount (lapIter t Parity.blank) (pairCell b) →
      visitCount (lapIter t Parity.blank) (pairCell b) = 1 ∧
      OnGamma (lapIter t Parity.blank) ⟨pairCell b, (pairSide b).opposite⟩)

/-! ## The cyclic mate -/

private theorem mate_even_inner {u v t : Nat} (h0 : t % 2 = 0) (h : t + 1 ≠ v) : mirrorMate u v t = t + 1 := by
  unfold mirrorMate; rw [ite_eq_left h0, ite_eq_right h]

private theorem mate_even_join {u v t : Nat} (h0 : t % 2 = 0) (h : t + 1 = v) : mirrorMate u v t = u := by
  unfold mirrorMate; rw [ite_eq_left h0, ite_eq_left h]

private theorem mate_odd_join {u v t : Nat} (h0 : ¬ t % 2 = 0) (h : t = u) : mirrorMate u v t = v - 1 := by
  unfold mirrorMate; rw [ite_eq_right h0, ite_eq_left h]

private theorem mate_odd_inner {u v t : Nat} (h0 : ¬ t % 2 = 0) (h : t ≠ u) : mirrorMate u v t = t - 1 := by
  unfold mirrorMate; rw [ite_eq_right h0, ite_eq_right h]

/-- **The window.** The mate is an involution of [u, v) without fixed points, and it changes the parity. -/
theorem mirrorMate_window (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (t : Nat) (ht : u ≤ t) (htv : t < v) :
    u ≤ mirrorMate u v t ∧ mirrorMate u v t < v ∧ mirrorMate u v t ≠ t ∧
    mirrorMate u v (mirrorMate u v t) = t ∧ (t % 2 = 0 ↔ mirrorMate u v t % 2 = 1) := by
  by_cases h0 : t % 2 = 0
  · by_cases h1 : t + 1 = v
    · rw [mate_even_join h0 h1, mate_odd_join (by omega) rfl]
      omega
    · rw [mate_even_inner h0 h1, mate_odd_inner (by omega) (by omega)]
      omega
  · by_cases h1 : t = u
    · rw [mate_odd_join h0 h1, mate_even_join (by omega) (by omega)]
      omega
    · rw [mate_odd_inner h0 h1, mate_even_inner (by omega) (by omega)]
      omega

/-! ## Rotor and symbol tables -/

private theorem other_ne (b : Rotor) : otherBlock b ≠ b := by cases b <;> decide

private theorem other_other (b : Rotor) : otherBlock (otherBlock b) = b := by cases b <;> decide

private theorem pairCell_row (b : Rotor) : ∃ i : Int, pairCell b = (i,0) := by
  cases b
  · exact ⟨-1, rfl⟩
  · exact ⟨1, rfl⟩

/-- In the block b the south side of the origin is paired with the side towards `pairCell b`. -/
private theorem origin_table (b : Rotor) :
    (Tile.ofRotor (oddColour (0,0)) b).mate Side.south = pairSide b := by cases b <;> decide

/-- In the other block the south side of `pairCell b` is paired with its outward side. -/
private theorem neighbour_table (b : Rotor) :
    (Tile.ofRotor (oddColour (pairCell b)) (otherBlock b)).mate Side.south = pairSide b := by cases b <;> decide

private theorem cross_pair (b : Rotor) :
    cross ⟨(0,0), pairSide b⟩ = ⟨pairCell b, (pairSide b).opposite⟩ := by cases b <;> rfl

/-- A double visit changes the block. -/
private theorem leave_table : ∀ a : Symbol, rotorOf (a + increment 2) = otherBlock (rotorOf a) := by decide

/-- A positive visit that ends at the first symbol of a block started in the other block. -/
private theorem enter_table : ∀ (a : Symbol) (m : Fin 3), m.val ≠ 0 → parity (a + increment m.val) = 0 →
    rotorOf a = otherBlock (rotorOf (a + increment m.val)) := by decide

/-! ## Two consecutive laps -/

private theorem visit_pos {σ : SymbolField} {x : Cell} {s : Side} (h : OnGamma σ ⟨x,s⟩) : 0 < visitCount σ x :=
  Nat.pos_of_ne_zero fun h0 => (visitCount_zero_iff σ x).mp h0 s h

private theorem step_eq (t : Nat) (x : Cell) : lapIter (t+1) Parity.blank x =
    lapIter t Parity.blank x + increment (visitCount (lapIter t Parity.blank) x) := symbol_step t 0 x

/-- **Double visit on the first lap.** The next lap uses the south side and starts in the other block. -/
private theorem partner_after (s : Nat) (hs : s % 2 = 0) (i : Int) (b : Rotor) (hd : blockDouble (i,0) b s) :
    OnGamma (lapIter (s+1) Parity.blank) ⟨(i,0),Side.south⟩ ∧
    rotorOf (lapIter (s+1) Parity.blank (i,0)) = otherBlock b := by
  refine ⟨(mirror_pairing s hs i).mp ((visitCount_two_iff _ _).mp hd.2 Side.south), ?_⟩
  rw [step_eq, hd.2, leave_table, hd.1]

/-- **Double visit on the second lap.** The lap before uses the south side and starts in the other block. -/
private theorem partner_before (s : Nat) (hs : s % 2 = 0) (i : Int) (b : Rotor) (hd : blockDouble (i,0) b (s+1)) :
    OnGamma (lapIter s Parity.blank) ⟨(i,0),Side.south⟩ ∧
    rotorOf (lapIter s Parity.blank (i,0)) = otherBlock b := by
  have g : OnGamma (lapIter s Parity.blank) ⟨(i,0),Side.south⟩ :=
    (mirror_pairing s hs i).mpr ((visitCount_two_iff _ _).mp hd.2 Side.south)
  refine ⟨g, ?_⟩
  have hp : parity (lapIter (s+1) Parity.blank (i,0)) = 0 :=
    stageH1 Parity.blank blank_blockAligned (s+1) (i,0) hd.2
  have hb := hd.1
  rw [step_eq] at hp hb
  rw [← hb]
  exact enter_table _ ⟨visitCount (lapIter s Parity.blank) (i,0), Nat.lt_succ_of_le (visitCount_le_two _ _)⟩
    (Nat.ne_of_gt (visit_pos g)) hp

/-! ## The join -/

private theorem tiling_eq (u v : Nat) (h : BlankReturnDataEq u v) :
    tiling (lapIter v Parity.blank) = tiling (lapIter u Parity.blank) := by
  funext x
  rw [tiling_apply, tiling_apply, h.2.1 x]

private theorem double_join (u v : Nat) (h : BlankReturnDataEq u v) (x : Cell) (b : Rotor) :
    blockDouble x b v ↔ blockDouble x b u := by
  unfold blockDouble
  rw [h.2.1 x, visitCount_eq_of_tiling (tiling_eq u v h)]

/-- **A double visit and the mate.** If a lap t with u ≤ t visits (i, 0) twice from the block b, its cyclic mate uses the
south side of (i, 0) and starts in the other block. The lap at v stands for the lap at u in the boundary pair. -/
private theorem mate_partner (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (t : Nat) (ht : u ≤ t) (i : Int) (b : Rotor) (hd : blockDouble (i,0) b t) :
    OnGamma (lapIter (mirrorMate u v t) Parity.blank) ⟨(i,0),Side.south⟩ ∧
    rotorOf (lapIter (mirrorMate u v t) Parity.blank (i,0)) = otherBlock b := by
  by_cases h0 : t % 2 = 0
  · have k := partner_after t h0 i b hd
    by_cases h1 : t + 1 = v
    · rw [mate_even_join h0 h1]
      rw [h1, onGamma_eq_of_tiling (tiling_eq u v h), h.2.1] at k
      exact k
    · rw [mate_even_inner h0 h1]
      exact k
  · by_cases h1 : t = u
    · rw [mate_odd_join h0 h1]
      rw [h1] at hd
      have hd' := (double_join u v h (i,0) b).mpr hd
      have e : v - 1 + 1 = v := by omega
      rw [← e] at hd'
      exact partner_before (v-1) (by omega) i b hd'
    · rw [mate_odd_inner h0 h1]
      have e : t - 1 + 1 = t := by omega
      rw [← e] at hd
      exact partner_before (t-1) (by omega) i b hd

/-! ## Tallies -/

open Classical in
/-- The contribution of the lap at u + n to a tally. -/
private noncomputable def slot (u n : Nat) (P : Nat → Prop) : Nat := if P (u+n) then 1 else 0

private theorem tally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + slot u n P := rfl

private theorem slot_one {u n : Nat} {P : Nat → Prop} (h : P (u+n)) : slot u n P = 1 := by
  unfold slot; exact ite_eq_left h

private theorem slot_zero {u n : Nat} {P : Nat → Prop} (h : ¬ P (u+n)) : slot u n P = 0 := by
  unfold slot; exact ite_eq_right h

/-- Distinct witnesses in the window are at most as many as the tally. -/
private theorem tally_list (u : Nat) (P : Nat → Prop) : ∀ (n : Nat) (L : List Nat), L.Nodup →
    (∀ t, t ∈ L → u ≤ t ∧ t < u + n ∧ P t) → L.length ≤ lapTally u P n := by
  intro n
  induction n with
  | zero =>
    intro L _ h
    cases L with
    | nil => exact Nat.le_refl 0
    | cons a L =>
      have := h a List.mem_cons_self
      omega
  | succ n ih =>
    intro L hL h
    rw [tally_succ]
    by_cases hm : u + n ∈ L
    · have k := ih (L.erase (u+n)) (hL.erase _) fun t ht => by
        obtain ⟨h1, h2⟩ := hL.mem_erase_iff.mp ht
        obtain ⟨a, b, c⟩ := h t h2
        exact ⟨a, by omega, c⟩
      have e := List.length_erase_of_mem hm
      have s := slot_one (h _ hm).2.2
      omega
    · have k := ih L hL fun t ht => by
        obtain ⟨a, b, c⟩ := h t ht
        have : t ≠ u + n := fun e => hm (e ▸ ht)
        exact ⟨a, by omega, c⟩
      omega

private theorem tally_witness (u : Nat) (P : Nat → Prop) : ∀ n, 0 < lapTally u P n →
    ∃ p, u ≤ p ∧ p < u + n ∧ P p := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro h
    by_cases hP : P (u+n)
    · exact ⟨u+n, by omega, by omega, hP⟩
    · rw [tally_succ, slot_zero hP] at h
      obtain ⟨p, a, b, c⟩ := ih h
      exact ⟨p, a, by omega, c⟩

private theorem tally_two_witnesses (u : Nat) (P : Nat → Prop) : ∀ n, lapTally u P n = 2 →
    ∃ p q, u ≤ p ∧ p < q ∧ q < u + n ∧ P p ∧ P q := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by show ¬ (0 = 2); decide)
  | succ n ih =>
    intro h
    rw [tally_succ] at h
    by_cases hP : P (u+n)
    · rw [slot_one hP] at h
      obtain ⟨p, a, b, c⟩ := tally_witness u P n (by omega)
      exact ⟨p, u+n, a, b, by omega, c, hP⟩
    · rw [slot_zero hP] at h
      obtain ⟨p, q, a, b, c, d⟩ := ih h
      exact ⟨p, q, a, b, by omega, d⟩

/-- A tally equal to two has exactly two witnesses. -/
private theorem tally_two (u n : Nat) (P : Nat → Prop) (h : lapTally u P n = 2) :
    ∃ p q, u ≤ p ∧ p < q ∧ q < u + n ∧ ∀ t, u ≤ t → t < u + n → (P t ↔ t = p ∨ t = q) := by
  obtain ⟨p, q, hp, hpq, hq, Pp, Pq⟩ := tally_two_witnesses u P n h
  refine ⟨p, q, hp, hpq, hq, fun t ht ht' => ⟨fun Pt => ?_, ?_⟩⟩
  · apply Classical.byContradiction
    intro hno
    have k := tally_list u P n [t, p, q] (by simp; omega) (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨ht, ht', Pt⟩
      · exact ⟨hp, by omega, Pp⟩
      · exact ⟨by omega, hq, Pq⟩)
    rw [h] at k
    exact absurd k (by simp)
  · rintro (rfl | rfl)
    · exact Pp
    · exact Pq

/-- A tally equal to four is exhausted by four distinct witnesses. -/
private theorem tally_four (u n : Nat) (P : Nat → Prop) (h : lapTally u P n = 4) (a b c d : Nat)
    (hd : [a, b, c, d].Nodup) (hw : ∀ s, s ∈ [a, b, c, d] → u ≤ s ∧ s < u + n ∧ P s)
    (t : Nat) (ht : u ≤ t) (ht' : t < u + n) (Pt : P t) : t ∈ [a, b, c, d] := by
  apply Classical.byContradiction
  intro hno
  have k := tally_list u P n (t :: [a, b, c, d]) (List.nodup_cons.mpr ⟨hno, hd⟩) (by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨ht, ht', Pt⟩
    · exact hw s hs)
  rw [h] at k
  exact absurd k (by simp)

/-- The weight of a half-edge is the tally of the laps that use it. -/
private theorem weight_tally (u v : Nat) (huv : u ≤ v) (e : LatticeHalfEdge) :
    lapTally u (fun t => OnGamma (lapIter t Parity.blank) e) (v-u) = edgeWeight u v e := by
  rw [edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally_succ, ih]
    show _ = indSum u e n + ind u n e
    by_cases g : OnGamma (lapIter (u+n) Parity.blank) e
    · rw [slot_one g, (ind_one_iff u n e).mpr g]
    · rw [slot_zero g, (ind_zero_iff u n e).mpr g]

/-! ## The pointwise pair -/

/-- A bound between two tallies over the single lap t is an implication at t. -/
private theorem one_lap {t : Nat} {P Q : Nat → Prop} (h : lapTally t P (t+1-t) ≤ lapTally t Q (t+1-t)) (hP : P t) :
    Q t := by
  apply Classical.byContradiction
  intro hQ
  rw [show t+1-t = 0+1 by omega, tally_succ, tally_succ, slot_one (show P (t+0) from hP),
    slot_zero (show ¬ Q (t+0) from hQ)] at h
  exact absurd h (by show ¬ (0 + 1 ≤ 0 + 0); decide)

/-- At a mark the origin is visited twice from the other block. -/
private theorem origin_double (b : Rotor) (t : Nat) (hd : blockDouble (pairCell b) b t) :
    blockDouble (0,0) (otherBlock b) t := by
  cases b
  · exact one_lap (west_orientation_bounds t (t+1) (Nat.le_succ t)).2.1 hd
  · exact one_lap (east_orientation_bounds t (t+1) (Nat.le_succ t)).2.1 hd

/-- South at a cell gives the side paired with it by the rotor there. -/
private theorem south_mate {σ : SymbolField} {x : Cell} {b : Rotor} {s : Side} (hr : rotorOf (σ x) = b)
    (hm : (Tile.ofRotor (oddColour x) b).mate Side.south = s) (g : OnGamma σ ⟨x,Side.south⟩) : OnGamma σ ⟨x,s⟩ := by
  have k := (onGamma_mate σ x Side.south).mpr g
  rw [tiling_apply, hr, hm] at k
  exact k

/-- If both sides of an opposite pair are used, the cell is visited twice. -/
private theorem two_of_opposite (t : Nat) (x : Cell) (s : Side) (h1 : OnGamma (lapIter t Parity.blank) ⟨x,s⟩)
    (h2 : OnGamma (lapIter t Parity.blank) ⟨x,s.opposite⟩) : visitCount (lapIter t Parity.blank) x = 2 := by
  have e : ind t 0 ⟨x,s⟩ + ind t 0 ⟨x,s.opposite⟩ = visitCount (lapIter t Parity.blank) x := ind_opp t 0 x s
  rw [(ind_one_iff t 0 _).mpr h1, (ind_one_iff t 0 _).mpr h2] at e
  exact e.symm

/-- **A mark and its mate.** For any separation and either side: at a mark the origin is visited twice from the other block;
at the mate `pairCell b` is visited twice from the other block and the origin is visited from the block b; both laps use the
outward side. -/
theorem marked_double_pair (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (b : Rotor) (t : Nat) (ht : u ≤ t) (htv : t < v)
    (hd : blockDouble (pairCell b) b t) :
    blockDouble (0,0) (otherBlock b) t ∧
    blockDouble (pairCell b) (otherBlock b) (mirrorMate u v t) ∧
    blockVisit (0,0) b (mirrorMate u v t) ∧
    OnGamma (lapIter t Parity.blank) ⟨pairCell b, pairSide b⟩ ∧
    OnGamma (lapIter (mirrorMate u v t) Parity.blank) ⟨pairCell b, pairSide b⟩ := by
  have _ := And.intro huv htv  -- premises of the statement that this proof does not need
  have hO := origin_double b t hd
  obtain ⟨gO, rO⟩ := mate_partner u v hu hv h t ht 0 (otherBlock b) hO
  rw [other_other] at rO
  obtain ⟨gX, rX⟩ : OnGamma (lapIter (mirrorMate u v t) Parity.blank) ⟨pairCell b,Side.south⟩ ∧
      rotorOf (lapIter (mirrorMate u v t) Parity.blank (pairCell b)) = otherBlock b := by
    obtain ⟨i, hi⟩ := pairCell_row b
    rw [hi] at hd ⊢
    exact mate_partner u v hu hv h t ht i b hd
  -- At the mate O uses the side towards X, and X its outward side.
  have inward : OnGamma (lapIter (mirrorMate u v t) Parity.blank) ⟨pairCell b, (pairSide b).opposite⟩ := by
    rw [← cross_pair]
    exact (onGamma_cross _ _).mpr (south_mate rO (origin_table b) gO)
  have outward := south_mate rX (neighbour_table b) gX
  exact ⟨hO, ⟨rX, two_of_opposite _ _ _ outward inward⟩, ⟨rO, visit_pos gO⟩,
    (visitCount_two_iff _ _).mp hd.2 _, outward⟩

/-! ## The counts at separation sixteen -/

/-- With weight 12 on the side of the block b there are two marks, and the outward weight is 4. -/
private theorem heavy_counts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20)
    (b : Rotor) (hb : edgeWeight u v ⟨(0,0),pairSide b⟩ = 12) :
    lapTally u (blockDouble (pairCell b) b) (v-u) = 2 ∧ edgeWeight u v ⟨pairCell b, pairSide b⟩ = 4 := by
  rcases sixteen_lap_w20_counts u v hu hv huv h16 h hW with ⟨hO, hX, -⟩ | ⟨hO, -, hY⟩
  · cases b
    · exact ⟨hX.2.2.2, hX.1⟩
    · exact absurd (hO.2.1.symm.trans hb) (by decide)
  · cases b
    · exact absurd (hO.1.symm.trans hb) (by decide)
    · exact ⟨hY.2.2.2, hY.1⟩

/-- A lap does not start in both blocks. -/
private theorem not_both {x : Cell} {b : Rotor} {t : Nat} (h1 : blockDouble x b t) :
    ¬ blockDouble x (otherBlock b) t := fun h2 => other_ne b (h2.1.symm.trans h1.1)

/-- **Two marks.** On the heavier side there are exactly two marks, and they and their mates are four distinct laps. -/
theorem twenty_marked_doubles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20)
    (b : Rotor) (hb : edgeWeight u v ⟨(0,0),pairSide b⟩ = 12) :
    ∃ p q, TwoMarks u v b p q := by
  obtain ⟨p, q, hp, hpq, hq, hiff⟩ := tally_two u (v-u) _ (heavy_counts u v hu hv huv h16 h hW b hb).1
  rw [Nat.add_sub_cancel' (Nat.le_of_lt huv)] at hq hiff
  have wp := mirrorMate_window u v hu hv huv p hp (by omega)
  have wq := mirrorMate_window u v hu hv huv q (by omega) hq
  have dp := (hiff p hp (by omega)).mpr (Or.inl rfl)
  have dq := (hiff q (by omega) hq).mpr (Or.inr rfl)
  have mp := (marked_double_pair u v hu hv huv h b p hp (by omega) dp).2.1
  have mq := (marked_double_pair u v hu hv huv h b q (by omega) hq dq).2.1
  refine ⟨p, q, hp, hpq, hq, wp.2.2.1.symm, wq.2.2.1.symm, fun e => ?_, fun e => ?_, fun e => ?_, hiff⟩
  · rw [← e] at mq
    exact not_both dp mq
  · rw [← e] at mp
    exact not_both dq mp
  · have k := wp.2.2.2.1
    rw [e, wq.2.2.2.1] at k
    omega

/-- **Exhaustion.** The two marks and their mates are the only outward laps, and the mates are the only double visits from
the other block. Any other visit is a single one through the inward side. -/
theorem twenty_four_uses (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20)
    (b : Rotor) (hb : edgeWeight u v ⟨(0,0),pairSide b⟩ = 12)
    (p q : Nat) (hm : TwoMarks u v b p q) :
    FourUses u v b p q := by
  obtain ⟨hp, hpq, hq, n1, n2, n3, n4, n5, hiff⟩ := hm
  have hle := Nat.le_of_lt huv
  have wp := mirrorMate_window u v hu hv huv p hp (by omega)
  have wq := mirrorMate_window u v hu hv huv q (by omega) hq
  have dp := (hiff p hp (by omega)).mpr (Or.inl rfl)
  have dq := (hiff q (by omega) hq).mpr (Or.inr rfl)
  obtain ⟨-, mp, -, op, op'⟩ := marked_double_pair u v hu hv huv h b p hp (by omega) dp
  obtain ⟨-, mq, -, oq, oq'⟩ := marked_double_pair u v hu hv huv h b q (by omega) hq dq
  have h4 := (weight_tally u v hle ⟨pairCell b, pairSide b⟩).trans (heavy_counts u v hu hv huv h16 h hW b hb).2
  have out : ∀ t, u ≤ t → t < v → (OnGamma (lapIter t Parity.blank) ⟨pairCell b, pairSide b⟩ ↔
      t = p ∨ t = mirrorMate u v p ∨ t = q ∨ t = mirrorMate u v q) := by
    intro t ht htv
    constructor
    · intro g
      have k := tally_four u (v-u) _ h4 p (mirrorMate u v p) q (mirrorMate u v q)
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
            List.nodup_nil, and_true]
          exact ⟨⟨n1, Nat.ne_of_lt hpq, n3⟩, ⟨n4.symm, n5⟩, n2⟩)
        (by
          rw [Nat.add_sub_cancel' hle]
          intro s hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with e | e | e | e <;> rw [e]
          · exact ⟨hp, by omega, op⟩
          · exact ⟨wp.1, wp.2.1, op'⟩
          · exact ⟨by omega, hq, oq⟩
          · exact ⟨wq.1, wq.2.1, oq'⟩)
        t ht (by omega) g
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using k
    · rintro (e | e | e | e) <;> rw [e]
      · exact op
      · exact op'
      · exact oq
      · exact oq'
  intro t ht htv
  refine ⟨out t ht htv, ⟨fun d => ?_, ?_⟩, fun hno hpos => ?_⟩
  · rcases (out t ht htv).mp ((visitCount_two_iff _ _).mp d.2 _) with e | e | e | e
    · rw [e] at d
      exact absurd d (not_both dp)
    · exact Or.inl e
    · rw [e] at d
      exact absurd d (not_both dq)
    · exact Or.inr e
  · rintro (e | e) <;> rw [e]
    · exact mp
    · exact mq
  · have e : ind t 0 ⟨pairCell b, pairSide b⟩ + ind t 0 ⟨pairCell b, (pairSide b).opposite⟩ =
        visitCount (lapIter t Parity.blank) (pairCell b) := ind_opp t 0 _ _
    have z : ind t 0 ⟨pairCell b, pairSide b⟩ = 0 := (ind_zero_iff t 0 _).mpr hno
    have l := ind_le_one t 0 ⟨pairCell b, (pairSide b).opposite⟩
    exact ⟨by omega, (ind_one_iff t 0 _).mp (by omega)⟩

/-- **The two physical alternatives at W = 20.** The heavier side of the origin has weight 12, and the neighbour on that side
has exactly two marks, whose cyclic mirror pairs contain all its outward uses. -/
theorem twenty_marked_pairs (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20) :
    (edgeWeight u v ⟨(0,0),Side.west⟩ = 12 ∧
      ∃ p q, TwoMarks u v .left p q ∧ FourUses u v .left p q) ∨
    (edgeWeight u v ⟨(0,0),Side.east⟩ = 12 ∧
      ∃ p q, TwoMarks u v .right p q ∧ FourUses u v .right p q) := by
  have side : ∀ b, edgeWeight u v ⟨(0,0),pairSide b⟩ = 12 → ∃ p q, TwoMarks u v b p q ∧ FourUses u v b p q := by
    intro b hb
    obtain ⟨p, q, hm⟩ := twenty_marked_doubles u v hu hv huv h16 h hW b hb
    exact ⟨p, q, hm, twenty_four_uses u v hu hv huv h16 h hW b hb p q hm⟩
  rcases sixteen_lap_w20_counts u v hu hv huv h16 h hW with ⟨hO, -, -⟩ | ⟨hO, -, -⟩
  · exact Or.inl ⟨hO.1, side .left hO.1⟩
  · exact Or.inr ⟨hO.2.1, side .right hO.2.1⟩

end TurmiteLean.Highways.PlateauSixteenLap
