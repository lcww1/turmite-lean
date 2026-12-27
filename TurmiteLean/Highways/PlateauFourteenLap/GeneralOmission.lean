import TurmiteLean.Highways.PlateauTwelveLap.TwelveLap

/-!
# The general omission inequality

**Conventions.** D = v - u, and tallies and weights run over the whole window `[u, v)`. Symbols, rotors and tiles are read
before the lap in question. Cyclic neighbours of a slot are taken on the offset modulo D, so the slot D - 1 is followed by
the slot 0. O = (0, 0), X = (-1, 0) and Y = (1, 0). The block `left` holds the symbols 0 and 1, the block `right` the symbols
2 and 3. For a fixed column i, Q is the weight of the north side of (i, 0). A *mark* is a single visit to X in the block
`left` or a single visit to Y in the block `right`: the lap uses the south side of that cell and not its outward side.

* `blockSingle`: the rotor of a cell before a lap is b, and the lap visits the cell exactly once.
* `blockVisit_tally_split`: visits in a block are single or double. No hypothesis on returns is used.
* `north_plus_singles_le`: Q plus the number of marks is at most D.
* `general_omission_inequality`: Q plus the south weights of X and Y is at most D plus the outward weights of X and Y.

**Scope.** The two inequalities assume that u and v are odd, that u < v and that the return data are equal. The separation is
arbitrary, the column i may lie on the return mask, and the outward sides of X and Y may be used. Nothing is assumed about
first contacts, and no left-right symmetry of the history is used. These are necessary conditions on a pair of returns: it is
not shown that such a pair exists, and no separation is excluded here. No stage is evaluated.

**Direction.** The marked form is proved first. The second inequality follows from it by the split and the neighbour counts,
which give south weight = marks + outward weight at X and at Y. The converse is not used.

**Argument.** A mark whose lap omits the north side of (i, 0) is charged to its own slot. Otherwise the mark is exceptional.
Take a mark at X; the case of Y is the same with all symbols shifted by 2. An exceptional mark excludes the reflected loop,
so O is visited twice, from the symbol 2. If X has the symbol 0, the next slot carries the loop and the one after it omits
the north side, because an omission is never isolated. If X has the symbol 1, the same holds for the two preceding slots.
So the mark moves by two slots, forward or backward, to an omission without a mark. The symbol of O at the destination is 1
or 0 for a mark at X and 3 or 2 for a mark at Y, which determines the direction and the shift, so no destination is used twice.

At the join only the following is used: the symbols of O, X and Y agree at u and v, since these cells are off the return
mask, and an omission is not isolated in the cyclic order. No lap after v is used, and the history is not assumed periodic.
-/

namespace TurmiteLean.Highways.PlateauFourteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap PlateauSeparation

/-- The rotor of x before the lap at t is b, and that lap visits x exactly once. -/
def blockSingle (x : Cell) (b : Rotor) (t : Nat) : Prop :=
  rotorOf (lapIter t Parity.blank x) = b ∧ visitCount (lapIter t Parity.blank) x = 1

/-! ## The split of a tally -/

open Classical in
/-- The contribution of the lap at u + k to a tally. -/
private noncomputable def slot (u k : Nat) (P : Nat → Prop) : Nat := if P (u+k) then 1 else 0

private theorem tally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + slot u n P := rfl

private theorem slot_spec (u k : Nat) (P : Nat → Prop) : slot u k P ≤ 1 ∧ (slot u k P = 1 ↔ P (u+k)) := by
  unfold slot
  split
  · next h => exact ⟨Nat.le_refl 1, fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨Nat.zero_le 1, fun g => absurd g (by decide), fun g => absurd g h⟩

private theorem slot_split (u k : Nat) (x : Cell) (b : Rotor) :
    slot u k (blockVisit x b) = slot u k (blockSingle x b) + slot u k (blockDouble x b) := by
  obtain ⟨a1, a2⟩ := slot_spec u k (blockVisit x b)
  obtain ⟨b1, b2⟩ := slot_spec u k (blockSingle x b)
  obtain ⟨c1, c2⟩ := slot_spec u k (blockDouble x b)
  have hle := visitCount_le_two (lapIter (u+k) Parity.blank) x
  generalize slot u k (blockVisit x b) = A at *
  generalize slot u k (blockSingle x b) = B at *
  generalize slot u k (blockDouble x b) = C at *
  unfold blockVisit at a2
  unfold blockSingle at b2
  unfold blockDouble at c2
  by_cases hr : rotorOf (lapIter (u+k) Parity.blank x) = b
  · simp only [hr, true_and] at a2 b2 c2
    omega
  · simp only [hr, false_and, iff_false] at a2 b2 c2
    omega

/-- **The split.** A visit to x in the block b is a single or a double one. -/
theorem blockVisit_tally_split (u n : Nat) (x : Cell) (b : Rotor) :
    lapTally u (blockVisit x b) n =
      lapTally u (blockSingle x b) n + lapTally u (blockDouble x b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := slot_split u n x b
    simp only [tally_succ]
    omega

/-! ## Tile and symbol tables -/

private theorem left_iff : ∀ a : Symbol, rotorOf a = .left ↔ a.val < 2 := by decide

private theorem right_iff : ∀ a : Symbol, rotorOf a = .right ↔ 2 ≤ a.val := by decide

private theorem origin_low : ∀ a : Symbol, a.val < 2 →
    (Tile.ofRotor (oddColour (0,0)) (rotorOf a)).mate Side.south = Side.west := by decide

private theorem origin_high : ∀ a : Symbol, 2 ≤ a.val →
    (Tile.ofRotor (oddColour (0,0)) (rotorOf a)).mate Side.south = Side.east := by decide

private theorem west_low : ∀ a : Symbol, a.val < 2 →
    (Tile.ofRotor (oddColour (-1,0)) (rotorOf a)).mate Side.east = Side.south := by decide

private theorem east_high : ∀ a : Symbol, 2 ≤ a.val →
    (Tile.ofRotor (oddColour (1,0)) (rotorOf a)).mate Side.west = Side.south := by decide

private theorem val_step (a : Symbol) (n : Nat) : (a + increment n).val = (a.val + n) % 4 := by
  have h : (a + increment n).val = (a.val + n % 4) % 4 := Fin.val_add a (increment n)
  omega

/-! ## One lap -/

/-- The relations of one lap for a neighbour of the origin, in symbols shifted so that its block is {0, 1}: `p`, `q` are the
residues at the origin and at the neighbour, `m`, `a` their visit counts, `w` the use of the edge between them, `g` the use
of the chosen north side and `h` the mark. -/
private def LapFacts (p q m a w g h : Nat) : Prop :=
  (p < 4 ∧ q < 4) ∧ (m = 1 ∨ m = 2) ∧ (m = 2 → p % 2 = 0) ∧ (a = 2 → q % 2 = 0) ∧ a ≤ 2 ∧
  (p < 2 → w = 1) ∧ (2 ≤ p → w + 1 = m) ∧ (w = 1 → 1 ≤ a) ∧
  h ≤ 1 ∧ (h = 1 ↔ q < 2 ∧ a = 1) ∧ (h = 1 → w = 1) ∧ (p < 2 → q < 2 → g = 0 ∧ m = 1) ∧ g ≤ 1

/-- Paired sides are used on the same laps. -/
private theorem ind_paired (u k : Nat) (x : Cell) {s s' : Side}
    (h : (tiling (lapIter (u+k) Parity.blank) x).mate s = s') : ind u k ⟨x,s'⟩ = ind u k ⟨x,s⟩ := by
  subst h
  exact gammaIndicator_mate _ x s

private theorem loop_north_zero (u k : Nat) (h : WestLoopAt (u+k) ∨ EastLoopAt (u+k)) (i : Int) :
    ind u k ⟨(i,0),Side.north⟩ = 0 :=
  (ind_zero_iff u k _).mpr
    (reflected_loop_no_north _ (lapIter_reflect (u+k) _ blank_reflInvariant) h i)

/-- A double visit starts at an even symbol. -/
private theorem double_even (u k : Nat) (x : Cell) (h : vis u k x = 2) :
    (lapIter (u+k) Parity.blank x).val % 2 = 0 :=
  congrArg Fin.val (stageH1 Parity.blank blank_blockAligned (u+k) x h)

private theorem west_corner (u k : Nat) (h : ind u k ⟨(-1,0),Side.west⟩ = 1) : ind u k ⟨(-1,0),Side.south⟩ = 1 :=
  (ind_one_iff u k _).mpr (west_outward_forces_south _ ((ind_one_iff u k _).mp h))

private theorem east_corner (u k : Nat) (h : ind u k ⟨(1,0),Side.east⟩ = 1) : ind u k ⟨(1,0),Side.south⟩ = 1 :=
  (ind_one_iff u k _).mpr (east_outward_forces_south _ ((ind_one_iff u k _).mp h))

private theorem west_lap (u k : Nat) (i : Int) :
    LapFacts (((lapIter (u+k) Parity.blank (0,0)).val + 0) % 4) (((lapIter (u+k) Parity.blank (-1,0)).val + 0) % 4)
      (vis u k (0,0)) (vis u k (-1,0)) (ind u k ⟨(0,0),Side.west⟩) (ind u k ⟨(i,0),Side.north⟩)
      (slot u k (blockSingle (-1,0) .left)) ∧
    (slot u k (blockSingle (-1,0) .left) = 1 → ind u k ⟨(-1,0),Side.south⟩ = 1) := by
  have oS := origin_south_one u k
  have oew := ind_ew u k (0,0)
  have xew := ind_ew u k (-1,0)
  have cr : ind u k ⟨(-1,0),Side.east⟩ = ind u k ⟨(0,0),Side.west⟩ := ind_cross u k ⟨(0,0),Side.west⟩
  have l1 := ind_le_one u k ⟨(0,0),Side.west⟩
  have l2 := ind_le_one u k ⟨(0,0),Side.east⟩
  have l3 := ind_le_one u k ⟨(-1,0),Side.west⟩
  have l4 := ind_le_one u k ⟨(i,0),Side.north⟩
  have oL := fun g => ind_paired u k (0,0) (origin_low (lapIter (u+k) Parity.blank (0,0)) g)
  have oR := fun g => ind_paired u k (0,0) (origin_high (lapIter (u+k) Parity.blank (0,0)) g)
  have xL := fun g => ind_paired u k (-1,0) (west_low (lapIter (u+k) Parity.blank (-1,0)) g)
  have hc := west_corner u k
  have e1 := double_even u k (0,0)
  have e2 := double_even u k (-1,0)
  have b1 := (lapIter (u+k) Parity.blank (0,0)).isLt
  have b2 := (lapIter (u+k) Parity.blank (-1,0)).isLt
  obtain ⟨s1, s2⟩ := slot_spec u k (blockSingle (-1,0) .left)
  have s3 : slot u k (blockSingle (-1,0) .left) = 1 ↔
      (lapIter (u+k) Parity.blank (-1,0)).val < 2 ∧ vis u k (-1,0) = 1 :=
    s2.trans (and_congr (left_iff _) Iff.rfl)
  have lp : (lapIter (u+k) Parity.blank (0,0)).val < 2 → (lapIter (u+k) Parity.blank (-1,0)).val < 2 →
      ind u k ⟨(i,0),Side.north⟩ = 0 ∧ ind u k ⟨(0,0),Side.north⟩ = 0 := fun g g' =>
    have hl : WestLoopAt (u+k) := ⟨origin_low _ g, west_low _ g'⟩
    ⟨loop_north_zero u k (Or.inl hl) i, loop_north_zero u k (Or.inl hl) 0⟩
  have ns := ind_ns u k (0,0)
  clear s2
  generalize slot u k (blockSingle (-1,0) .left) = h at *
  unfold LapFacts
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

private theorem east_lap (u k : Nat) (i : Int) :
    LapFacts (((lapIter (u+k) Parity.blank (0,0)).val + 2) % 4) (((lapIter (u+k) Parity.blank (1,0)).val + 2) % 4)
      (vis u k (0,0)) (vis u k (1,0)) (ind u k ⟨(0,0),Side.east⟩) (ind u k ⟨(i,0),Side.north⟩)
      (slot u k (blockSingle (1,0) .right)) ∧
    (slot u k (blockSingle (1,0) .right) = 1 → ind u k ⟨(1,0),Side.south⟩ = 1) := by
  have oS := origin_south_one u k
  have oew := ind_ew u k (0,0)
  have xew := ind_ew u k (1,0)
  have cr : ind u k ⟨(1,0),Side.west⟩ = ind u k ⟨(0,0),Side.east⟩ := ind_cross u k ⟨(0,0),Side.east⟩
  have l1 := ind_le_one u k ⟨(0,0),Side.west⟩
  have l2 := ind_le_one u k ⟨(0,0),Side.east⟩
  have l3 := ind_le_one u k ⟨(1,0),Side.east⟩
  have l4 := ind_le_one u k ⟨(i,0),Side.north⟩
  have oL := fun g => ind_paired u k (0,0) (origin_low (lapIter (u+k) Parity.blank (0,0)) g)
  have oR := fun g => ind_paired u k (0,0) (origin_high (lapIter (u+k) Parity.blank (0,0)) g)
  have xR := fun g => ind_paired u k (1,0) (east_high (lapIter (u+k) Parity.blank (1,0)) g)
  have hc := east_corner u k
  have e1 := double_even u k (0,0)
  have e2 := double_even u k (1,0)
  have b1 := (lapIter (u+k) Parity.blank (0,0)).isLt
  have b2 := (lapIter (u+k) Parity.blank (1,0)).isLt
  obtain ⟨s1, s2⟩ := slot_spec u k (blockSingle (1,0) .right)
  have s3 : slot u k (blockSingle (1,0) .right) = 1 ↔
      2 ≤ (lapIter (u+k) Parity.blank (1,0)).val ∧ vis u k (1,0) = 1 :=
    s2.trans (and_congr (right_iff _) Iff.rfl)
  have lp : 2 ≤ (lapIter (u+k) Parity.blank (0,0)).val → 2 ≤ (lapIter (u+k) Parity.blank (1,0)).val →
      ind u k ⟨(i,0),Side.north⟩ = 0 ∧ ind u k ⟨(0,0),Side.north⟩ = 0 := fun g g' =>
    have hl : EastLoopAt (u+k) := ⟨origin_high _ g, east_high _ g'⟩
    ⟨loop_north_zero u k (Or.inr hl) i, loop_north_zero u k (Or.inr hl) 0⟩
  have ns := ind_ns u k (0,0)
  clear s2
  generalize slot u k (blockSingle (1,0) .right) = h at *
  unfold LapFacts
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

/-- X and Y are not both marked: apart from O a lap crosses the mirror at one column only. -/
private theorem marks_exclusive (u k : Nat) :
    slot u k (blockSingle (-1,0) .left) + slot u k (blockSingle (1,0) .right) ≤ 1 := by
  have h1 := (west_lap u k 0).2
  have h2 := (east_lap u k 0).2
  have l1 := (slot_spec u k (blockSingle (-1,0) .left)).1
  have l2 := (slot_spec u k (blockSingle (1,0) .right)).1
  have key : ¬ (ind u k ⟨(-1,0),Side.south⟩ = 1 ∧ ind u k ⟨(1,0),Side.south⟩ = 1) := by
    rintro ⟨g1, g2⟩
    obtain ⟨a, -, ha⟩ := lap_crossings u k
    have k1 := (ha (-1)).mp ((ind_one_iff u k _).mp g1)
    have k2 := (ha 1).mp ((ind_one_iff u k _).mp g2)
    omega
  omega

/-! ## Moving an exceptional mark

A sequence is indexed by all natural numbers and will be read on offsets modulo D. -/

/-- The relations along the slots for one neighbour. -/
private structure Frame (p q m a w g h : Nat → Nat) : Prop where
  lap : ∀ n, LapFacts (p n) (q n) (m n) (a n) (w n) (g n) (h n)
  stepO : ∀ n, p (n+1) = (p n + m n) % 4
  stepX : ∀ n, q (n+1) = (q n + a n) % 4
  gap : ∀ n, g (n+1) = 0 → g n = 0 ∨ g (n+2) = 0

/-- An exceptional mark at the residue 0 moves two slots forward, to an omission without a mark. -/
private theorem move_forward {p q m a w g h : Nat → Nat} (F : Frame p q m a w g h) (n : Nat)
    (h0 : h n = 1) (q0 : q n = 0) (g0 : g n = 1) :
    p (n+2) = 1 ∧ m (n+2) = 1 ∧ h (n+2) = 0 ∧ g (n+2) = 0 := by
  have l0 := F.lap n
  have l1 := F.lap (n+1)
  have l2 := F.lap (n+2)
  have o0 := F.stepO n
  have o1 : p (n+2) = _ := F.stepO (n+1)
  have x0 := F.stepX n
  have x1 : q (n+2) = _ := F.stepX (n+1)
  have om := F.gap n
  unfold LapFacts at l0 l1 l2
  have a1 : p n = 2 ∧ m n = 2 ∧ a n = 1 := by clear l1 l2; omega
  have a2 : p (n+1) = 0 ∧ q (n+1) = 1 := by clear l1 l2; omega
  have a3 : m (n+1) = 1 ∧ a (n+1) = 1 ∧ g (n+1) = 0 := by clear l0 l2; omega
  clear l0 l1
  omega

/-- An exceptional mark at the residue 1 moves two slots backward, to an omission without a mark. -/
private theorem move_backward {p q m a w g h : Nat → Nat} (F : Frame p q m a w g h) (n : Nat)
    (h2 : h (n+2) = 1) (q2 : q (n+2) = 1) (g2 : g (n+2) = 1) :
    p n = 0 ∧ m n = 1 ∧ h n = 0 ∧ g n = 0 := by
  have l0 := F.lap n
  have l1 := F.lap (n+1)
  have l2 := F.lap (n+2)
  have o0 := F.stepO n
  have o1 : p (n+2) = _ := F.stepO (n+1)
  have x0 := F.stepX n
  have x1 : q (n+2) = _ := F.stepX (n+1)
  have om := F.gap n
  unfold LapFacts at l0 l1 l2
  have a1 : p (n+2) = 2 := by clear l0 l1; omega
  have a2 : w (n+1) = 1 := by clear l0 l2; omega
  have a3 : q (n+1) = 0 ∧ a (n+1) = 1 := by clear l0 l2; omega
  have a4 : p (n+1) = 1 ∧ g (n+1) = 0 := by clear l0 l2; omega
  have a5 : p n = 0 ∧ m n = 1 := by clear l1 l2; omega
  have a6 : 1 ≤ a n := by clear l1 l2; omega
  clear l1 l2
  omega

/-- The indicator of an exceptional mark at the residue r. -/
private def exc (r : Nat) (q g h : Nat → Nat) (n : Nat) : Nat := if h n = 1 ∧ q n = r ∧ g n = 1 then 1 else 0

private theorem exc_spec (r : Nat) (q g h : Nat → Nat) (n : Nat) :
    exc r q g h n ≤ 1 ∧ (exc r q g h n = 1 ↔ h n = 1 ∧ q n = r ∧ g n = 1) := by
  unfold exc
  split
  · next e => exact ⟨Nat.le_refl 1, fun _ => e, fun _ => rfl⟩
  · next e => exact ⟨Nat.zero_le 1, fun f => absurd f (by decide), fun f => absurd f e⟩

private theorem exc_period (r D : Nat) {q g h : Nat → Nat} (hq : ∀ n, q (n+D) = q n) (hg : ∀ n, g (n+D) = g n)
    (hh : ∀ n, h (n+D) = h n) (n : Nat) : exc r q g h (n+D) = exc r q g h n := by
  have a := exc_spec r q g h (n+D)
  have b := exc_spec r q g h n
  rw [hq, hg, hh] at a
  have c := a.2.trans b.2.symm
  omega

/-- The charge of one slot. The two frames share the origin, whose residues differ by 2. At most one exceptional mark enters
a slot, and then the slot has neither a mark nor a use of the chosen north side. -/
private theorem slot_charge {p q m a w g h p' q' a' w' h' : Nat → Nat}
    (F : Frame p q m a w g h) (F' : Frame p' q' m a' w' g h')
    (hp : ∀ n, p' n = (p n + 2) % 4) (hx : ∀ n, h n + h' n ≤ 1) (n : Nat) :
    (h (n+2) + h' (n+2)) + g (n+2) + (exc 0 q g h n + exc 0 q' g h' n) + (exc 1 q g h (n+4) + exc 1 q' g h' (n+4)) ≤
      1 + (exc 0 q g h (n+2) + exc 0 q' g h' (n+2)) + (exc 1 q g h (n+2) + exc 1 q' g h' (n+2)) := by
  have f1 := move_forward F n
  have f2 := move_forward F' n
  have b1 := move_backward F (n+2)
  have b2 := move_backward F' (n+2)
  have e1 := exc_spec 0 q g h n
  have e2 := exc_spec 0 q' g h' n
  have e3 := exc_spec 1 q g h (n+4)
  have e4 := exc_spec 1 q' g h' (n+4)
  have e5 := exc_spec 0 q g h (n+2)
  have e6 := exc_spec 0 q' g h' (n+2)
  have e7 := exc_spec 1 q g h (n+2)
  have e8 := exc_spec 1 q' g h' (n+2)
  have l := F.lap (n+2)
  have l' := F'.lap (n+2)
  have x := hx (n+2)
  have r := hp (n+2)
  unfold LapFacts at l l'
  -- What an incoming mark says about the slot.
  have i1 : exc 0 q g h n = 1 → p (n+2) = 1 ∧ h (n+2) = 0 ∧ h' (n+2) = 0 ∧ g (n+2) = 0 := fun t => by
    obtain ⟨t1, t2, t3⟩ := e1.2.mp t
    have := f1 t1 t2 t3
    clear e1 e2 e3 e4 e5 e6 e7 e8 f1 f2 b1 b2
    omega
  have i2 : exc 0 q' g h' n = 1 → p (n+2) = 3 ∧ h (n+2) = 0 ∧ h' (n+2) = 0 ∧ g (n+2) = 0 := fun t => by
    obtain ⟨t1, t2, t3⟩ := e2.2.mp t
    have := f2 t1 t2 t3
    clear e1 e2 e3 e4 e5 e6 e7 e8 f1 f2 b1 b2
    omega
  have i3 : exc 1 q g h (n+4) = 1 → p (n+2) = 0 ∧ h (n+2) = 0 ∧ h' (n+2) = 0 ∧ g (n+2) = 0 := fun t => by
    obtain ⟨t1, t2, t3⟩ := e3.2.mp t
    have := b1 t1 t2 t3
    clear e1 e2 e3 e4 e5 e6 e7 e8 f1 f2 b1 b2
    omega
  have i4 : exc 1 q' g h' (n+4) = 1 → p (n+2) = 2 ∧ h (n+2) = 0 ∧ h' (n+2) = 0 ∧ g (n+2) = 0 := fun t => by
    obtain ⟨t1, t2, t3⟩ := e4.2.mp t
    have := b2 t1 t2 t3
    clear e1 e2 e3 e4 e5 e6 e7 e8 f1 f2 b1 b2
    omega
  -- An exceptional mark at the slot itself leaves it.
  have o1 : h (n+2) = 1 → g (n+2) = 1 → exc 0 q g h (n+2) = 1 ∨ exc 1 q g h (n+2) = 1 := fun t t' => by
    have := l.2.2.2.2.2.2.2.2.2.1.mp t
    rcases (show q (n+2) = 0 ∨ q (n+2) = 1 by omega) with z | z
    · exact Or.inl (e5.2.mpr ⟨t, z, t'⟩)
    · exact Or.inr (e7.2.mpr ⟨t, z, t'⟩)
  have o2 : h' (n+2) = 1 → g (n+2) = 1 → exc 0 q' g h' (n+2) = 1 ∨ exc 1 q' g h' (n+2) = 1 := fun t t' => by
    have := l'.2.2.2.2.2.2.2.2.2.1.mp t
    rcases (show q' (n+2) = 0 ∨ q' (n+2) = 1 by omega) with z | z
    · exact Or.inl (e6.2.mpr ⟨t, z, t'⟩)
    · exact Or.inr (e8.2.mpr ⟨t, z, t'⟩)
  have g1 : g (n+2) ≤ 1 := l.2.2.2.2.2.2.2.2.2.2.2.2
  have k1 := e1.1
  have k2 := e2.1
  have k3 := e3.1
  have k4 := e4.1
  clear e1 e2 e3 e4 e5 e6 e7 e8 f1 f2 b1 b2 l l' r
  by_cases c1 : exc 0 q g h n = 1
  · have := i1 c1; omega
  by_cases c2 : exc 0 q' g h' n = 1
  · have := i2 c2; omega
  by_cases c3 : exc 1 q g h (n+4) = 1
  · have := i3 c3; omega
  by_cases c4 : exc 1 q' g h' (n+4) = 1
  · have := i4 c4; omega
  clear i1 i2 i3 i4
  omega

/-! ## Sums over one period -/

/-- The sum of f over the indices below n. -/
private def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f n

private theorem sum_succ (f : Nat → Nat) (n : Nat) : sum f (n+1) = sum f n + f n := rfl

private theorem sum_shift_one (f : Nat → Nat) : ∀ n, sum (fun k => f (k+1)) n + f 0 = sum f n + f n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum_succ]
    omega

/-- The sum of a periodic function over one period does not depend on the first index. -/
private theorem sum_shift (D : Nat) (f : Nat → Nat) (hf : ∀ n, f (n+D) = f n) :
    ∀ j, sum (fun k => f (k+j)) D = sum f D := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := sum_shift_one (fun k => f (k+j)) D
    have e : f (D+j) = f (0+j) := by rw [Nat.add_comm D j, hf, Nat.zero_add]
    have c : (fun k => f (k+1+j)) = fun k => f (k+(j+1)) := by
      funext k
      rw [Nat.add_assoc, Nat.add_comm 1 j]
    simp only [c] at h
    omega

/-- The charges summed over one period: the moving terms cancel. -/
private theorem period_bound (D : Nat) (H G E B : Nat → Nat)
    (hH : ∀ n, H (n+D) = H n) (hG : ∀ n, G (n+D) = G n) (hE : ∀ n, E (n+D) = E n) (hB : ∀ n, B (n+D) = B n)
    (hc : ∀ n, H (n+2) + G (n+2) + E n + B (n+4) ≤ 1 + E (n+2) + B (n+2)) :
    sum G D + sum H D ≤ D := by
  have key : ∀ n, sum (fun k => H (k+2)) n + sum (fun k => G (k+2)) n + sum E n + sum (fun k => B (k+4)) n ≤
      n + sum (fun k => E (k+2)) n + sum (fun k => B (k+2)) n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      have := hc n
      simp only [sum_succ]
      omega
  have k := key D
  rw [sum_shift D H hH 2, sum_shift D G hG 2, sum_shift D E hE 2, sum_shift D B hB 2, sum_shift D B hB 4] at k
  omega

/-! ## The cyclic frame of a window -/

/-- The successor of an offset modulo D. -/
private theorem mod_succ (D n : Nat) (hD : 0 < D) :
    (n % D + 1 = D ∧ (n+1) % D = 0) ∨ (n % D + 1 < D ∧ (n+1) % D = n % D + 1) := by
  have h := Nat.mod_lt n hD
  have e : (n+1) % D = (n % D + 1) % D := (Nat.mod_add_mod n D 1).symm
  rcases Nat.lt_or_ge (n % D + 1) D with g | g
  · exact Or.inr ⟨g, e.trans (Nat.mod_eq_of_lt g)⟩
  · have g' : n % D + 1 = D := Nat.le_antisymm h g
    refine Or.inl ⟨g', ?_⟩
    rw [e, g', Nat.mod_self]

/-- The shifted symbol of a cell before the slot n modulo D. -/
private noncomputable def res (c u D : Nat) (x : Cell) (n : Nat) : Nat := ((lapIter (u + n % D) Parity.blank x).val + c) % 4

private theorem res_period (c u D : Nat) (x : Cell) (n : Nat) : res c u D x (n+D) = res c u D x n := by
  unfold res
  rw [Nat.add_mod_right]

/-- The update of a cell whose symbols at the two ends agree, including the join. -/
private theorem res_step (c u D : Nat) (hD : 0 < D) (x : Cell)
    (hx : lapIter (u+D) Parity.blank x = lapIter u Parity.blank x) (n : Nat) :
    res c u D x (n+1) = (res c u D x n + vis u (n % D) x) % 4 := by
  have key : (lapIter (u + (n+1) % D) Parity.blank x).val =
      ((lapIter (u + n % D) Parity.blank x).val + vis u (n % D) x) % 4 := by
    have st := congrArg Fin.val (symbol_step u (n % D) x)
    rw [val_step] at st
    rw [← st]
    rcases mod_succ D n hD with ⟨e, e'⟩ | ⟨_, e'⟩
    · rw [e', e]
      exact congrArg Fin.val hx.symm
    · rw [e']
  unfold res
  omega

/-- An omission is not isolated, in offsets modulo D. -/
private theorem slot_omission (u D : Nat) (hu : u % 2 = 1) (hv : (u+D) % 2 = 1) (hD : 0 < D)
    (h : BlankReturnDataEq u (u+D)) (i : Int) (n : Nat)
    (hm : ind u ((n+1) % D) ⟨(i,0),Side.north⟩ = 0) :
    ind u (n % D) ⟨(i,0),Side.north⟩ = 0 ∨ ind u ((n+2) % D) ⟨(i,0),Side.north⟩ = 0 := by
  have h1 := mod_succ D n hD
  have h2 : ((n+1) % D + 1 = D ∧ (n+2) % D = 0) ∨ ((n+1) % D + 1 < D ∧ (n+2) % D = (n+1) % D + 1) :=
    mod_succ D (n+1) hD
  have key := no_isolated_row_north_omission u (u+D) hu hv (by omega) h i (u + (n+1) % D) (by omega) (by omega)
    ((ind_zero_iff u _ _).mp hm)
  have e1 : (if u + (n+1) % D = u then u + D - 1 else u + (n+1) % D - 1) = u + n % D := by split <;> omega
  have e2 : (if u + (n+1) % D + 1 = u + D then u else u + (n+1) % D + 1) = u + (n+2) % D := by split <;> omega
  rw [e1, e2] at key
  exact key.imp (ind_zero_iff u _ _).mpr (ind_zero_iff u _ _).mpr

/-- Off the return mask the symbol at v is that at u. -/
private theorem symbol_eq (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int)
    (hi : ¬ returnMask u v (i,0)) : lapIter v Parity.blank (i,0) = lapIter u Parity.blank (i,0) := by
  rw [field_eq_toggle u v hu hv h]
  exact toggleOn_of_not _ hi

private theorem symbols_eq (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) :
    lapIter v Parity.blank (0,0) = lapIter u Parity.blank (0,0) ∧
    lapIter v Parity.blank (-1,0) = lapIter u Parity.blank (-1,0) ∧
    lapIter v Parity.blank (1,0) = lapIter u Parity.blank (1,0) :=
  ⟨symbol_eq u v hu hv h 0 fun hx => (mask_ne u v hu hv h 0 hx).1 rfl,
   symbol_eq u v hu hv h (-1) fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl,
   symbol_eq u v hu hv h 1 fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl⟩

/-- Over one period, sums of values at offsets modulo D are the weights and the tallies of the window. -/
private theorem sum_ind (u D : Nat) (q : LatticeHalfEdge) :
    ∀ n, n ≤ D → sum (fun k => ind u (k % D) q) n = indSum u q n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have e := ih (by omega)
    show sum _ n + ind u (n % D) q = indSum u q n + ind u n q
    rw [e, Nat.mod_eq_of_lt (by omega)]

private theorem sum_slots (u D : Nat) (P R : Nat → Prop) :
    ∀ n, n ≤ D → sum (fun k => slot u (k % D) P + slot u (k % D) R) n = lapTally u P n + lapTally u R n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have e := ih (by omega)
    simp only [sum_succ, tally_succ]
    rw [e, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## The two inequalities -/

/-- **Marks and north uses.** For two odd returns with equal data, at any separation D = v - u and at every column i, the
weight of the north side of (i, 0) plus the number of single visits to (-1, 0) in the block `left` and to (1, 0) in the block
`right` is at most D. -/
theorem north_plus_singles_le (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) :
    edgeWeight u v ⟨(i,0),Side.north⟩ +
      lapTally u (blockSingle (-1,0) .left) (v-u) +
      lapTally u (blockSingle (1,0) .right) (v-u) ≤ v-u := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt huv)
  have hD : 0 < D := by omega
  obtain ⟨fO, fX, fY⟩ := symbols_eq u (u+D) hu hv h
  rw [edgeWeight_eq u (u+D) (Nat.le_of_lt huv), Nat.add_sub_cancel_left]
  have om := slot_omission u D hu hv hD h i
  have W : Frame (res 0 u D (0,0)) (res 0 u D (-1,0)) (fun n => vis u (n % D) (0,0)) (fun n => vis u (n % D) (-1,0))
      (fun n => ind u (n % D) ⟨(0,0),Side.west⟩) (fun n => ind u (n % D) ⟨(i,0),Side.north⟩)
      (fun n => slot u (n % D) (blockSingle (-1,0) .left)) :=
    ⟨fun n => (west_lap u (n % D) i).1, res_step 0 u D hD _ fO, res_step 0 u D hD _ fX, om⟩
  have E : Frame (res 2 u D (0,0)) (res 2 u D (1,0)) (fun n => vis u (n % D) (0,0)) (fun n => vis u (n % D) (1,0))
      (fun n => ind u (n % D) ⟨(0,0),Side.east⟩) (fun n => ind u (n % D) ⟨(i,0),Side.north⟩)
      (fun n => slot u (n % D) (blockSingle (1,0) .right)) :=
    ⟨fun n => (east_lap u (n % D) i).1, res_step 2 u D hD _ fO, res_step 2 u D hD _ fY, om⟩
  have ch := slot_charge W E (fun n => by unfold res; omega) (fun n => marks_exclusive u (n % D))
  have pN : ∀ n, ind u ((n+D) % D) ⟨(i,0),Side.north⟩ = ind u (n % D) ⟨(i,0),Side.north⟩ :=
    fun n => by rw [Nat.add_mod_right]
  have pX := fun r => exc_period r D (res_period 0 u D (-1,0))
    (g := fun n => ind u (n % D) ⟨(i,0),Side.north⟩) pN
    (h := fun n => slot u (n % D) (blockSingle (-1,0) .left)) (fun n => by simp only [Nat.add_mod_right])
  have pY := fun r => exc_period r D (res_period 2 u D (1,0))
    (g := fun n => ind u (n % D) ⟨(i,0),Side.north⟩) pN
    (h := fun n => slot u (n % D) (blockSingle (1,0) .right)) (fun n => by simp only [Nat.add_mod_right])
  have b := period_bound D
    (fun n => slot u (n % D) (blockSingle (-1,0) .left) + slot u (n % D) (blockSingle (1,0) .right))
    (fun n => ind u (n % D) ⟨(i,0),Side.north⟩)
    (fun n => exc 0 (res 0 u D (-1,0)) (fun n => ind u (n % D) ⟨(i,0),Side.north⟩)
        (fun n => slot u (n % D) (blockSingle (-1,0) .left)) n +
      exc 0 (res 2 u D (1,0)) (fun n => ind u (n % D) ⟨(i,0),Side.north⟩)
        (fun n => slot u (n % D) (blockSingle (1,0) .right)) n)
    (fun n => exc 1 (res 0 u D (-1,0)) (fun n => ind u (n % D) ⟨(i,0),Side.north⟩)
        (fun n => slot u (n % D) (blockSingle (-1,0) .left)) n +
      exc 1 (res 2 u D (1,0)) (fun n => ind u (n % D) ⟨(i,0),Side.north⟩)
        (fun n => slot u (n % D) (blockSingle (1,0) .right)) n)
    (fun n => by simp only [Nat.add_mod_right]) (fun n => by simp only [Nat.add_mod_right])
    (fun n => congr (congrArg _ (pX 0 n)) (pY 0 n)) (fun n => congr (congrArg _ (pX 1 n)) (pY 1 n)) ch
  rw [sum_ind u D _ D (Nat.le_refl D), sum_slots u D _ _ D (Nat.le_refl D)] at b
  omega

/-- **The general omission inequality.** For two odd returns with equal data, at any separation and at every column i, the
weight of the north side of (i, 0) plus the south weights of (-1, 0) and (1, 0) is at most v - u plus the outward weights of
these two cells. -/
theorem general_omission_inequality (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) :
    edgeWeight u v ⟨(i,0),Side.north⟩ +
      edgeWeight u v ⟨(-1,0),Side.south⟩ +
      edgeWeight u v ⟨(1,0),Side.south⟩ ≤
    (v-u) + edgeWeight u v ⟨(-1,0),Side.west⟩ +
      edgeWeight u v ⟨(1,0),Side.east⟩ := by
  obtain ⟨-, fX, fY⟩ := symbols_eq u v hu hv h
  have m := north_plus_singles_le u v hu hv huv h i
  have cX := (west_neighbour_counts u v (Nat.le_of_lt huv) fX).2
  have cY := (east_neighbour_counts u v (Nat.le_of_lt huv) fY).2
  have sX := blockVisit_tally_split u (v-u) (-1,0) .left
  have sY := blockVisit_tally_split u (v-u) (1,0) .right
  omega

end TurmiteLean.Highways.PlateauFourteenLap
