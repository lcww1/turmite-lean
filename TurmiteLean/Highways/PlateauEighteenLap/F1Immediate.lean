import TurmiteLean.Highways.PlateauEighteenLap.F1OuterSplit

/-!
# The immediate return at R and S at the offset 2

**General helpers.** `immediate_closed_ports` holds for every configuration T with the eight listed tile pairings. No walk, lap or
return is assumed. The lemmas on sequences are arithmetic: they assume the listed relations on functions of the index and mention
no stage. For u and v = u + 18 with equal return data, `total_le_one` bounds the total at a cell by one when the cell has no visit
from the chosen block in the window.

**Conditional scope of the F1 results.** The premises are those of `F1OuterSplit`: odd returns `u` and `v` = u + 18 of the actual
blank history with equal return data, `ZeroOut18`, w = 4, q = 4, the exceptional offset E = 0, no visit to V at E, some double visit
to J in [u, v), and u at the offset 5. The conclusions are necessary conditions on such a hypothetical pair, for both physical
orientations b. An immediate return is the pair of tile pairings `F1Immediate18` and nothing else. It is neither shown to occur nor
excluded for the long schedule of B. No schedule of B is excluded as a whole, and no periodicity is assumed. No stage is evaluated.

**Notation.** As in `F1OuterSplit`. The cells of row two are U₂, V₂, J₂, S₂ above U, V, J, S. B is the link V₂-J₂. The index i is
the lap u + i, so the offsets 16, 17, 0, 1, 2, 3, 4 are the indices 11 to 17.

**F1 results.**
* `f1_immediate_profile` shows that an immediate return implies that T has north weight at most 1, S has one visit, and S₂ has no south use.
* `f1_no_short_immediate`: the schedule 2, 3 of B has no immediate return.
* `f1_long_immediate` assumes both the schedule 16, 17, 2, 3 and an immediate return. J₂ has singles at 16, 17 and 3,
  a double at 2, and no other visits. Its only outward use is at 2.
* `f1_short_small_double`: for the schedule 2, 3 and T of north weight at most 1, S has a double visit at the offset 2.
* `f1_immediate_word`: an immediate return forces the long schedule, and S₂ has one visit, at the offset 2, through north.

**Argument.** Assume an immediate return. With V₂ and J₂ both in K' at the offset 2, the arcs of P, J, V, V₂, J₂, J, S, R would be closed and contain a used
side but not the south side of O. Without south uses, S₂ cannot use its inward side at 16, 17 and 2. For the short schedule J₂ uses
its outward side at 16 and 17, and the obstructions at 2 and 3 force the third use. For the long schedule V₂ is in K' at 2, so J₂ is
in K there, and its residues are determined from u to v.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-- The immediate return: at the offset 2, R pairs its inward side with north and S pairs its inward side with south. -/
def F1Immediate18 (u p : Nat) (b : Rotor) : Prop :=
  let T := tiling (lapIter (lap18 u p 2) Parity.blank)
  let i := (pairSide b).opposite
  (T (cellR18 b)).mate i = Side.north ∧ (T (cellS18 b)).mate i = Side.south

/-- J₂ uses its outward side only at the offset 2, with a double visit there and single visits at 16, 17 and 3. -/
def F1JTwoReturn18 (u p : Nat) (b : Rotor) : Prop :=
  let j := above18 (cellJ18 b)
  F1Side18 u p j (pairSide b) [2] ∧
  ∀ k, k < 18 →
    visitCount (lapIter (lap18 u p k) Parity.blank) j =
      if k = 2 then 2 else if k ∈ [16,17,3] then 1 else 0

/-- The 16 sides on P, J, V, V₂, J₂, J, S, R in cyclic order, two for each arc. Two of the arcs lie in J. -/
def immediatePorts18 (b : Rotor) : List LatticeHalfEdge :=
  let m := pairSide b
  let P := cellP18 b
  let V := cellV18 b
  let J := cellJ18 b
  let R := cellR18 b
  let S := cellS18 b
  [⟨P,m⟩, ⟨P,Side.north⟩,
   ⟨J,Side.south⟩, ⟨J,m.opposite⟩,
   ⟨V,m⟩, ⟨V,Side.north⟩,
   ⟨above18 V,Side.south⟩, ⟨above18 V,m⟩,
   ⟨above18 J,m.opposite⟩, ⟨above18 J,Side.south⟩,
   ⟨J,Side.north⟩, ⟨J,m⟩,
   ⟨S,m.opposite⟩, ⟨S,Side.south⟩,
   ⟨R,Side.north⟩, ⟨R,m.opposite⟩]

/-! ## The closed component, for an arbitrary configuration -/

private theorem arc_in (T : Configuration) (ports : List LatticeHalfEdge) (c : Cell) (s s' : Side)
    (h : (T c).mate s = s') (h1 : ⟨c,s⟩ ∈ ports) (h2 : ⟨c,s'⟩ ∈ ports) :
    T.internal ⟨c,s⟩ ∈ ports ∧ T.internal ⟨c,s'⟩ ∈ ports := by
  have e1 : T.internal ⟨c,s⟩ = ⟨c,s'⟩ := congrArg (HalfEdge.mk c) h
  have e2 : T.internal ⟨c,s'⟩ = ⟨c,s⟩ := by rw [← e1, Configuration.internal_involutive]
  rw [e1, e2]
  exact ⟨h2, h1⟩

/-- **The closed list.** With the eight tile pairings the outward side of P and the south side of O lie on different curves. -/
theorem immediate_closed_ports (T : Configuration) (b : Rotor)
    (hP : (T (cellP18 b)).mate (pairSide b) = Side.north)
    (hJS : (T (cellJ18 b)).mate Side.south = (pairSide b).opposite)
    (hV : (T (cellV18 b)).mate (pairSide b) = Side.north)
    (hV2 : (T (above18 (cellV18 b))).mate Side.south = pairSide b)
    (hJ2 : (T (above18 (cellJ18 b))).mate Side.south = (pairSide b).opposite)
    (hJN : (T (cellJ18 b)).mate (pairSide b) = Side.north)
    (hS : (T (cellS18 b)).mate (pairSide b).opposite = Side.south)
    (hR : (T (cellR18 b)).mate (pairSide b).opposite = Side.north) :
    ¬ T.CurveConnected axisEdge ⟨cellP18 b,pairSide b⟩ := by
  let ports := immediatePorts18 b
  have cr : ∀ r, r ∈ ports → cross r ∈ ports := by cases b <;> decide
  have mem : (⟨cellP18 b,pairSide b⟩ : LatticeHalfEdge) ∈ ports := by cases b <;> decide
  have out : axisEdge ∉ ports := by cases b <;> decide
  have int : ∀ r, r ∈ ports → T.internal r ∈ ports := by
    have a1 := arc_in T ports _ _ _ hP (by cases b <;> decide) (by cases b <;> decide)
    have a2 := arc_in T ports _ _ _ hJS (by cases b <;> decide) (by cases b <;> decide)
    have a3 := arc_in T ports _ _ _ hV (by cases b <;> decide) (by cases b <;> decide)
    have a4 := arc_in T ports _ _ _ hV2 (by cases b <;> decide) (by cases b <;> decide)
    have a5 := arc_in T ports _ _ _ hJ2 (by cases b <;> decide) (by cases b <;> decide)
    have a6 := arc_in T ports _ _ _ hJN (by cases b <;> decide) (by cases b <;> decide)
    have a7 := arc_in T ports _ _ _ hS (by cases b <;> decide) (by cases b <;> decide)
    have a8 := arc_in T ports _ _ _ hR (by cases b <;> decide) (by cases b <;> decide)
    intro r hr
    simp only [ports, immediatePorts18, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a1.1
    · exact a1.2
    · exact a2.1
    · exact a2.2
    · exact a3.1
    · exact a3.2
    · exact a4.1
    · exact a4.2
    · exact a5.2
    · exact a5.1
    · exact a6.2
    · exact a6.1
    · exact a7.1
    · exact a7.2
    · exact a8.2
    · exact a8.1
  exact fun g => out ((closed_ports_iff T (· ∈ ports) cr int _ _ g).mpr mem)

/-! ## Sequences: arithmetic only -/

private theorem term_le (f : Nat → Nat) (n i : Nat) (hi : i < n) : f i ≤ slotSum f n := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    show f i ≤ slotSum f n + f n
    by_cases e : i = n
    · rw [e]; exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- If the sum is 1 and the term at j is 1, the other terms are 0. -/
private theorem others_zero (f : Nat → Nat) (n j : Nat) (h : slotSum f n = 1) (hj : j < n) (h1 : f j = 1) :
    ∀ i, i < n → i ≠ j → f i = 0 := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro i hi ne
    have h' : slotSum f n + f n = 1 := h
    by_cases e : j = n
    · subst e
      have := term_le f j i (by omega)
      omega
    · have := term_le f n j (by omega)
      by_cases e' : i = n
      · subst e'; omega
      · exact ih (by omega) (by omega) i (by omega) ne

/-- **Visits from the other block only.** From a start in the block b nothing happens. From the other block the residue grows by
the visits until the block b is reached, and then stays. -/
private theorem other_only {a f : Nat → Nat} (lt : ∀ i, a i < 4) (le : ∀ i, f i ≤ 2)
    (st : ∀ i, a (i+1) = (a i + f i) % 4) (n : Nat) (quiet : ∀ i, i < n → a i < 2 → f i = 0) :
    ∀ k, k ≤ n → (a 0 < 2 ∧ a k = a 0 ∧ slotSum f k = 0) ∨ (2 ≤ a 0 ∧ (a k < 2 ∨ a k = a 0 + slotSum f k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have z : slotSum f 0 = 0 := rfl
    omega
  | succ k ih =>
    intro hk
    have e : slotSum f (k+1) = slotSum f k + f k := rfl
    have := ih (by omega)
    have := quiet k (by omega)
    have := st k
    have := lt k
    have := le k
    omega

/-- **Single visits from the block b only.** Up to the index n the residue grows by the visits and does not pass 2. -/
private theorem same_only {a f : Nat → Nat} (lt : ∀ i, a i < 4) (st : ∀ i, a (i+1) = (a i + f i) % 4) (n : Nat)
    (quiet : ∀ i, i < n → (2 ≤ a i → f i = 0) ∧ f i ≤ 1) :
    ∀ k, k ≤ n → a k = a 0 + slotSum f k ∧ (slotSum f k = 0 ∨ a k ≤ 2) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨rfl, Or.inl rfl⟩
  | succ k ih =>
    intro hk
    have e : slotSum f (k+1) = slotSum f k + f k := rfl
    have := ih (by omega)
    have := quiet k (by omega)
    have := st k
    have := lt k
    omega

/-- A south use without m is a single visit from the block b. -/
private theorem step_south {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (h1 : s = 1) (h2 : m = 0) : a < 2 ∧ n = 0 ∧ z = 1 ∧ a' = a + 1 := by
  unfold CellLap18 at h; omega

/-- A use of m without a south use is a single visit from the block b. -/
private theorem step_north {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (h1 : s = 0) (h2 : m = 1) : a < 2 ∧ a' = a + 1 := by
  unfold CellLap18 at h; omega

/-- A use of z without a south use is a single visit from the other block. -/
private theorem step_inward {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (h1 : s = 0) (h2 : z = 1) : 2 ≤ a ∧ n = 1 ∧ a' = (a + 1) % 4 := by
  unfold CellLap18 at h; omega

/-- Without a south and a horizontal use there is no visit. -/
private theorem step_silent {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (h1 : s = 0) (h2 : m = 0) (h3 : z = 0) : n = 0 ∧ a' = a := by
  unfold CellLap18 at h; omega

/-- Without a south use there is at most one unit. -/
private theorem step_single {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (h1 : s = 0) : a' = (a + n) % 4 ∧ n ≤ 1 := by
  unfold CellLap18 at h; omega

/-- A lap with south and m used is double from the block b, and without z it is single from the other block. -/
private theorem step_both {a n s m z a' : Nat} (h : CellLap18 a n s m z) (st : a' = (a + (n + s)) % 4)
    (h1 : s = 1) (h2 : m = 1) : a < 4 ∧ n ≤ 1 ∧ a' = (a + (n + 1)) % 4 ∧ (a < 2 → n = 1 ∧ z = 1) ∧ (2 ≤ a → z = n) := by
  unfold CellLap18 at h; omega

private theorem even_low {a : Nat} (h : a < 2) (e : a % 2 = 0) : a = 0 := by omega

private theorem silent_back {a a' a'' : Nat} (h : a' = a) (st : a'' = (a' + (0 + 0)) % 4) (z : a'' = 0) (l : a' < 4) : a = 0 := by
  omega

/-- Two laps with south and m used, without a double visit from an odd residue, lead to the residue 0 either by two double or by two
single visits. -/
private theorem two_both {a n z a' n' z' : Nat} (h : a < 4 ∧ n ≤ 1 ∧ a' = (a + (n + 1)) % 4 ∧ (a < 2 → n = 1 ∧ z = 1) ∧ (2 ≤ a → z = n))
    (h' : a' < 4 ∧ n' ≤ 1 ∧ 0 = (a' + (n' + 1)) % 4 ∧ (a' < 2 → n' = 1 ∧ z' = 1) ∧ (2 ≤ a' → z' = n'))
    (e : n = 1 → a % 2 = 0) (e' : n' = 1 → a' % 2 = 0) :
    (z = 1 ∧ z' = 1) ∨ (a = 2 ∧ n = 0 ∧ n' = 0 ∧ z = 0 ∧ z' = 0) := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;> omega

section words
variable {aV nV sV B A aJ nJ sJ out aS nS sS oS : Nat → Nat}

/-- **No triple.** Without south uses, S₂ does not use its inward side at 11, 12 and 15 if it is silent at 14. -/
private theorem no_triple (LS : ∀ i, CellLap18 (aS i) (nS i) (sS i) (oS i) (out i))
    (SS : ∀ i, aS (i+1) = (aS i + (nS i + sS i)) % 4) (s0 : ∀ i, i < 18 → sS i = 0) (n14 : nS 14 = 0) :
    ¬ (out 11 = 1 ∧ out 12 = 1 ∧ out 15 = 1) := by
  rintro ⟨o11, o12, o15⟩
  have h11 := step_inward (LS 11) (SS 11) (s0 11 (by decide)) o11
  have h12 := step_inward (LS 12) (SS 12) (s0 12 (by decide)) o12
  have h13 := step_single (LS 13) (SS 13) (s0 13 (by decide))
  have h15 := step_inward (LS 15) (SS 15) (s0 15 (by decide)) o15
  have a15 : aS 15 = _ := SS 14
  rw [n14, s0 14 (by decide)] at a15
  have l := (LS 11).1
  clear LS SS s0
  simp only [Nat.reduceAdd] at h11 h12 h13 h15 a15
  omega

/-- **The short word.** The uses of the schedule 2, 3 of B contradict the two corners at 15 and 16 and the missing triple. -/
private theorem short_word (LV : ∀ i, CellLap18 (aV i) (nV i) (sV i) (B i) (A i))
    (SV : ∀ i, aV (i+1) = (aV i + (nV i + sV i)) % 4)
    (LJ : ∀ i, CellLap18 (aJ i) (nJ i) (sJ i) (B i) (out i)) (SJ : ∀ i, aJ (i+1) = (aJ i + (nJ i + sJ i)) % 4)
    (sV15 : sV 15 = 1) (j11 : sJ 11 = 1) (j12 : sJ 12 = 1) (j13 : sJ 13 = 0) (j14 : sJ 14 = 0) (j15 : sJ 15 = 1)
    (o13 : out 13 = 0) (n14 : nJ 14 = 0) (b11 : B 11 = 0) (b12 : B 12 = 0) (b13 : B 13 = 0) (b15 : B 15 = 1)
    (corner : ¬ (2 ≤ aV 15 ∧ 2 ≤ aJ 15)) (corner' : ¬ (2 ≤ aV 16 ∧ 2 ≤ aJ 16))
    (triple : ¬ (out 11 = 1 ∧ out 12 = 1 ∧ out 15 = 1)) : False := by
  have h11 := step_south (LJ 11) (SJ 11) j11 b11
  have h12 := step_south (LJ 12) (SJ 12) j12 b12
  have h13 := step_silent (LJ 13) (SJ 13) j13 b13 o13
  have h15 := step_both (LJ 15) (SJ 15) j15 b15
  have v15 := step_both (LV 15) (SV 15) sV15 b15
  have a15 : aJ 15 = _ := SJ 14
  rw [n14, j14] at a15
  clear LV SV LJ SJ
  simp only [Nat.reduceAdd] at h11 h12 h13 h15 v15 a15
  have r15 : aJ 15 = 2 := by omega
  have hV : aV 15 < 2 := by omega
  have hV' : 2 ≤ aV 16 := by omega
  have hJ : aJ 16 < 2 := by omega
  have o15 : out 15 = 1 := by omega
  exact triple ⟨h11.2.2.1, h12.2.2.1, o15⟩

/-- **The long word.** The uses of the schedule 16, 17, 2, 3 of B with the corner at 15 and the missing triple determine all visits
to J₂ and its outward uses. -/
private theorem long_word (LV : ∀ i, CellLap18 (aV i) (nV i) (sV i) (B i) (A i))
    (SV : ∀ i, aV (i+1) = (aV i + (nV i + sV i)) % 4)
    (LJ : ∀ i, CellLap18 (aJ i) (nJ i) (sJ i) (B i) (out i)) (SJ : ∀ i, aJ (i+1) = (aJ i + (nJ i + sJ i)) % 4)
    (even : ∀ i, nJ i + sJ i = 2 → aJ i % 2 = 0) (ends : aJ 0 < 2 ↔ aJ 18 < 2)
    (v11 : sV 11 = 0) (v12 : sV 12 = 0) (v13 : sV 13 = 0) (v14 : sV 14 = 0) (A13 : A 13 = 0) (m14 : nV 14 = 0)
    (sJ' : ∀ i, i < 18 → sJ i = if i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 16 then 1 else 0)
    (B' : ∀ i, i < 18 → B i = if i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 16 then 1 else 0)
    (o13 : out 13 = 0) (n14 : nJ 14 = 0) (n17 : nJ 17 = 0)
    (corner : ¬ (2 ≤ aV 15 ∧ 2 ≤ aJ 15)) (triple : ¬ (out 11 = 1 ∧ out 12 = 1 ∧ out 15 = 1)) :
    ∀ i, i < 18 → out i = (if i = 15 then 1 else 0) ∧
      nJ i + sJ i = (if i = 15 then 2 else if i = 11 ∨ i = 12 ∨ i = 16 then 1 else 0) := by
  have b11 : B 11 = 1 := B' 11 (by decide)
  have b12 : B 12 = 1 := B' 12 (by decide)
  have b13 : B 13 = 0 := B' 13 (by decide)
  have b15 : B 15 = 1 := B' 15 (by decide)
  have b16 : B 16 = 1 := B' 16 (by decide)
  have j11 : sJ 11 = 1 := sJ' 11 (by decide)
  have j12 : sJ 12 = 1 := sJ' 12 (by decide)
  have j13 : sJ 13 = 0 := sJ' 13 (by decide)
  have j14 : sJ 14 = 0 := sJ' 14 (by decide)
  have j15 : sJ 15 = 1 := sJ' 15 (by decide)
  have j16 : sJ 16 = 1 := sJ' 16 (by decide)
  have j17 : sJ 17 = 0 := sJ' 17 (by decide)
  -- V₂ is in the other block at 15, so J₂ is not
  have hV : 2 ≤ aV 15 := by
    have h11 := step_north (LV 11) (SV 11) v11 b11
    have h12 := step_north (LV 12) (SV 12) v12 b12
    have h13 := step_silent (LV 13) (SV 13) v13 b13 A13
    have a15 : aV 15 = _ := SV 14
    rw [m14, v14] at a15
    clear LV SV LJ SJ sJ' B' even
    simp only [Nat.reduceAdd] at h11 h12 h13 a15
    omega
  have before := other_only (a := aJ) (f := fun i => nJ i + sJ i) (fun i => (LJ i).1)
    (fun i => Nat.add_le_add (LJ i).2.1 (LJ i).2.2.1) SJ 11 (fun i hi g => by
      have l := LJ i
      have s : sJ i = 0 := (sJ' i (by omega)).trans (ite_eq_right (by omega))
      have b : B i = 0 := (B' i (by omega)).trans (ite_eq_right (by omega))
      show nJ i + sJ i = 0
      unfold CellLap18 at l
      omega) 11 (Nat.le_refl _)
  have mid : aJ 11 = 2 ∧ nJ 11 = 0 ∧ nJ 12 = 0 ∧ out 11 = 0 ∧ out 12 = 0 ∧ nJ 13 = 0 ∧ nJ 15 = 1 ∧ out 15 = 1 ∧ aJ 16 = 2 := by
    have h11 := step_both (LJ 11) (SJ 11) j11 b11
    have h12 := step_both (LJ 12) (SJ 12) j12 b12
    have h13 := step_silent (LJ 13) (SJ 13) j13 b13 o13
    have h15 := step_both (LJ 15) (SJ 15) j15 b15
    have a15 : aJ 15 = _ := SJ 14
    rw [n14, j14] at a15
    have e11 := even 11
    have e12 := even 12
    have e15 := even 15
    have l14 := (LJ 14).1
    rw [j11] at e11
    rw [j12] at e12
    rw [j15] at e15
    clear LV SV LJ SJ sJ' B' even before ends
    simp only [Nat.reduceAdd] at h11 h12 h13 h15 a15
    have r15 : aJ 15 < 2 := Nat.lt_of_not_le fun g => corner ⟨hV, g⟩
    obtain ⟨d15, q15⟩ := h15.2.2.2.1 r15
    have z15 : aJ 15 = 0 := even_low r15 (e15 (by rw [d15]))
    have z16 : aJ 16 = 2 := by rw [h15.2.2.1, z15, d15]
    have z13 : aJ 13 = 0 := silent_back h13.2 a15 z15 l14
    rw [z13] at h12
    rcases two_both h11 h12 (fun g => e11 (by rw [g])) (fun g => e12 (by rw [g])) with g | g
    · exact absurd ⟨g.1, g.2, q15⟩ triple
    · exact ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2, h13.1, d15, q15, z16⟩
  obtain ⟨r11, m11, m12, o11, o12, m13, m15, o15, r16⟩ := mid
  have z : slotSum (fun i => nJ i + sJ i) 11 = 0 ∧ 2 ≤ aJ 0 := by omega
  have late : nJ 16 = 0 ∧ out 16 = 0 := by
    have h16 := step_both (LJ 16) (SJ 16) j16 b16
    have a18 : aJ 18 = _ := SJ 17
    rw [n17, j17] at a18
    clear LV SV LJ SJ sJ' B' even before
    simp only [Nat.reduceAdd] at h16 a18
    omega
  -- without a visit there is no outward use
  have quiet : ∀ i, nJ i = 0 → sJ i = 0 → out i = 0 := fun i h1 h2 => by
    have l := LJ i
    unfold CellLap18 at l
    omega
  intro i hi
  by_cases h11 : i < 11
  · have t : nJ i + sJ i ≤ _ := term_le (fun i => nJ i + sJ i) 11 i h11
    rw [z.1] at t
    have q := quiet i (by omega) (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨q, Nat.le_zero.mp t⟩
  · rcases (show i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨o11, by rw [m11, j11]; rfl⟩
    · exact ⟨o12, by rw [m12, j12]; rfl⟩
    · exact ⟨o13, by rw [m13, j13]; rfl⟩
    · exact ⟨quiet 14 n14 j14, by rw [n14, j14]; rfl⟩
    · exact ⟨o15, by rw [m15, j15]; rfl⟩
    · exact ⟨late.2, by rw [late.1, j16]; rfl⟩
    · exact ⟨quiet 17 n17 j17, by rw [n17, j17]; rfl⟩

/-- **The word of S₂.** Without south uses, and with an inward use only at 15, the only visit is at 15. -/
private theorem upper_word (LS : ∀ i, CellLap18 (aS i) (nS i) (sS i) (oS i) (out i))
    (SS : ∀ i, aS (i+1) = (aS i + (nS i + sS i)) % 4) (ends : aS 0 < 2 ↔ aS 18 < 2) (s0 : ∀ i, i < 18 → sS i = 0)
    (o : ∀ i, i < 18 → out i = if i = 15 then 1 else 0) (n17 : nS 17 = 0) :
    ∀ i, i < 18 → nS i = if i = 15 then 1 else 0 := by
  have early := same_only (a := aS) (f := fun i => nS i + sS i) (fun i => (LS i).1) SS 15 (fun i hi => by
    have l := LS i
    have s := s0 i (by omega)
    have e : out i = 0 := (o i (by omega)).trans (ite_eq_right (by omega))
    show (2 ≤ aS i → nS i + sS i = 0) ∧ nS i + sS i ≤ 1
    unfold CellLap18 at l
    omega) 15 (Nat.le_refl _)
  have o15 : out 15 = 1 := o 15 (by decide)
  have o16 : out 16 = 0 := o 16 (by decide)
  have s15 := s0 15 (by decide)
  have s16 := s0 16 (by decide)
  have s17 := s0 17 (by decide)
  have h15 := step_inward (LS 15) (SS 15) s15 o15
  have h16 := step_single (LS 16) (SS 16) s16
  have l16 := LS 16
  have a18 : aS 18 = _ := SS 17
  rw [n17, s17] at a18
  have key : slotSum (fun i => nS i + sS i) 15 = 0 ∧ nS 15 = 1 ∧ nS 16 = 0 := by
    have l := (LS 15).1
    clear LS SS s0 o
    simp only [Nat.reduceAdd] at h15 h16 a18
    have h15' : aS 15 = 2 := by omega
    have r16 : aS 16 = 3 := by omega
    unfold CellLap18 at l16
    omega
  intro i hi
  by_cases h : i < 15
  · have t : nS i + sS i ≤ _ := term_le (fun i => nS i + sS i) 15 i h
    rw [key.1] at t
    rw [ite_eq_right (by omega)]
    omega
  · rcases (show i = 15 ∨ i = 16 ∨ i = 17 by omega) with rfl | rfl | rfl
    · exact key.2.1
    · exact key.2.2
    · exact n17

end words

/-! ## A cell visited only from one block -/

/-- The blocks at u and v are equal. -/
private theorem return_block {u v : Nat} (h18 : v = u + 18) (h : BlankReturnDataEq u v) (b : Rotor) (x : Cell) :
    relRes18 b x u < 2 ↔ relRes18 b x (u+18) < 2 := by
  rw [← relRes18_same, ← relRes18_same, ← h18, h.2.1 x]

/-- **At most one visit.** Under equal return data, a cell with no visit from the block b in [u, v) has at most one visit there. -/
theorem total_le_one {u v : Nat} (h18 : v = u + 18) (h : BlankReturnDataEq u v) (b : Rotor) (x : Cell)
    (quiet : ∀ i, i < 18 → relRes18 b x (u+i) < 2 → ind (u+i) 0 ⟨x,Side.north⟩ + ind (u+i) 0 ⟨x,Side.south⟩ = 0) :
    visitTotal u v x ≤ 1 := by
  have k := other_only (a := fun i => relRes18 b x (u+i))
    (f := fun i => ind (u+i) 0 ⟨x,Side.north⟩ + ind (u+i) 0 ⟨x,Side.south⟩) (fun i => Nat.mod_lt _ (by decide))
    (fun i => Nat.add_le_add (ind_le_one _ 0 _) (ind_le_one _ 0 _)) (fun i => relRes18_step b x (u+i)) 18 quiet 18 (Nat.le_refl _)
  have ends := return_block h18 h b x
  have l : relRes18 b x (u+18) < 4 := Nat.mod_lt _ (by decide)
  rw [← (weights_balance18 h18 x b).1, edgeWeight_window18 h18, edgeWeight_window18 h18, ← slotSum_add]
  simp only [Nat.add_zero] at k
  omega

/-! ## The premises by indices -/

/-- The uses of a side by offsets and by the laps u + i. -/
private theorem side_at {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) (hcut : lap18 u p 5 = u) {x : Cell} {s : Side}
    {ks : List Nat} (g : F1Side18 u p x s ks) (i : Nat) (hi : i < 18) :
    OnGamma (lapIter (u+i) Parity.blank) ⟨x,s⟩ ↔ (i+5) % 18 ∈ ks := by
  have k := g ((i+5) % 18) (Nat.mod_lt _ (by decide))
  rwa [(cut_at18 hc hcut _).2, show ((i+5) % 18 + 13) % 18 = i by omega] at k

/-- A side used exactly at the lap u + 15 is used exactly at the offset 2. -/
private theorem side_two {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) (hcut : lap18 u p 5 = u) {x : Cell} {s : Side}
    (g : ∀ i, i < 18 → ind (u+i) 0 ⟨x,s⟩ = if i = 15 then 1 else 0) : F1Side18 u p x s [2] := by
  intro k hk
  have e := cut_at18 hc hcut k
  rw [e.2]
  refine (ind_one_iff (u + (k+13) % 18) 0 _).symm.trans ?_
  rw [g _ e.1]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  split <;> omega

/-- A side used at the single offset 2 has the values 1 at u + 15 and 0 elsewhere. -/
private theorem ind_two {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) (hcut : lap18 u p 5 = u) {x : Cell} {s : Side}
    (g : F1Side18 u p x s [2]) (i : Nat) (hi : i < 18) : ind (u+i) 0 ⟨x,s⟩ = if i = 15 then 1 else 0 := by
  have k := side_at hc hcut g i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  split
  · exact ind_used18 (k.mpr (by omega))
  · exact ind_unused18 fun o => by have := k.mp o; omega

private theorem lap_R (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (cellR18 b) t) (ind t 0 ⟨cellR18 b,Side.north⟩) (ind t 0 ⟨cellR18 b,Side.south⟩)
      (ind t 0 ⟨cellR18 b,pairSide b⟩) (ind t 0 ⟨cellR18 b,(pairSide b).opposite⟩) :=
  cell_lap18 t (cellR18 b) b (pairSide b) (pairSide b).opposite
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)

private theorem lap_S (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (cellS18 b) t) (ind t 0 ⟨cellS18 b,Side.north⟩) (ind t 0 ⟨cellS18 b,Side.south⟩)
      (ind t 0 ⟨cellS18 b,(pairSide b).opposite⟩) (ind t 0 ⟨cellS18 b,pairSide b⟩) :=
  cell_lap18 t (cellS18 b) b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)

/-- One lap at V₂, with B as the link of the other block. -/
private theorem lap_Vtwo (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (above18 (cellV18 b)) t) (ind t 0 ⟨above18 (cellV18 b),Side.north⟩)
      (ind t 0 ⟨above18 (cellV18 b),Side.south⟩) (ind t 0 ⟨above18 (cellV18 b),pairSide b⟩)
      (ind t 0 ⟨above18 (cellV18 b),(pairSide b).opposite⟩) :=
  cell_lap18 t (above18 (cellV18 b)) b (pairSide b) (pairSide b).opposite
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)

/-- One lap at J₂, with B as the link of the other block. -/
private theorem lap_Jtwo (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (above18 (cellJ18 b)) t) (ind t 0 ⟨above18 (cellJ18 b),Side.north⟩)
      (ind t 0 ⟨above18 (cellJ18 b),Side.south⟩) (ind t 0 ⟨above18 (cellV18 b),pairSide b⟩)
      (ind t 0 ⟨above18 (cellJ18 b),pairSide b⟩) := by
  have k := cell_lap18 t (above18 (cellJ18 b)) b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨above18 (cellV18 b),pairSide b⟩ = ⟨above18 (cellJ18 b),(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross] at k
  exact k

/-- One lap at S₂, whose inward side is the outward side of J₂. -/
private theorem lap_Stwo (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (above18 (cellS18 b)) t) (ind t 0 ⟨above18 (cellS18 b),Side.north⟩)
      (ind t 0 ⟨above18 (cellS18 b),Side.south⟩) (ind t 0 ⟨above18 (cellS18 b),pairSide b⟩)
      (ind t 0 ⟨above18 (cellJ18 b),pairSide b⟩) := by
  have k := cell_lap18 t (above18 (cellS18 b)) b (pairSide b) (pairSide b).opposite
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨above18 (cellJ18 b),pairSide b⟩ = ⟨above18 (cellS18 b),(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross] at k
  exact k

/-- The south side of the cell above x is the north side of x. -/
private theorem ind_above (t : Nat) (x : Cell) : ind t 0 ⟨above18 x,Side.south⟩ = ind t 0 ⟨x,Side.north⟩ :=
  ind_cross t 0 ⟨x,Side.north⟩

/-- **Row two by indices.** The laps with a reflected loop are silent above row zero. At 13 the inward side of V₂ and the outward
side of J₂ are not used. The south uses of V₂ and J₂ are listed. -/
private theorem row_two_at (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u) :
    ∀ i, i < 18 →
      (i = 14 ∨ i = 17 → ∀ x : Cell, 1 ≤ x.2 → ∀ s, ind (u+i) 0 ⟨x,s⟩ = 0) ∧
      (i = 13 → ind (u+i) 0 ⟨above18 (cellV18 b),(pairSide b).opposite⟩ = 0 ∧
        ind (u+i) 0 ⟨above18 (cellJ18 b),pairSide b⟩ = 0) ∧
      (ind (u+i) 0 ⟨above18 (cellV18 b),Side.south⟩ = if i = 15 ∨ i = 16 then 1 else 0) ∧
      (ind (u+i) 0 ⟨above18 (cellJ18 b),Side.south⟩ = if i = 11 ∨ i = 12 ∨ i = 15 ∨ i = 16 then 1 else 0) := by
  intro i hi
  have hk : (i+5) % 18 < 18 := Nat.mod_lt _ (by decide)
  have e : lap18 u p ((i+5) % 18) = u + i := by
    rw [(cut_at18 hc hcut _).2, show ((i+5) % 18 + 13) % 18 = i by omega]
  obtain ⟨A, -, -, sV, sJ, out⟩ := f1_row_two_pattern_II u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd _ hk
  obtain ⟨-, -, -, -, -, -, act, loops, -⟩ := hl.2 _ hk
  have tab : slots = [2,3,8,9,16,17] := by
    rcases hl.1 with ⟨-, g⟩ | ⟨g, -⟩
    · exact g
    · exact absurd g (by decide)
  rw [tab] at act
  rw [e] at A sV sJ out act loops
  simp only [List.mem_cons, List.not_mem_nil, or_false] at A sV sJ act
  refine ⟨fun g x hx s => ?_, fun g => ⟨?_, ind_unused18 (out (by omega))⟩, ?_, ?_⟩
  · have l : WestLoopAt (u+i) ∨ EastLoopAt (u+i) := by
      have := loops (by omega) fun a => by have := act.mp a; omega
      cases b
      · exact this
      · exact this.symm
    exact ind_unused18 ((visitCount_zero_iff _ _).mp (reflected_loop_above_zero (u+i) l x hx) s)
  · have c : cross ⟨above18 cellU18,pairSide b⟩ = ⟨above18 (cellV18 b),(pairSide b).opposite⟩ := by cases b <;> rfl
    rw [← c, ind_cross]
    exact ind_unused18 fun a => by have := A a; omega
  · split
    · exact ind_used18 (sV.mpr (by omega))
    · exact ind_unused18 fun a => by have := sV.mp a; omega
  · split
    · exact ind_used18 (sJ.mpr (by omega))
    · exact ind_unused18 fun a => by have := sJ.mp a; omega

/-- **The corner at the offset 2.** After an immediate return V₂ and J₂ are not both in the other block there. -/
private theorem corner_two {u p : Nat} {b : Rotor} (hk : F1OuterLinks18 u p b) (hi : F1Immediate18 u p b) :
    ¬ (rotorOf (lapIter (lap18 u p 2) Parity.blank (above18 (cellV18 b))) = otherBlock b ∧
       rotorOf (lapIter (lap18 u p 2) Parity.blank (above18 (cellJ18 b))) = otherBlock b) := by
  rintro ⟨rV, rJ⟩
  obtain ⟨inR, -, tP, tJ, tJ', tV⟩ := hk
  refine immediate_closed_ports _ b tP tJ tV (tiling_mate18 rV (by cases b <;> decide))
    (tiling_mate18 rJ (by cases b <;> decide)) tJ' hi.2 hi.1 ?_
  have c : cross ⟨cellP18 b,pairSide b⟩ = ⟨cellR18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  have g := (inR 2 (by decide)).mpr (by decide)
  rw [← c] at g
  exact (onGamma_cross _ _).mp g

/-! ## The profile after an immediate return -/

/-- **The profile after an immediate return.** T has north weight at most 1, S has exactly one visit, and S₂ has no south use. -/
theorem f1_immediate_profile (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (hi : F1Immediate18 u p b) :
    edgeWeight u v ⟨cellT18 b,Side.north⟩ ≤ 1 ∧
    visitTotal u v (cellS18 b) = 1 ∧
    F1Side18 u p (above18 (cellS18 b)) Side.south [] := by
  obtain ⟨inR, inS, -⟩ := f1_outer_links u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  obtain ⟨-, -, wN, -, split⟩ := f1_outer_split u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  have iR := ind_two hc hcut inR
  have iS := ind_two hc hcut inS
  have i1 := hi.1
  have i2 := hi.2
  rw [show lap18 u p 2 = u + 15 from (cut_at18 hc hcut 2).2] at i1 i2
  have two : ∀ b r : Rotor, r = b ∨ r = otherBlock b := by
    intro b r
    cases b <;> cases r <;> decide
  have rR : 2 ≤ relRes18 b (cellR18 b) (u+15) := (relRes18_other b _ _).mp ((two b _).resolve_left fun e => by
    rw [tiling_mate18 e (s' := Side.south) (by cases b <;> decide)] at i1
    exact absurd i1 (by decide))
  have rS : 2 ≤ relRes18 b (cellS18 b) (u+15) := (relRes18_other b _ _).mp ((two b _).resolve_left fun e => by
    rw [tiling_mate18 e (s' := Side.north) (by cases b <;> decide)] at i2
    exact absurd i2 (by decide))
  -- the north side of R is used only at u + 15
  have n15 : ind (u+15) 0 ⟨cellR18 b,Side.north⟩ = 1 := by
    have l := lap_R b (u+15)
    have e : ind (u+15) 0 ⟨cellR18 b,(pairSide b).opposite⟩ = 1 := iR 15 (by decide)
    exact (l.2.2.2.2 rR).2.symm.trans e
  have off := others_zero (fun i => ind (u+i) 0 ⟨cellR18 b,Side.north⟩) 18 15
    ((edgeWeight_window18 h18 _).symm.trans wN) (by decide) n15
  have small : edgeWeight u v ⟨cellT18 b,Side.north⟩ ≤ 1 := by
    refine (split.resolve_right fun big => ?_).1
    have t := total_le_one h18 h b (cellR18 b) fun i hi r => by
      have ne : i ≠ 15 := fun e => by rw [e] at r; omega
      have a : ind (u+i) 0 ⟨cellR18 b,Side.north⟩ = 0 := off i hi ne
      have z := iR i hi
      rw [ite_eq_right ne, ((lap_R b (u+i)).2.2.2.1 r).1] at z
      rw [a, z]
    have := big.2.2.2.2
    omega
  -- S is visited only from the other block
  have t := total_le_one h18 h b (cellS18 b) fun i hi r => by
    have ne : i ≠ 15 := fun e => by rw [e] at r; omega
    have a : ind (u+i) 0 ⟨cellS18 b,Side.south⟩ = 0 := (ind_above (u+i) (cellR18 b)).trans (off i hi ne)
    have z := iS i hi
    rw [ite_eq_right ne, ((lap_S b (u+i)).2.2.2.1 r).2] at z
    rw [a, z]
  have south : 1 ≤ edgeWeight u v ⟨cellS18 b,Side.south⟩ := by
    rw [edgeWeight_window18 h18]
    have k := term_le (fun i => ind (u+i) 0 ⟨cellS18 b,Side.south⟩) 18 15 (by decide)
    have e : ind (u+15) 0 ⟨cellS18 b,Side.south⟩ = 1 := (ind_above (u+15) (cellR18 b)).trans n15
    exact Nat.le_trans (Nat.le_of_eq e.symm) k
  have bal := (weights_balance18 h18 (cellS18 b) b).1
  have north : edgeWeight u v ⟨cellS18 b,Side.north⟩ = 0 := by omega
  refine ⟨small, by omega, fun k hk => ⟨fun g => ?_, fun g => absurd g (by simp)⟩⟩
  have e := cut_at18 hc hcut k
  rw [e.2] at g
  have o := ind_used18 g
  rw [ind_above] at o
  have m := term_le (fun i => ind (u+i) 0 ⟨cellS18 b,Side.north⟩) 18 _ e.1
  rw [← edgeWeight_window18 h18, north] at m
  have m' : ind (u + (k+13) % 18) 0 ⟨cellS18 b,Side.north⟩ ≤ 0 := m
  omega

/-- After an immediate return S₂ has no south use, by indices. -/
private theorem upper_silent {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) (hcut : lap18 u p 5 = u)
    (none : F1Side18 u p (above18 (cellS18 b)) Side.south []) :
    ∀ i, i < 18 → ind (u+i) 0 ⟨above18 (cellS18 b),Side.south⟩ = 0 := fun i hi =>
  ind_unused18 fun g => absurd ((side_at hc hcut none i hi).mp g) (by simp)

private theorem S_height (b : Rotor) : 1 ≤ (above18 (cellS18 b)).2 := by cases b <;> decide

private theorem J_height (b : Rotor) : 1 ≤ (above18 (cellJ18 b)).2 := by cases b <;> decide

private theorem V_height (b : Rotor) : 1 ≤ (above18 (cellV18 b)).2 := by cases b <;> decide

/-! ## The short schedule -/

/-- **The short schedule excludes the immediate return.** The schedule itself is not excluded. -/
theorem f1_no_short_immediate (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (hB : F1BOffsets18 u p b [2,3]) :
    ¬ F1Immediate18 u p b := by
  intro hi
  have row := row_two_at u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  have s0 := upper_silent hc hcut (f1_immediate_profile u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut hi).2.2
  have corner := corner_two (f1_outer_links u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut) hi
  have corner' := f1_offset_three_obstruction u v hu hv huv h18 h b p hb hc hz hw slots hl hs
  rw [show lap18 u p 2 = u + 15 from (cut_at18 hc hcut 2).2] at corner
  rw [show lap18 u p 3 = u + 16 from (cut_at18 hc hcut 3).2] at corner'
  have B := side_at hc hcut (show F1Side18 u p (above18 (cellV18 b)) (pairSide b) [2,3] from hB)
  exact short_word (fun i => lap_Vtwo b (u+i)) (fun i => relRes18_step b (above18 (cellV18 b)) (u+i))
    (fun i => lap_Jtwo b (u+i)) (fun i => relRes18_step b (above18 (cellJ18 b)) (u+i))
    (row 15 (by decide)).2.2.1 (row 11 (by decide)).2.2.2 (row 12 (by decide)).2.2.2 (row 13 (by decide)).2.2.2
    (row 14 (by decide)).2.2.2 (row 15 (by decide)).2.2.2 ((row 13 (by decide)).2.1 rfl).2
    ((row 14 (by decide)).1 (Or.inl rfl) _ (J_height b) _)
    (ind_unused18 fun g => absurd ((B 11 (by decide)).mp g) (by decide))
    (ind_unused18 fun g => absurd ((B 12 (by decide)).mp g) (by decide))
    (ind_unused18 fun g => absurd ((B 13 (by decide)).mp g) (by decide))
    (ind_used18 ((B 15 (by decide)).mpr (by decide)))
    (fun g => corner ⟨(relRes18_other b _ _).mpr g.1, (relRes18_other b _ _).mpr g.2⟩)
    (fun g => corner' ⟨(relRes18_other b _ _).mpr g.1, (relRes18_other b _ _).mpr g.2⟩)
    (no_triple (fun i => lap_Stwo b (u+i)) (fun i => relRes18_step b (above18 (cellS18 b)) (u+i)) s0
      ((row 14 (by decide)).1 (Or.inl rfl) _ (S_height b) _))

/-! ## The long schedule -/

/-- The outward uses and the visits of J₂ by indices. -/
private theorem long_at (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (hB : F1BOffsets18 u p b [16,17,2,3]) (hi : F1Immediate18 u p b) :
    ∀ i, i < 18 → ind (u+i) 0 ⟨above18 (cellJ18 b),pairSide b⟩ = (if i = 15 then 1 else 0) ∧
      ind (u+i) 0 ⟨above18 (cellJ18 b),Side.north⟩ + ind (u+i) 0 ⟨above18 (cellJ18 b),Side.south⟩ =
        (if i = 15 then 2 else if i = 11 ∨ i = 12 ∨ i = 16 then 1 else 0) := by
  have row := row_two_at u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  have s0 := upper_silent hc hcut (f1_immediate_profile u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut hi).2.2
  have corner := corner_two (f1_outer_links u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut) hi
  rw [show lap18 u p 2 = u + 15 from (cut_at18 hc hcut 2).2] at corner
  have B := side_at hc hcut (show F1Side18 u p (above18 (cellV18 b)) (pairSide b) [16,17,2,3] from hB)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at B
  exact long_word (fun i => lap_Vtwo b (u+i)) (fun i => relRes18_step b (above18 (cellV18 b)) (u+i))
    (fun i => lap_Jtwo b (u+i)) (fun i => relRes18_step b (above18 (cellJ18 b)) (u+i))
    (fun i => relRes18_double b (above18 (cellJ18 b)) (u+i)) (return_block h18 h b _)
    (row 11 (by decide)).2.2.1 (row 12 (by decide)).2.2.1 (row 13 (by decide)).2.2.1 (row 14 (by decide)).2.2.1
    ((row 13 (by decide)).2.1 rfl).1 ((row 14 (by decide)).1 (Or.inl rfl) _ (V_height b) _)
    (fun i hi => (row i hi).2.2.2)
    (fun i hi => by
      split
      · exact ind_used18 ((B i hi).mpr (by omega))
      · exact ind_unused18 fun g => by have := (B i hi).mp g; omega)
    ((row 13 (by decide)).2.1 rfl).2 ((row 14 (by decide)).1 (Or.inl rfl) _ (J_height b) _)
    ((row 17 (by decide)).1 (Or.inr rfl) _ (J_height b) _)
    (fun g => corner ⟨(relRes18_other b _ _).mpr g.1, (relRes18_other b _ _).mpr g.2⟩)
    (no_triple (fun i => lap_Stwo b (u+i)) (fun i => relRes18_step b (above18 (cellS18 b)) (u+i)) s0
      ((row 14 (by decide)).1 (Or.inl rfl) _ (S_height b) _))

/-- **The long schedule with an immediate return.** The outward uses and all visits of J₂. -/
theorem f1_long_immediate (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (hB : F1BOffsets18 u p b [16,17,2,3]) (hi : F1Immediate18 u p b) :
    F1JTwoReturn18 u p b := by
  have word := long_at u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut hB hi
  refine ⟨side_two hc hcut fun i hi => (word i hi).1, fun k hk => ?_⟩
  have e := cut_at18 hc hcut k
  rw [e.2]
  refine (ind_ns (u + (k+13) % 18) 0 _).symm.trans ((word _ e.1).2.trans ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  by_cases k2 : k = 2
  · rw [ite_eq_left k2, ite_eq_left (by omega)]
  · rw [ite_eq_right k2, ite_eq_right (by omega)]
    by_cases k3 : k = 16 ∨ k = 17 ∨ k = 3
    · rw [ite_eq_left k3, ite_eq_left (by omega)]
    · rw [ite_eq_right k3, ite_eq_right (by omega)]

/-! ## The short schedule with T of small north weight -/

/-- **The short schedule with T of north weight at most 1.** S has a double visit at the offset 2. -/
theorem f1_short_small_double (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (hB : F1BOffsets18 u p b [2,3])
    (ht : edgeWeight u v ⟨cellT18 b,Side.north⟩ ≤ 1) :
    visitCount (lapIter (lap18 u p 2) Parity.blank) (cellS18 b) = 2 := by
  have not := f1_no_short_immediate u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut hB
  obtain ⟨inR, inS, -⟩ := f1_outer_links u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  obtain ⟨-, -, -, -, split⟩ := f1_outer_split u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  obtain ⟨-, wO, wS, -⟩ := split.resolve_right fun big => by
    exact absurd (Nat.le_trans big.1 ht) (by decide)
  have e2 : lap18 u p 2 = u + 15 := (cut_at18 hc hcut 2).2
  have iR : ind (u+15) 0 ⟨cellR18 b,(pairSide b).opposite⟩ = 1 := ind_two hc hcut inR 15 (by decide)
  have iS : ind (u+15) 0 ⟨cellS18 b,(pairSide b).opposite⟩ = 1 := ind_two hc hcut inS 15 (by decide)
  have zero : ∀ s, edgeWeight u v ⟨cellR18 b,s⟩ = 0 → ind (u+15) 0 ⟨cellR18 b,s⟩ = 0 := fun s w => by
    have m := term_le (fun i => ind (u+i) 0 ⟨cellR18 b,s⟩) 18 15 (by decide)
    rw [← edgeWeight_window18 h18, w] at m
    exact Nat.le_zero.mp m
  have oR := zero _ wO
  have sR := zero _ wS
  -- R turns from its inward side to north
  have rR : 2 ≤ relRes18 b (cellR18 b) (u+15) := by
    have l := lap_R b (u+15)
    unfold CellLap18 at l
    omega
  have nR : ind (u+15) 0 ⟨cellR18 b,Side.north⟩ = 1 := ((lap_R b (u+15)).2.2.2.2 rR).2.symm.trans iR
  have tR : (tiling (lapIter (u+15) Parity.blank) (cellR18 b)).mate (pairSide b).opposite = Side.north :=
    tiling_mate18 ((relRes18_other b _ _).mpr rR) (by cases b <;> decide)
  -- S is not in the other block, so its north side is used too
  have rS : relRes18 b (cellS18 b) (u+15) < 2 := Nat.lt_of_not_le fun g => not (by
    unfold F1Immediate18
    rw [e2]
    exact ⟨tR, tiling_mate18 ((relRes18_other b _ _).mpr g) (by cases b <;> decide)⟩)
  have nS : ind (u+15) 0 ⟨cellS18 b,Side.north⟩ = 1 := ((lap_S b (u+15)).2.2.2.1 rS).2.symm.trans iS
  have sS : ind (u+15) 0 ⟨cellS18 b,Side.south⟩ = 1 := (ind_above (u+15) (cellR18 b)).trans nR
  rw [e2]
  refine (ind_ns (u+15) 0 (cellS18 b)).symm.trans ?_
  rw [nS, sS]

/-! ## The word after an immediate return -/

/-- **The word after an immediate return.** The schedule of B is the long one, the visits to J₂ are those of `F1JTwoReturn18`, and S₂
has exactly one visit, at the offset 2, which uses north. -/
theorem f1_immediate_word (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (hi : F1Immediate18 u p b) :
    F1BOffsets18 u p b [16,17,2,3] ∧ F1JTwoReturn18 u p b ∧
    F1Side18 u p (above18 (cellS18 b)) Side.north [2] ∧
    visitTotal u v (above18 (cellS18 b)) = 1 := by
  have hB : F1BOffsets18 u p b [16,17,2,3] :=
    (f1_B_two_schedules u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut).resolve_left fun g =>
      f1_no_short_immediate u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut g hi
  have row := row_two_at u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  have s0 := upper_silent hc hcut (f1_immediate_profile u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut hi).2.2
  have word := long_at u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut hB hi
  have north := upper_word (fun i => lap_Stwo b (u+i)) (fun i => relRes18_step b (above18 (cellS18 b)) (u+i))
    (return_block h18 h b _) s0 (fun i hi => (word i hi).1) ((row 17 (by decide)).1 (Or.inr rfl) _ (S_height b) _)
  refine ⟨hB, f1_long_immediate u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut hB hi, side_two hc hcut north, ?_⟩
  rw [← (weights_balance18 h18 (above18 (cellS18 b)) b).1, edgeWeight_window18 h18, edgeWeight_window18 h18,
    slotSum_congr _ (fun i => if i = 15 then 1 else 0) 18 north, slotSum_congr _ (fun _ => 0) 18 s0]
  decide

end TurmiteLean.Highways.PlateauEighteenLap
