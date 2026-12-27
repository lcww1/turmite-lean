import TurmiteLean.Highways.PlateauEighteenLap.F1OuterVisits

/-!
# The upper link and two squares, and the exclusion of large T in F1

**Two local results.** `f1_outer_upper_link` and `f1_outer_square_doubles` are implications about a pair u and v = u + 18 of the
actual blank history with equal return data. They assume the common clock, the link table with the exceptional offset 0, u at the
offset 5, the south list 10, 11, 2, 3 of R, and the lower words `F1OuterW18` and `F1OuterE18` for the given r, c, d. They are proved
directly from these data. It is not claimed that the data occur.
* `f1_outer_upper_link`: the outward side of the cell above E is not used at the offsets c and d.
* `f1_outer_square_doubles`: at both c and d the cell at the signed column r - 1 of row one has residue 2 and a double visit.

**Conditional F1 exclusion.** For `f1_large_outer_contradiction` and `f1_small_outer`, suppose u and v = u + 18 are odd returns
with equal data. Assume `Heavy18`, `CommonClock18`, `ZeroOut18`, w = q = 4, the link table `F1LinksAt` with exceptional offset 0,
no visit to V at offset 0, a double visit to J somewhere in [u, v), and u at offset 5. Then T has north weight at most 1 by
exclusion of the large branch of `f1_outer_split`. This works in both orientations. The argument at D uses equality of endpoint
rotors without assuming equal endpoint symbols. The small case, both B schedules and separation 18 remain open. No stage is evaluated.

**Notation.** Outward is `pairSide b`, inward its opposite. U, E, W, Z are the cells of row zero at the signed columns r - 1, r, r + 1,
r + 2, and H, A, D lie above U, E, W. K is the block b, with residues 0 and 1, and K' the other block. The index i is the lap u + i, so
the offsets 8, 9, 10, 16, 17 are the indices 3, 4, 5, 11, 12, and an offset k < 5 is the index 13 + k. From K the south side is paired
outward at E, H, D and inward at U, W, A. From K' it is the other way round.

**Argument.** Away from 16, D.south is unused. Reflected loops miss row one, and `row_above_exclusion` at Z bars D.out on the
other laps away from 16. Thus D has only K singles there. One occurs at 8, 9 or 10, since A cannot have three consecutive K singles. D
starts and ends in K, and at 16 it doubles from the residue 2 to 0. One single visit at most follows. The square of W, E, D, A at 16
makes A double from 0 to 2, so A uses its outward side at 17. This is the last visit to D, which gives the first result. At c and d
the south side of A is then paired inward, and the square of E, U, A, H gives the second one. Between c and d the residue of H would have
to return from 0 to 2. The only lap in between that is not a loop is the offset 2 for c = 0, d = 3, and `row_above_exclusion` at E
leaves at most a single visit to H there.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-! ## Signed cells in the rows zero and one -/

/-- The outward side of the signed column i is the inward side of the column i + 1, in every row. -/
private theorem signed_link (b : Rotor) (i y : Int) :
    cross ⟨(rayCoord18 b i,y),pairSide b⟩ = ⟨(rayCoord18 b (i+1),y),(pairSide b).opposite⟩ := by
  cases b
  · show (⟨(-i-1,y),Side.east⟩ : LatticeHalfEdge) = ⟨(-(i+1),y),Side.east⟩
    rw [show -i-1 = -(i+1) by omega]
  · rfl

private theorem signed_colour_odd (b : Rotor) (i y : Int) (h : (i+y) % 2 = 1) : oddColour (rayCoord18 b i,y) = true := by
  refine decide_eq_true ?_
  cases b
  · show (-i+y) % 2 = 1
    omega
  · exact h

private theorem signed_colour_even (b : Rotor) (i y : Int) (h : (i+y) % 2 = 0) : oddColour (rayCoord18 b i,y) = false := by
  refine decide_eq_false ?_
  cases b
  · show ¬ (-i+y) % 2 = 1
    omega
  · show ¬ (i+y) % 2 = 1
    omega

private theorem north_south (t : Nat) (x y : Int) (e : y = 0) :
    ind t 0 ⟨(x,1),Side.south⟩ = ind t 0 ⟨(x,y),Side.north⟩ := by
  subst e
  exact ind_cross t 0 ⟨(x,0),Side.north⟩

/-- One lap at a cell of odd colour, as U, W, A: from K south is paired inward. -/
private theorem lap_odd (b : Rotor) (x : Cell) (t : Nat) (h : oddColour x = true) :
    CellLap18 (relRes18 b x t) (ind t 0 ⟨x,Side.north⟩) (ind t 0 ⟨x,Side.south⟩)
      (ind t 0 ⟨x,pairSide b⟩) (ind t 0 ⟨x,(pairSide b).opposite⟩) :=
  cell_lap18 t x b (pairSide b) (pairSide b).opposite (by rw [h]; cases b <;> decide) (by rw [h]; cases b <;> decide)
    (by rw [h]; cases b <;> decide) (by rw [h]; cases b <;> decide)

/-- One lap at a cell of even colour, as E, H, D: from K south is paired outward. -/
private theorem lap_even (b : Rotor) (x : Cell) (t : Nat) (h : oddColour x = false) :
    CellLap18 (relRes18 b x t) (ind t 0 ⟨x,Side.north⟩) (ind t 0 ⟨x,Side.south⟩)
      (ind t 0 ⟨x,(pairSide b).opposite⟩) (ind t 0 ⟨x,pairSide b⟩) :=
  cell_lap18 t x b (pairSide b).opposite (pairSide b) (by rw [h]; cases b <;> decide) (by rw [h]; cases b <;> decide)
    (by rw [h]; cases b <;> decide) (by rw [h]; cases b <;> decide)

/-- The residue advances by the number of visits. -/
private theorem residue_visits (b : Rotor) (x : Cell) (t : Nat) :
    relRes18 b x (t+1) = (relRes18 b x t + visitCount (lapIter t Parity.blank) x) % 4 := by
  have w : ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩ = visitCount (lapIter t Parity.blank) x := ind_ns t 0 x
  rw [← w]
  exact relRes18_step b x t

private theorem residue_even (b : Rotor) (x : Cell) (t : Nat) (h : visitCount (lapIter t Parity.blank) x = 2) :
    relRes18 b x t % 2 = 0 :=
  relRes18_double b x t ((show _ = visitCount (lapIter t Parity.blank) x from ind_ns t 0 x).trans h)

private theorem sides_ne (b : Rotor) : pairSide b ≠ (pairSide b).opposite := by
  cases b <;> decide

private theorem opposite_back (b : Rotor) : (pairSide b).opposite.opposite = pairSide b := by
  cases b <;> rfl

/-- On a lap with a reflected loop no side in row one is used. -/
private theorem loop_row_one {t : Nat} (hl : WestLoopAt t ∨ EastLoopAt t) (x : Int) (s : Side) :
    ind t 0 ⟨(x,1),s⟩ = 0 :=
  ind_unused18 ((visitCount_zero_iff _ _).mp (reflected_loop_above_zero t hl (x,1) (Int.le_refl 1)) s)

/-- **The row above, in signed coordinates.** If row zero is crossed at a signed column strictly between 0 and the even column i, and
the inward side of i is not used in row zero, then it is not used in row one. -/
private theorem inward_above (t : Nat) (b : Rotor) (i a : Int) (ev : i % 2 = 0)
    (h0 : 1 ≤ rayCoord18 b a) (h1 : rayCoord18 b a < i) (hs : OnGamma (lapIter t Parity.blank) ⟨(a,0),Side.south⟩)
    (hn : ¬ OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b i,0),(pairSide b).opposite⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b i,1),(pairSide b).opposite⟩ := by
  obtain ⟨z, hz, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have e := (hc a).mp hs
  cases b
  · have h0 : 1 ≤ -a := h0
    have h1 : -a < i := h1
    exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge z hz hc (-i) (by omega) (by omega)).2
      (by unfold EastOK; omega) hn
  · have h0 : 1 ≤ a := h0
    have h1 : a < i := h1
    exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge z hz hc i ev (by omega)).1
      (by unfold WestOK; omega) hn

/-- A lap crosses row zero at only one signed column other than 0. -/
private theorem one_crossing (t : Nat) (b : Rotor) (i j : Int) (hi : 1 ≤ i) (hj : 1 ≤ j) (ne : i ≠ j)
    (h : OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b i,0),Side.south⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b j,0),Side.south⟩ := by
  intro h'
  obtain ⟨z, -, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have e := (hc _).mp h
  have e' := (hc _).mp h'
  cases b
  · have e : -i = 0 ∨ -i = z := e
    have e' : -j = 0 ∨ -j = z := e'
    omega
  · have e : i = 0 ∨ i = z := e
    have e' : j = 0 ∨ j = z := e'
    omega

/-- **The square, inwards.** In signed columns i and i + 1, suppose both row-one cells use south and the two row-zero
cells and outer row-one cell pair at the common corner. Then the inner row-one cell doubles and pairs south inward. -/
private theorem inward_square (t : Nat) (b : Rotor) (i : Int)
    (hp : (tiling (lapIter t Parity.blank) (rayCoord18 b (i+1),0)).mate Side.north = (pairSide b).opposite)
    (hq : (tiling (lapIter t Parity.blank) (rayCoord18 b i,0)).mate Side.north = pairSide b)
    (hp' : (tiling (lapIter t Parity.blank) (rayCoord18 b (i+1),1)).mate Side.south = (pairSide b).opposite)
    (gp : OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b (i+1),1),Side.south⟩)
    (gq : OnGamma (lapIter t Parity.blank) ⟨(rayCoord18 b i,1),Side.south⟩) :
    (tiling (lapIter t Parity.blank) (rayCoord18 b i,1)).mate Side.south = (pairSide b).opposite ∧
    visitCount (lapIter t Parity.blank) (rayCoord18 b i,1) = 2 := by
  refine upper_square_double t (rayCoord18 b (i+1)) (rayCoord18 b i) (pairSide b).opposite ?_ hp
    (hq.trans (opposite_back b).symm) hp' gp gq
  cases b
  · refine Or.inl ⟨?_, rfl⟩
    show -i = -(i+1)+1
    omega
  · refine Or.inr ⟨?_, rfl⟩
    show i = i+1-1
    omega

/-! ## Sequences: arithmetic only -/

/-- Three consecutive south uses of A without an outward use are impossible. -/
private theorem A_word {a a' a'' n n' n'' s s' s'' o o' o'' i i' i'' : Nat} (l : CellLap18 a n s o i) (l' : CellLap18 a' n' s' o' i')
    (l'' : CellLap18 a'' n'' s'' o'' i'') (e : a' = (a + (n + s)) % 4) (e' : a'' = (a' + (n' + s')) % 4)
    (h : s = 1) (h' : s' = 1) (h'' : s'' = 1) : o = 1 ∨ o' = 1 ∨ o'' = 1 := by
  unfold CellLap18 at l l' l''
  omega

/-- **The word of D.** South is used at 11, away from 11 neither south nor outward, and some inward use precedes 11. If the endpoints
lie in the same block, D has the residue 2 at 11, and after an inward use at 12 there is no other. -/
private theorem D_word {a n s i o : Nat → Nat} (L : ∀ j, CellLap18 (a j) (n j) (s j) (i j) (o j))
    (S : ∀ j, a (j+1) = (a j + (n j + s j)) % 4) (ends : a 0 < 2 ↔ a 18 < 2)
    (quiet : ∀ j, j < 18 → j ≠ 11 → s j = 0 ∧ o j = 0) (s11 : s 11 = 1) (early : ∃ j, j < 11 ∧ i j = 1) :
    a 11 = 2 ∧ (i 12 = 1 → ∀ j, 13 ≤ j → j < 18 → i j = 0) := by
  have K : ∀ j, j < 18 → j ≠ 11 →
      (a j < 2 ∧ a (j+1) = a j + i j ∧ i j ≤ 1) ∨ (2 ≤ a j ∧ i j = 0 ∧ a (j+1) = a j) := fun j hj hne => by
    have l := L j
    have e := S j
    have q := quiet j hj hne
    unfold CellLap18 at l
    omega
  -- the other block is not left away from 11
  have stay : ∀ m k, (m + k ≤ 11 ∨ (12 ≤ m ∧ m + k ≤ 18)) → 2 ≤ a m → 2 ≤ a (m+k) := by
    intro m k
    induction k with
    | zero => exact fun _ g => g
    | succ k ih =>
      intro w g
      have g' := ih (by omega) g
      have e := K (m+k) (by omega) (by omega)
      show 2 ≤ a (m+k+1)
      omega
  obtain ⟨j, hj, ij⟩ := early
  have kj := K j (by omega) (by omega)
  have start : a 0 < 2 := Nat.lt_of_not_le fun g => by
    have := stay 0 j (Or.inl (by omega)) g
    rw [Nat.zero_add] at this
    omega
  have up : ∀ k, j + 1 + k ≤ 11 → 1 ≤ a (j+1+k) ∧ a (j+1+k) ≤ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      show 1 ≤ a (j+1) ∧ a (j+1) ≤ 2
      omega
    | succ k ih =>
      intro w
      have g := ih (by omega)
      have e := K (j+1+k) (by omega) (by omega)
      show 1 ≤ a (j+1+k+1) ∧ a (j+1+k+1) ≤ 2
      omega
  have e11 := up (10-j) (by omega)
  rw [show j + 1 + (10-j) = 11 by omega] at e11
  have low : ∀ m, 12 ≤ m → m ≤ 18 → a m < 2 := fun m h1 h2 => Nat.lt_of_not_le fun g => by
    have := stay m (18-m) (Or.inr (by omega)) g
    rw [show m + (18-m) = 18 by omega] at this
    have := ends.mp start
    omega
  have a12 := low 12 (by decide) (by decide)
  have t11 : a 12 = _ := S 11
  have l11 := L 11
  unfold CellLap18 at l11
  refine ⟨by omega, fun i12 => ?_⟩
  have high : ∀ k, 13 + k ≤ 18 → 1 ≤ a (13+k) := by
    intro k
    induction k with
    | zero =>
      intro _
      show 1 ≤ a 13
      have t12 : (a 12 < 2 ∧ a 13 = a 12 + i 12 ∧ i 12 ≤ 1) ∨ (2 ≤ a 12 ∧ i 12 = 0 ∧ a 13 = a 12) :=
        K 12 (by decide) (by decide)
      omega
    | succ k ih =>
      intro w
      have g := ih (by omega)
      have e := K (13+k) (by omega) (by omega)
      show 1 ≤ a (13+k+1)
      omega
  intro m h1 h2
  have g := high (m-13) (by omega)
  rw [show 13 + (m-13) = m by omega] at g
  have e := K m h2 (by omega)
  have l := low (m+1) (by omega) (by omega)
  omega

/-! ## The upper link -/

/-- A lap other than a reflected loop crosses row zero at a signed column between 1 and r + 1. -/
private theorem crossing_inside {u v p : Nat} {b : Rotor} (h18 : v = u + 18) (hc : CommonClock18 u v b p)
    (hcut : lap18 u p 5 = u) {slots : List Nat} (hl : F1LinksAt u p b 0 slots) {r : Int} (hW : F1OuterW18 u v p b r)
    (j : Nat) (hj : j < 18) : (WestLoopAt (u+j) ∨ EastLoopAt (u+j)) ∨
      ∃ a : Int, 1 ≤ rayCoord18 b a ∧ rayCoord18 b a ≤ r+1 ∧ OnGamma (lapIter (u+j) Parity.blank) ⟨(a,0),Side.south⟩ := by
  obtain ⟨r4, -, -, -, bounds, -⟩ := hW
  by_cases c : j = 13
  · subst c
    have k := ((hl.2 0 (by decide)).2.2.2.2.2.1.mpr rfl).1
    rw [(cut_at18 hc hcut 0).2] at k
    refine Or.inr ⟨(pairCell b).1, ?_, ?_, ?_⟩
    · cases b <;> decide
    · have e : rayCoord18 b (pairCell b).1 = 1 := by cases b <;> rfl
      omega
    · cases b <;> exact k
  · rcases loop_at18 hc hcut hl j hj c with ⟨⟨a, ha⟩, -⟩ | g
    · have w := bounds (u+j) a (by omega) (by omega) ha
      exact Or.inr ⟨a, by omega, w.2, ha.2⟩
    · exact Or.inl g

/-- The link A-D is not used after the offset 17. -/
private theorem upper_link_late (u v : Nat) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hc : CommonClock18 u v b p) (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hcut : lap18 u p 5 = u) (r : Int) (c d : Nat) (hW : F1OuterW18 u v p b r) (hE : F1OuterE18 u v p b r c d) :
    ∀ j, 13 ≤ j → j < 18 → ind (u+j) 0 ⟨(rayCoord18 b r,1),pairSide b⟩ = 0 := by
  have inside := fun j hj => crossing_inside h18 hc hcut hl hW j hj
  obtain ⟨r4, rev, -, -, -, -, dW, -⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, northE, resE⟩ := hE
  obtain ⟨-, -, -, -, mateW, prof⟩ := dW
  have e16 : lap18 u p 16 = u + 11 := (cut_at18 hc hcut 16).2
  rw [e16] at mateW prof resE
  have colA := signed_colour_odd b r 1 (by omega)
  have colD := signed_colour_even b (r+1) 1 (by omega)
  -- the links between the four cells
  have AD : ∀ t, ind t 0 ⟨(rayCoord18 b (r+1),1),(pairSide b).opposite⟩ = ind t 0 ⟨(rayCoord18 b r,1),pairSide b⟩ := fun t => by
    rw [← signed_link, ind_cross]
  have northE' := ind_side18 hc hcut northE
  have southA : ∀ j, j < 18 → (j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 11 ∨ j = 12) → ind (u+j) 0 ⟨(rayCoord18 b r,1),Side.south⟩ = 1 :=
    fun j hj g => by
      rw [north_south _ _ 0 rfl, northE' j hj]
      refine ite_eq_left ?_
      rcases g with rfl | rfl | rfl | rfl | rfl <;> simp
  have southD : ∀ j, j < 18 → (OnGamma (lapIter (u+j) Parity.blank) ⟨(rayCoord18 b (r+1),0),Side.north⟩ ↔ j = 11) := fun j hj =>
    (prof (u+j) (by omega) (by omega)).2.2.1.trans (by omega)
  have s11 : ind (u+11) 0 ⟨(rayCoord18 b (r+1),1),Side.south⟩ = 1 := by
    rw [north_south _ _ 0 rfl]
    exact ind_used18 ((southD 11 (by decide)).mpr rfl)
  -- away from the offset 16 the south and the outward side of D are not used
  have quiet : ∀ j, j < 18 → j ≠ 11 → ind (u+j) 0 ⟨(rayCoord18 b (r+1),1),Side.south⟩ = 0 ∧
      ind (u+j) 0 ⟨(rayCoord18 b (r+1),1),pairSide b⟩ = 0 := fun j hj hne => by
    refine ⟨?_, ?_⟩
    · rw [north_south _ _ 0 rfl]
      exact ind_unused18 fun g => hne ((southD j hj).mp g)
    · rcases inside j hj with g | ⟨a, a1, a2, ha⟩
      · exact loop_row_one g _ _
      · refine ind_unused18 fun g => ?_
        refine inward_above (u+j) b (r+1+1) a (by omega) a1 (by omega) ha (fun g' => ?_) ?_
        · rw [← signed_link, onGamma_cross] at g'
          have k := (prof (u+j) (by omega) (by omega)).2.1
          rw [opposite_back] at k
          have := k.mp g'
          omega
        · rw [← signed_link, onGamma_cross]
          exact g
  -- D is visited before the offset 16
  have lapA := fun j => lap_odd b (rayCoord18 b r,1) (u+j) colA
  have stepA := fun j => relRes18_step b (rayCoord18 b r,1) (u+j)
  have early : ∃ j, j < 11 ∧ ind (u+j) 0 ⟨(rayCoord18 b (r+1),1),(pairSide b).opposite⟩ = 1 := by
    rcases A_word (lapA 3) (lapA 4) (lapA 5) (stepA 3) (stepA 4) (southA 3 (by decide) (by decide))
      (southA 4 (by decide) (by decide)) (southA 5 (by decide) (by decide)) with g | g | g
    · exact ⟨3, by decide, (AD _).trans g⟩
    · exact ⟨4, by decide, (AD _).trans g⟩
    · exact ⟨5, by decide, (AD _).trans g⟩
  obtain ⟨resD, last⟩ := D_word (a := fun j => relRes18 b (rayCoord18 b (r+1),1) (u+j))
    (n := fun j => ind (u+j) 0 ⟨(rayCoord18 b (r+1),1),Side.north⟩)
    (s := fun j => ind (u+j) 0 ⟨(rayCoord18 b (r+1),1),Side.south⟩)
    (i := fun j => ind (u+j) 0 ⟨(rayCoord18 b (r+1),1),(pairSide b).opposite⟩)
    (o := fun j => ind (u+j) 0 ⟨(rayCoord18 b (r+1),1),pairSide b⟩)
    (fun j => lap_even b _ (u+j) colD) (fun j => relRes18_step b _ (u+j))
    (by
      show relRes18 b (rayCoord18 b (r+1),1) u < 2 ↔ relRes18 b (rayCoord18 b (r+1),1) (u+18) < 2
      rw [← relRes18_same, ← relRes18_same, ← h18, h.2.1 (rayCoord18 b (r+1),1)])
    quiet s11 early
  have resD : relRes18 b (rayCoord18 b (r+1),1) (u+11) = 2 := resD
  -- the square of W, E, D, A at the offset 16
  obtain ⟨mateA, twoA⟩ := inward_square (u+11) b r mateW
    (tiling_mate18 ((relRes18_other b _ _).mpr (by omega))
      (by rw [signed_colour_even b r 0 (by omega)]; cases b <;> decide))
    (tiling_mate18 ((relRes18_other b _ _).mpr (by omega)) (by rw [colD]; cases b <;> decide))
    (used_ind18 s11) (used_ind18 (southA 11 (by decide) (by decide)))
  -- A doubles from 0 to 2, so it is left outwards at the offset 17
  have lowA : relRes18 b (rayCoord18 b r,1) (u+11) < 2 := Nat.lt_of_not_le fun g => by
    have k : (tiling (lapIter (u+11) Parity.blank) (rayCoord18 b r,1)).mate Side.south = pairSide b :=
      tiling_mate18 ((relRes18_other b _ _).mpr g) (by rw [colA]; cases b <;> decide)
    exact sides_ne b (k.symm.trans mateA)
  have evenA := residue_even b _ _ twoA
  have nextA : relRes18 b (rayCoord18 b r,1) (u+12) = _ := residue_visits b (rayCoord18 b r,1) (u+11)
  rw [twoA] at nextA
  have out17 : ind (u+12) 0 ⟨(rayCoord18 b r,1),pairSide b⟩ = 1 := by
    have l := lapA 12
    have s := southA 12 (by decide) (by decide)
    unfold CellLap18 at l
    omega
  intro j h1 h2
  exact (AD _).symm.trans (last ((AD _).trans out17) j h1 h2)

/-- The offsets c and d are among 0, 2, 3. -/
private theorem late_offset {c d k : Nat} (hc : c ∈ [0,2,3]) (hd : d ∈ [0,2,3]) (hk : k = c ∨ k = d) :
    k = 0 ∨ k = 2 ∨ k = 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
  omega

/-- **The upper link.** At c and d the outward side of the cell above E is not used. -/
theorem f1_outer_upper_link (u v : Nat) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hc : CommonClock18 u v b p)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hcut : lap18 u p 5 = u)
    (hR : F1Side18 u p (cellR18 b) Side.south [10,11,2,3])
    (r : Int) (c d : Nat) (hW : F1OuterW18 u v p b r) (hE : F1OuterE18 u v p b r c d) :
    ∀ k : Nat, k = c ∨ k = d →
      ¬ OnGamma (lapIter (lap18 u p k) Parity.blank) ⟨(rayCoord18 b r,1),pairSide b⟩ := by
  have _ := hR  -- not needed here: `F1OuterW18` already bounds the active crossings
  intro k hk g
  have k3 := late_offset hE.2.2.1 hE.2.2.2.1 hk
  have z := upper_link_late u v h18 h b p hc slots hl hcut r c d hW hE ((k+13) % 18) (by omega) (by omega)
  rw [(cut_at18 hc hcut k).2] at g
  exact absurd ((ind_used18 g).symm.trans z) (by decide)

/-! ## The two squares -/

/-- **The square at c and d.** The cell above U has the residue 2 and a double visit at both offsets. -/
theorem f1_outer_square_doubles (u v : Nat) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hc : CommonClock18 u v b p)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hcut : lap18 u p 5 = u)
    (hR : F1Side18 u p (cellR18 b) Side.south [10,11,2,3])
    (r : Int) (c d : Nat) (hW : F1OuterW18 u v p b r) (hE : F1OuterE18 u v p b r c d) :
    ∀ k : Nat, k = c ∨ k = d →
      relRes18 b (rayCoord18 b (r-1),1) (lap18 u p k) = 2 ∧
      visitCount (lapIter (lap18 u p k) Parity.blank) (rayCoord18 b (r-1),1) = 2 := by
  intro k hk
  have outA := ind_unused18 (f1_outer_upper_link u v h18 h b p hc slots hl hcut hR r c d hW hE k hk)
  obtain ⟨-, rev, -⟩ := hW
  obtain ⟨r6, -, hc3, hd3, -, southE, inE, northE, -⟩ := hE
  have k3 := late_offset hc3 hd3 hk
  have k18 : k < 18 := by omega
  have kmem : k ∈ [10,11,c,d] ∧ k ∈ [8,9,10,11,16,17,c,d] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have sE := ind_unused18 fun g => List.not_mem_nil ((southE k k18).mp g)
  have iE := ind_used18 ((inE k k18).mpr kmem.1)
  have nE := ind_used18 ((northE k k18).mpr kmem.2)
  -- the crossing is at X or at R, not at U
  have sU : ind (lap18 u p k) 0 ⟨(rayCoord18 b (r-1),0),Side.south⟩ = 0 := by
    refine ind_unused18 ?_
    by_cases k0 : k = 0
    · have g := ((hl.2 k k18).2.2.2.2.2.1.mpr k0).1
      refine one_crossing _ b 1 (r-1) (by decide) (by omega) (by omega) ?_
      cases b <;> exact g
    · have g := (hR k k18).mpr (by rcases k3 with rfl | rfl | rfl <;> first | exact absurd rfl k0 | decide)
      refine one_crossing _ b 3 (r-1) (by decide) (by omega) (by omega) ?_
      cases b <;> exact g
  -- write E as the outer neighbour of U
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  rw [show i + 1 - 1 = i by omega] at sU ⊢
  have colE := signed_colour_even b (i+1) 0 (by omega)
  have colU := signed_colour_odd b i 0 (by omega)
  have colA := signed_colour_odd b (i+1) 1 (by omega)
  have colH := signed_colour_even b i 1 (by omega)
  have oU : ind (lap18 u p k) 0 ⟨(rayCoord18 b i,0),pairSide b⟩ = 1 := by
    rw [← ind_cross, signed_link]
    exact iE
  have sA : ind (lap18 u p k) 0 ⟨(rayCoord18 b (i+1),1),Side.south⟩ = 1 := (north_south _ _ 0 rfl).trans nE
  have lE := lap_even b _ (lap18 u p k) colE
  have lU := lap_odd b _ (lap18 u p k) colU
  have lA := lap_odd b _ (lap18 u p k) colA
  unfold CellLap18 at lE lU lA
  have rE : relRes18 b (rayCoord18 b (i+1),0) (lap18 u p k) < 2 := by omega
  have rU : relRes18 b (rayCoord18 b i,0) (lap18 u p k) < 2 := by omega
  have rA : relRes18 b (rayCoord18 b (i+1),1) (lap18 u p k) < 2 := by omega
  have nU : ind (lap18 u p k) 0 ⟨(rayCoord18 b i,0),Side.north⟩ = 1 := by omega
  obtain ⟨mateH, twoH⟩ := inward_square (lap18 u p k) b i
    (tiling_mate18 ((relRes18_same b _ _).mpr rE) (by rw [colE]; cases b <;> decide))
    (tiling_mate18 ((relRes18_same b _ _).mpr rU) (by rw [colU]; cases b <;> decide))
    (tiling_mate18 ((relRes18_same b _ _).mpr rA) (by rw [colA]; cases b <;> decide))
    (used_ind18 sA) (used_ind18 ((north_south _ _ 0 rfl).trans nU))
  have high : 2 ≤ relRes18 b (rayCoord18 b i,1) (lap18 u p k) := Nat.le_of_not_lt fun g => by
    have m : (tiling (lapIter (lap18 u p k) Parity.blank) (rayCoord18 b i,1)).mate Side.south = pairSide b :=
      tiling_mate18 ((relRes18_same b _ _).mpr g) (by rw [colH]; cases b <;> decide)
    exact sides_ne b (m.symm.trans mateH)
  have even := residue_even b _ _ twoH
  have lt : relRes18 b (rayCoord18 b i,1) (lap18 u p k) < 4 := Nat.mod_lt _ (by decide)
  exact ⟨by omega, twoH⟩

/-! ## The exclusion of large T -/

/-- **Large T is impossible** under the F1 premises. -/
theorem f1_large_outer_contradiction (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩) :
    False := by
  obtain ⟨-, -, hR, -⟩ := f1_large_crossings u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  obtain ⟨r, c, d, hW, hE⟩ := f1_large_outer_lower u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  have two := f1_outer_square_doubles u v h18 h b p hc slots hl hcut hR r c d hW hE
  obtain ⟨resC, visC⟩ := two c (Or.inl rfl)
  obtain ⟨resD, -⟩ := two d (Or.inr rfl)
  obtain ⟨-, rev, -⟩ := hW
  obtain ⟨r6, -, hc3, hd3, hlt, -, inE, -, -⟩ := hE
  have pairs : (c = 0 ∧ d = 2) ∨ (c = 0 ∧ d = 3) ∨ (c = 2 ∧ d = 3) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc3 hd3
    omega
  have step := residue_visits b (rayCoord18 b (r-1),1)
  have next := step (lap18 u p c)
  rw [resC, visC] at next
  have e0 : lap18 u p 0 = u + 13 := (cut_at18 hc hcut 0).2
  have e2 : lap18 u p 2 = u + 15 := (cut_at18 hc hcut 2).2
  have e3 : lap18 u p 3 = u + 16 := (cut_at18 hc hcut 3).2
  -- the reflected loop at the offset 1
  have loop : relRes18 b (rayCoord18 b (r-1),1) (u+15) = relRes18 b (rayCoord18 b (r-1),1) (u+14) := by
    have g := (loop_at18 hc hcut hl 14 (by decide) (by decide)).resolve_left fun k => k.2 (by decide)
    have s : relRes18 b (rayCoord18 b (r-1),1) (u+15) = _ := step (u+14)
    rw [reflected_loop_above_zero (u+14) g (rayCoord18 b (r-1),1) (Int.le_refl 1)] at s
    have lt : relRes18 b (rayCoord18 b (r-1),1) (u+14) < 4 := Nat.mod_lt _ (by decide)
    omega
  rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [e0] at next
    have next : relRes18 b (rayCoord18 b (r-1),1) (u+14) = _ := next
    rw [e2] at resD
    omega
  · rw [e0] at next
    have next : relRes18 b (rayCoord18 b (r-1),1) (u+14) = _ := next
    rw [e3] at resD
    -- at the offset 2 the outward side of H is not used
    have single : visitCount (lapIter (u+15) Parity.blank) (rayCoord18 b (r-1),1) ≠ 2 := fun g => by
      have gR := (hR 2 (by decide)).mpr (by decide)
      have nE : ¬ OnGamma (lapIter (lap18 u p 2) Parity.blank) ⟨(rayCoord18 b r,0),(pairSide b).opposite⟩ := fun k =>
        absurd ((inE 2 (by decide)).mp k) (by decide)
      rw [e2] at gR nE
      have e : rayCoord18 b (cellR18 b).1 = 3 := by cases b <;> rfl
      refine inward_above (u+15) b r (cellR18 b).1 rev (by omega) (by omega) (by cases b <;> exact gR) nE ?_
      have k := (onGamma_cross _ _).mpr ((visitCount_two_iff _ _).mp g (pairSide b))
      rw [signed_link, show r - 1 + 1 = r by omega] at k
      exact k
    have le := visitCount_le_two (lapIter (u+15) Parity.blank) (rayCoord18 b (r-1),1)
    have s : relRes18 b (rayCoord18 b (r-1),1) (u+16) = _ := step (u+15)
    omega
  · rw [e2] at next
    have next : relRes18 b (rayCoord18 b (r-1),1) (u+16) = _ := next
    rw [e3] at resD
    omega

/-- **The small case.** Under the F1 premises T has north weight at most 1, and R has a single visit, without outward or south uses. -/
theorem f1_small_outer (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u) :
    edgeWeight u v ⟨cellT18 b,Side.north⟩ ≤ 1 ∧
    edgeWeight u v ⟨cellR18 b,pairSide b⟩ = 0 ∧
    edgeWeight u v ⟨cellR18 b,Side.south⟩ = 0 ∧ visitTotal u v (cellR18 b) = 1 := by
  obtain ⟨-, -, -, -, split⟩ := f1_outer_split u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut
  exact split.resolve_right fun g =>
    f1_large_outer_contradiction u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut g.1

end TurmiteLean.Highways.PlateauEighteenLap
