import TurmiteLean.Highways.PlateauEighteenLap.F1QSchedule

/-!
# In the case of large T, the north weight of T is 7

**General helpers.** `lap_M18` and `lap_N18` describe one arbitrary lap of the actual blank history at the cells M and N below.
`outer_square18` excludes the square T, M, N, Q in the other block, and `far_row_step18` contains the sign conditions at M and L on
any lap. `loop_far_silent_ML18` assumes a reflected loop. None of these has a return or F1 premise. `M_word` and `N_word` are
arithmetic: they assume the listed relations on functions of the index and mention no stage.

**Conditional scope of the F1 result.** The premises of `f1_large_north_seven` are exactly those of `f1_large_outer_schedule`: odd
returns `u` and `v` = u + 18 of the actual blank history with equal return data, `ZeroOut18`, w = 4, q = 4, the exceptional offset
E = 0, no visit to V at E, some double visit to J in [u, v), u at the offset 5, and the extra assumption that T has north weight at
least 7. None of them is derived here. The conclusion, weight 7, is a necessary condition on such a hypothetical pair, for both
physical orientations b and both values of D. It is not shown that such a pair occurs, or that none does. No schedule of B and no
separation is excluded, and the case of weight 7 is not continued. No stage is evaluated.

**Notation.** As in `F1QSchedule`, with m = `pairSide b`. M and L are the cells five and six steps from the origin towards X, and N
lies above M. The index i is the lap u + i, so the offsets 8, 9, 10, 11, 16, 17, 0, 2, 3 are the indices 3, 4, 5, 6, 11, 12, 13,
15, 16.

**Argument.** Suppose the weight is 8. M uses its inward side exactly at offsets 8, 9, 16, 17. N uses its inward side at least
at 8, 9, 10. If M had no south use at 8, it would have none at 9, and the square would force N to double from residue 0 on two
consecutive laps. So row zero is crossed at M at 8 and 9. The crossings then allow outward uses of L only at 16 and 17, so by the
dichotomy for the even columns the outward weight of M is at most 1. The residues of M leave no north use of M at 8, 9, 10. Hence N
has three consecutive single visits from the block b, which is impossible.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauFourArcReduction

/-- The cell M five steps from the origin towards X. -/
def cellM18 (b : Rotor) : Cell := if b = .left then (-5,0) else (5,0)

/-- The cell N above M. -/
def cellN18 (b : Rotor) : Cell := above18 (cellM18 b)

/-- The cell L six steps from the origin towards X. -/
def cellL18 (b : Rotor) : Cell := if b = .left then (-6,0) else (6,0)

/-! ## One lap at M, N and L -/

theorem lap_M18 (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (cellM18 b) t) (ind t 0 ⟨cellM18 b,Side.north⟩) (ind t 0 ⟨cellM18 b,Side.south⟩)
      (ind t 0 ⟨cellM18 b,pairSide b⟩) (ind t 0 ⟨cellT18 b,pairSide b⟩) := by
  have k := cell_lap18 t (cellM18 b) b (pairSide b) (pairSide b).opposite
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨cellT18 b,pairSide b⟩ = ⟨cellM18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross] at k
  exact k

private theorem south_N (b : Rotor) (t : Nat) : ind t 0 ⟨cellN18 b,Side.south⟩ = ind t 0 ⟨cellM18 b,Side.north⟩ :=
  ind_cross t 0 ⟨cellM18 b,Side.north⟩

theorem lap_N18 (b : Rotor) (t : Nat) :
    CellLap18 (relRes18 b (cellN18 b) t) (ind t 0 ⟨cellN18 b,Side.north⟩) (ind t 0 ⟨cellM18 b,Side.north⟩)
      (ind t 0 ⟨cellQ18 b,pairSide b⟩) (ind t 0 ⟨cellN18 b,pairSide b⟩) := by
  have k := cell_lap18 t (cellN18 b) b (pairSide b).opposite (pairSide b)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
  have e : cross ⟨cellQ18 b,pairSide b⟩ = ⟨cellN18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e, ind_cross, south_N] at k
  exact k

private theorem step_N (b : Rotor) (t : Nat) : relRes18 b (cellN18 b) (t+1) =
    (relRes18 b (cellN18 b) t + (ind t 0 ⟨cellN18 b,Side.north⟩ + ind t 0 ⟨cellM18 b,Side.north⟩)) % 4 := by
  have s := relRes18_step b (cellN18 b) t
  rwa [south_N] at s

/-- **The square.** If T, M, N and Q are in the other block, the link M-N is not used. -/
theorem outer_square18 (b : Rotor) (t : Nat) (hT : 2 ≤ relRes18 b (cellT18 b) t) (hM : 2 ≤ relRes18 b (cellM18 b) t)
    (hN : 2 ≤ relRes18 b (cellN18 b) t) (hQ : 2 ≤ relRes18 b (cellQ18 b) t) : ind t 0 ⟨cellM18 b,Side.north⟩ = 0 := by
  have x := (relRes18_other b _ _).mpr hT
  have r := (relRes18_other b _ _).mpr hM
  have s := (relRes18_other b _ _).mpr hN
  have q := (relRes18_other b _ _).mpr hQ
  refine ind_unused18 ?_
  cases b
  · exact square_above_exclusion _ (-5) 0 (by decide)
      ⟨tiling_mate18 r (by decide), tiling_mate18 x (by decide), tiling_mate18 q (by decide), tiling_mate18 s (by decide)⟩
      _ (by decide)
  · exact square_above_exclusion _ 4 0 (by decide)
      ⟨tiling_mate18 x (by decide), tiling_mate18 r (by decide), tiling_mate18 s (by decide), tiling_mate18 q (by decide)⟩
      _ (by decide)

/-- On a lap with a reflected loop the sides of M and L are not used. -/
theorem loop_far_silent_ML18 {t : Nat} (hl : WestLoopAt t ∨ EastLoopAt t) (b : Rotor) (s : Side) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨cellM18 b,s⟩ ∧ ¬ OnGamma (lapIter t Parity.blank) ⟨cellL18 b,s⟩ := by
  rcases hl with g | g
  · rw [west_loop_ports_iff t g, west_loop_ports_iff t g]
    cases b <;> cases s <;> decide
  · rw [east_loop_ports_iff t g, east_loop_ports_iff t g]
    cases b <;> cases s <;> decide

/-- **One lap.** A crossing of row zero at X or R excludes one at M, and a crossing at X, R or M excludes the outward side of L. -/
theorem far_row_step18 (t : Nat) (b : Rotor) :
    let G := fun (x : Cell) (s : Side) => OnGamma (lapIter t Parity.blank) ⟨x,s⟩
    (G (pairCell b) Side.south ∨ G (cellR18 b) Side.south → ¬ G (cellM18 b) Side.south) ∧
    (G (pairCell b) Side.south ∨ G (cellR18 b) Side.south ∨ G (cellM18 b) Side.south → ¬ G (cellL18 b) (pairSide b)) := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  cases b
  · have w := (signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc (-6) (by decide) (by decide)).1
    have x : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩ ↔ _ := hc (-1)
    have r : OnGamma (lapIter t Parity.blank) ⟨(-3,0),Side.south⟩ ↔ _ := hc (-3)
    have y : OnGamma (lapIter t Parity.blank) ⟨(-5,0),Side.south⟩ ↔ _ := hc (-5)
    unfold WestOK at w
    refine ⟨fun g g' => ?_, fun g g' => ?_⟩
    · have g := g.imp x.mp r.mp
      have := y.mp g'
      omega
    · have g := g.imp x.mp (Or.imp r.mp y.mp)
      have := w g'
      omega
  · have w := (signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc 6 (by decide) (by decide)).2
    have x : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩ ↔ _ := hc 1
    have r : OnGamma (lapIter t Parity.blank) ⟨(3,0),Side.south⟩ ↔ _ := hc 3
    have y : OnGamma (lapIter t Parity.blank) ⟨(5,0),Side.south⟩ ↔ _ := hc 5
    unfold EastOK at w
    refine ⟨fun g g' => ?_, fun g g' => ?_⟩
    · have g := g.imp x.mp r.mp
      have := y.mp g'
      omega
    · have g := g.imp x.mp (Or.imp r.mp y.mp)
      have := w g'
      omega

/-! ## The crossing at M at the offsets 8 and 9 -/

/-- If T is left outwards, Q is in the other block, and M has no south use, then N has a double visit from the residue 0. -/
private theorem N_double (b : Rotor) (t : Nat) (hT : ind t 0 ⟨cellT18 b,pairSide b⟩ = 1) (hQ : 2 ≤ relRes18 b (cellQ18 b) t)
    (hs : ind t 0 ⟨cellM18 b,Side.south⟩ = 0) :
    relRes18 b (cellN18 b) t = 0 ∧ relRes18 b (cellN18 b) (t+1) = 2 := by
  have lT := lap_T18 b t
  have lQ := lap_Q18 b t
  have lM := lap_M18 b t
  have lN := lap_N18 b t
  have st := step_N b t
  have ev := relRes18_double b (cellN18 b) t
  rw [south_N] at ev
  unfold CellLap18 at lT lQ lM lN
  have rT : 2 ≤ relRes18 b (cellT18 b) t := by omega
  have rM : 2 ≤ relRes18 b (cellM18 b) t := by omega
  have sq : ¬ 2 ≤ relRes18 b (cellN18 b) t := fun g => by
    have := outer_square18 b t rT rM g hQ
    omega
  omega

/-! ## The outward weight of M -/

/-- If L has no outward use except at the indices 11 and 12, the outward weight of M is at most 1. -/
private theorem outward_M_le_one (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h18 : v = u + 18)
    (h : BlankReturnDataEq u v) (b : Rotor)
    (zero : ∀ i, i < 18 → i ≠ 11 → i ≠ 12 → ind (u+i) 0 ⟨cellL18 b,pairSide b⟩ = 0) :
    edgeWeight u v ⟨cellM18 b,pairSide b⟩ ≤ 1 := by
  have two : edgeWeight u v ⟨cellL18 b,pairSide b⟩ ≤ 2 := by
    rw [edgeWeight_window18 h18]
    refine Nat.le_trans (slotSum_mono _ (fun i => if i = 11 ∨ i = 12 then 1 else 0) 18 fun i hi => ?_) (by decide)
    by_cases c : i = 11 ∨ i = 12
    · exact Nat.le_trans (ind_le_one _ 0 _) (Nat.le_of_eq (ite_eq_left c).symm)
    · exact Nat.le_of_eq ((zero i hi (by omega) (by omega)).trans (ite_eq_right c).symm)
  have e : cross ⟨cellM18 b,pairSide b⟩ = ⟨cellL18 b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← edgeWeight_cross18 h18, e]
  cases b
  · rcases even_column_dichotomy u v hu hv huv h (-6) (by decide) (by decide) with k | k
    · exact k.2.1
    · exact absurd (Nat.le_trans k.2.2 two) (by decide)
  · rcases even_column_dichotomy u v hu hv huv h 6 (by decide) (by decide) with k | k
    · exact k.2.2
    · exact absurd (Nat.le_trans k.2.1 two) (by decide)

/-! ## Sequences: arithmetic only -/

/-- The transitions of M on a lap with a south and an inward use. -/
private theorem M_cross {a n s o i a' : Nat} (h : CellLap18 a n s o i) (st : a' = (a + (n + s)) % 4)
    (ev : n + s = 2 → a % 2 = 0) (hs : s = 1) (hi : i = 1) :
    (n = 0 ∧ o = 0 ∧ ((a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 2))) ∨
    (n = 1 ∧ o = 1 ∧ ((a = 0 ∧ a' = 2) ∨ (a = 2 ∧ a' = 0))) := by
  unfold CellLap18 at h; omega

/-- A lap at M without a south and an inward use. -/
private theorem M_other {a n s o i a' : Nat} (h : CellLap18 a n s o i) (st : a' = (a + (n + s)) % 4) (hs : s = 0) (hi : i = 0) :
    n = o ∧ (o = 0 → a' = a) ∧ (2 ≤ a → n = 0) := by
  unfold CellLap18 at h; omega

/-- **The word of M.** With at most one outward use, the crossings at 8 and 9 are single visits, and 10 is silent. -/
private theorem M_word {a n s o i : Nat → Nat} (L : ∀ j, CellLap18 (a j) (n j) (s j) (o j) (i j))
    (S : ∀ j, a (j+1) = (a j + (n j + s j)) % 4) (ev : ∀ j, n j + s j = 2 → a j % 2 = 0) (ends : a 0 < 2 ↔ a 18 < 2)
    (rest : ∀ j, j < 18 → j ≠ 3 → j ≠ 4 → j ≠ 11 → j ≠ 12 → s j = 0 ∧ i j = 0)
    (i3 : i 3 = 1) (i4 : i 4 = 1) (i11 : i 11 = 1) (i12 : i 12 = 1) (s3 : s 3 = 1) (s4 : s 4 = 1) (pair : s 11 = s 12)
    (early : o 0 = 0 ∧ o 1 = 0 ∧ o 2 = 0) (one : slotSum o 18 ≤ 1) : n 3 = 0 ∧ n 4 = 0 ∧ n 5 = 0 := by
  rw [slotSum_expand18] at one
  have R : ∀ j, j < 18 → j ≠ 3 → j ≠ 4 → j ≠ 11 → j ≠ 12 → n j = o j ∧ (o j = 0 → a (j+1) = a j) ∧ (2 ≤ a j → n j = 0) :=
    fun j hj h1 h2 h3 h4 => M_other (L j) (S j) (rest j hj h1 h2 h3 h4).1 (rest j hj h1 h2 h3 h4).2
  have c3 := M_cross (L 3) (S 3) (ev 3) s3 i3
  have c4 := M_cross (L 4) (S 4) (ev 4) s4 i4
  have r5 := (R 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
  simp only [Nat.reduceAdd] at c3 c4
  have start : a 3 = a 0 := by
    have k0 := (R 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2.1 early.1
    have k1 := (R 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2.1 early.2.1
    have k2 := (R 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2.1 early.2.2
    exact k2.trans (k1.trans k0)
  have single : o 3 + o 4 = 0 := Classical.byContradiction fun g => by
    have K : ∀ j, j < 18 → j ≠ 3 → j ≠ 4 → j ≠ 11 → j ≠ 12 → o j = 0 → a (j+1) = a j :=
      fun j hj h1 h2 h3 h4 => (R j hj h1 h2 h3 h4).2.1
    have k5 := K 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have k6 := K 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have k7 := K 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have k8 := K 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have k9 := K 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have k10 := K 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have k13 := K 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have k14 := K 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have k15 := K 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have k16 := K 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have k17 := K 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    have gap : a 11 = a 5 := k10.trans (k9.trans (k8.trans (k7.trans (k6.trans k5))))
    have last : a 18 = a 13 := k17.trans (k16.trans (k15.trans (k14.trans k13)))
    have o11 : o 11 = 0 := by omega
    have o12 : o 12 = 0 := by omega
    have o34 : o 3 + o 4 ≤ 1 := by omega
    have l11 := L 11
    have l12 := L 12
    have t11 := S 11
    have t12 := S 12
    simp only [Nat.reduceAdd] at t11 t12
    clear k5 k6 k7 k8 k9 k10 k13 k14 k15 k16 k17 K R L S ev rest r5 one early
    unfold CellLap18 at l11 l12
    have a5 : a 5 < 2 := by omega
    have s11 : s 11 = 1 ∧ n 11 = 0 := by omega
    have a11 : a 11 = 0 ∧ a 12 = 1 := by omega
    have a13 : a 13 = 2 := by omega
    omega
  clear R L S ev rest one ends
  omega

/-- **The word of N.** Three consecutive inward uses without a south use are impossible. -/
private theorem N_word {a a' a'' n n' n'' i i' i'' o o' o'' : Nat} (l : CellLap18 a n 0 i o) (l' : CellLap18 a' n' 0 i' o')
    (l'' : CellLap18 a'' n'' 0 i'' o'') (s : a' = (a + (n + 0)) % 4) (s' : a'' = (a' + (n' + 0)) % 4)
    (h : i = 1) (h' : i' = 1) (h'' : i'' = 1) : False := by
  unfold CellLap18 at l l' l''; omega

/-! ## The north weight of T -/

/-- **Weight 8 is impossible**, for any D with the schedules of `F1LargeRT18` and `F1LargeSQ18`. -/
private theorem north_ne_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hc : CommonClock18 u v b p) (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hcut : lap18 u p 5 = u) (D : Nat) (hD : F1LargeRT18 u v p b D) (hS : F1LargeSQ18 u v p b D) :
    edgeWeight u v ⟨cellT18 b,Side.north⟩ ≠ 8 := by
  intro e
  obtain ⟨-, sR, -, -, outT, -⟩ := hD
  obtain ⟨-, -, -, -, -, -, visQ⟩ := hS
  have outT' : F1Side18 u p (cellT18 b) (pairSide b) [8,9,16,17] :=
    (outT.resolve_left fun g => absurd (e.symm.trans g.1) (by decide)).2
  have tO := ind_side18 hc hcut outT'
  have t3 : ind (u+3) 0 ⟨cellT18 b,pairSide b⟩ = 1 := tO 3 (by decide)
  have t4 : ind (u+4) 0 ⟨cellT18 b,pairSide b⟩ = 1 := tO 4 (by decide)
  have e8 : lap18 u p 8 = u + 3 := (cut_at18 hc hcut 8).2
  have e9 : lap18 u p 9 = u + 4 := (cut_at18 hc hcut 9).2
  have e10 : lap18 u p 10 = u + 5 := (cut_at18 hc hcut 10).2
  -- Q is in the other block at 8 and 9
  have q3 : 2 ≤ relRes18 b (cellQ18 b) (u+3) := by
    have k := visQ 8 (by decide)
    rw [e8] at k
    refine Nat.le_of_not_lt fun g => absurd ((k.2.2 ?_).mp ((relRes18_same b _ _).mpr g)) (by decide)
    rw [k.2.1.mpr (Or.inl ⟨rfl, e⟩)]
    decide
  have q4 : 2 ≤ relRes18 b (cellQ18 b) (u+4) := by
    have k := visQ 9 (by decide)
    rw [e9] at k
    refine Nat.le_of_not_lt fun g => absurd ((k.2.2 ?_).mp ((relRes18_same b _ _).mpr g)) (by decide)
    rw [k.2.1.mpr (Or.inr (by decide))]
    decide
  -- the inward uses of N
  have w3 : ind (u+3) 0 ⟨cellQ18 b,pairSide b⟩ = 1 := by
    have l := lap_T18 b (u+3)
    have l' := lap_Q18 b (u+3)
    unfold CellLap18 at l l'
    omega
  have w4 : ind (u+4) 0 ⟨cellQ18 b,pairSide b⟩ = 1 := by
    have l := lap_T18 b (u+4)
    have l' := lap_Q18 b (u+4)
    unfold CellLap18 at l l'
    omega
  have w5 : ind (u+5) 0 ⟨cellQ18 b,pairSide b⟩ = 1 := by
    have k := (visQ 10 (by decide)).1.mpr (List.mem_cons_self ..)
    rw [e10] at k
    exact ind_used18 ((visitCount_two_iff _ _).mp k _)
  -- the crossings at M
  have mir : ∀ t, t % 2 = 0 → ind t 0 ⟨cellM18 b,Side.south⟩ = ind (t+1) 0 ⟨cellM18 b,Side.south⟩ := fun t ht => by
    have m : OnGamma (lapIter t Parity.blank) ⟨cellM18 b,Side.south⟩ ↔
        OnGamma (lapIter (t+1) Parity.blank) ⟨cellM18 b,Side.south⟩ := by
      cases b
      · exact mirror_pairing t ht (-5)
      · exact mirror_pairing t ht 5
    by_cases g : OnGamma (lapIter t Parity.blank) ⟨cellM18 b,Side.south⟩
    · rw [ind_used18 g, ind_used18 (m.mp g)]
    · rw [ind_unused18 g, ind_unused18 fun g' => g (m.mpr g')]
  have m34 : ind (u+3) 0 ⟨cellM18 b,Side.south⟩ = ind (u+4) 0 ⟨cellM18 b,Side.south⟩ := mir (u+3) (by omega)
  have m3 : ind (u+3) 0 ⟨cellM18 b,Side.south⟩ = 1 := by
    have le := ind_le_one (u+3) 0 ⟨cellM18 b,Side.south⟩
    refine Classical.byContradiction fun g => ?_
    have d := (N_double b (u+3) t3 q3 (by omega)).2
    have d' := (N_double b (u+4) t4 q4 (by omega)).1
    exact absurd (d.symm.trans d') (by decide)
  have m4 := m34.symm.trans m3
  -- the other laps
  have quiet : ∀ i, i < 18 → (i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17) → WestLoopAt (u+i) ∨ EastLoopAt (u+i) :=
    fun i hi c => (loop_at18 hc hcut hl i hi (by omega)).resolve_left fun g => g.2 c
  have x13 : OnGamma (lapIter (u+13) Parity.blank) ⟨pairCell b,Side.south⟩ := by
    have k := ((hl.2 0 (by decide)).2.2.2.2.2.1.mpr rfl).1
    rwa [(cut_at18 hc hcut 0).2] at k
  have inner : ∀ i, i < 18 → i = 5 ∨ i = 6 ∨ i = 13 ∨ i = 15 ∨ i = 16 →
      OnGamma (lapIter (u+i) Parity.blank) ⟨pairCell b,Side.south⟩ ∨
        OnGamma (lapIter (u+i) Parity.blank) ⟨cellR18 b,Side.south⟩ := fun i hi c => by
    by_cases c' : i = 13
    · subst c'; exact Or.inl x13
    · refine Or.inr (used_ind18 ((ind_side18 hc hcut sR i hi).trans (ite_eq_left ?_)))
      rcases c with rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact absurd rfl c'
      · decide
      · decide
  have one := outward_M_le_one u v hu hv huv h18 h b fun i hi h1 h2 => by
    by_cases c : i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17
    · exact ind_unused18 (loop_far_silent_ML18 (quiet i hi c) b _).2
    · refine ind_unused18 ((far_row_step18 (u+i) b).2 ?_)
      by_cases c' : i = 3 ∨ i = 4
      · refine Or.inr (Or.inr (used_ind18 ?_))
        rcases c' with rfl | rfl
        · exact m3
        · exact m4
      · exact (inner i hi (by omega)).imp id Or.inl
  rw [edgeWeight_window18 h18] at one
  have silent : ∀ i, i < 3 → ind (u+i) 0 ⟨cellM18 b,pairSide b⟩ = 0 := fun i hi =>
    ind_unused18 (loop_far_silent_ML18 (quiet i (by omega) (Or.inl hi)) b _).1
  have word := M_word (fun i => lap_M18 b (u+i)) (fun i => relRes18_step b (cellM18 b) (u+i))
    (fun i => relRes18_double b (cellM18 b) (u+i))
    (by
      show relRes18 b (cellM18 b) u < 2 ↔ relRes18 b (cellM18 b) (u+18) < 2
      rw [← relRes18_same, ← relRes18_same, ← h18, h.2.1 (cellM18 b)])
    (fun i hi h3 h4 h11 h12 => by
      refine ⟨ind_unused18 ?_, (tO i hi).trans (ite_eq_right ?_)⟩
      · by_cases c : i < 3 ∨ (7 ≤ i ∧ i ≤ 10) ∨ i = 14 ∨ i = 17
        · exact (loop_far_silent_ML18 (quiet i hi c) b _).1
        · exact (far_row_step18 (u+i) b).1 (inner i hi (by omega))
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega)
    t3 t4 (tO 11 (by decide)) (tO 12 (by decide)) m3 m4 (mir (u+11) (by omega))
    ⟨silent 0 (by decide), silent 1 (by decide), silent 2 (by decide)⟩ one
  obtain ⟨n3, n4, n5⟩ := word
  have l3 := lap_N18 b (u+3)
  have l4 := lap_N18 b (u+4)
  have l5 := lap_N18 b (u+5)
  have s3 := step_N b (u+3)
  have s4 := step_N b (u+4)
  rw [n3] at l3 s3
  rw [n4] at l4 s4
  rw [n5] at l5
  exact N_word l3 l4 l5 s3 s4 w3 w4 w5

/-- **The north weight of T is 7** when it is at least 7, under the premises of `f1_large_outer_schedule`. -/
theorem f1_large_north_seven (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) (hw : w18 u v b = 4)
    (slots : List Nat) (hl : F1LinksAt u p b 0 slots)
    (hs : visitCount (lapIter (lap18 u p 0) Parity.blank) (cellV18 b) = 0)
    (hq : q18 u v b = 4)
    (hd : ∃ t, u ≤ t ∧ t < v ∧ visitCount (lapIter t Parity.blank) (cellJ18 b) = 2)
    (hcut : lap18 u p 5 = u)
    (ht : 7 ≤ edgeWeight u v ⟨cellT18 b,Side.north⟩) :
    edgeWeight u v ⟨cellT18 b,Side.north⟩ = 7 := by
  obtain ⟨D, hD, hS, -⟩ := f1_large_outer_schedule u v hu hv huv h18 h b p hb hc hz hw slots hl hs hq hd hcut ht
  have ne := north_ne_eight u v hu hv huv h18 h b p hc slots hl hcut D hD hS
  have top : edgeWeight u v ⟨cellT18 b,Side.north⟩ ≤ 8 := by
    cases b
    · exact eighteen_lap_north_le_eight u v hu hv huv h18 h (-4)
    · exact eighteen_lap_north_le_eight u v hu hv huv h18 h 4
  omega

end TurmiteLean.Highways.PlateauEighteenLap
