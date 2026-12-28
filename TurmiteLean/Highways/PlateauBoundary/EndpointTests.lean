import TurmiteLean.Highways.PlateauRowZero.MirrorPairing

/-!
# Right and left endpoint tests for two exterior neighbours of a cell

**Setting.** Laps are the actual laps `lapIter t Parity.blank` of the blank LLRR history. M and T are two neighbours of a cell C. The
side r of M and the side s of T point to C, so the sides of C towards M and T are `r.opposite` and `s.opposite`, and they are
perpendicular. The sides i of M and j of T are perpendicular to r and s; the applications in view take them to point back into a square.
The laps e < a < c < q have parities even, even, odd, odd, and the lengths of the gaps are arbitrary.

**Local hypotheses.**
* `ExteriorVisits`: every visit strictly between e and q occurs on a or c and is single on that lap, using the side opposite the
  inward side and the side towards C.
* `ExteriorWindow`: the order and parities of the laps, the adjacency, the position of the sides, `ExteriorVisits` at M and T, and no
  visit to C strictly between e and q except at a or c.
* `EndpointCondition` at one lap t: i is used at M, j is used at T, M pairs i with r, and it is not the case that T pairs j with s while
  C pairs its two sides towards M and T.

**Results.**
* `right_endpoint_test`: under the endpoint condition at q, if M is not visited at a, then T is not visited at a.
* `left_endpoint_test`: under the endpoint condition at e, if M is not visited at c, then T is not visited at c.

**Route.** The counter of a used side has the parity of the lap, and the counters of opposite sides add up to the visit total, whose
residue modulo four is the symbol. This gives the parity of the symbol at the visits, hence whether the tile is switched, and the pairings
persist between visits. In each test a visit to T would force at the endpoint both pairings that the endpoint condition excludes together,
or a use of the side of M towards C on a lap that misses M.

**Scope.** The exclusion of the simultaneous pairings at T and C is a local premise. It is not derived here, and it is not claimed to
follow from connectivity of the curve; it has to be discharged from the geometry in each application. The two geometric applications are
left for later work. Each test constrains only the endpoint named in it, and M and T may be visited twice there. It is not claimed that
such laps and cells exist, and nothing is asserted about any profile. No return pair and no distance is assumed. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero

/-! ## Definitions -/

/-- Strictly between the laps e and q the cell X is visited only at a or c, and each such visit is single and uses exactly the side
opposite to i and the side r. No visit is asserted. -/
def ExteriorVisits (e a c q : Nat) (X : Cell) (i r : Side) : Prop :=
  ∀ t, e < t → t < q → 0 < visitCount (lapIter t Parity.blank) X →
    (t = a ∨ t = c) ∧ visitCount (lapIter t Parity.blank) X = 1 ∧
    (∀ s : Side, OnGamma (lapIter t Parity.blank) ⟨X,s⟩ ↔ s = i.opposite ∨ s = r)

/-- The local data between the endpoint laps e and q: e < a < c < q with e, a even and c, q odd; C is the neighbour of M across r and of
T across s; i is perpendicular to r, j to s, and r to s; M and T satisfy `ExteriorVisits`; and strictly between e and q the cell C is
visited at most at a and c. -/
def ExteriorWindow (e a c q : Nat) (M T C : Cell) (i j r s : Side) : Prop :=
  e < a ∧ a < c ∧ c < q ∧
  e % 2 = 0 ∧ a % 2 = 0 ∧ c % 2 = 1 ∧ q % 2 = 1 ∧
  neighbour M r = C ∧ neighbour T s = C ∧
  i ≠ r ∧ i ≠ r.opposite ∧ j ≠ s ∧ j ≠ s.opposite ∧ r ≠ s ∧ r ≠ s.opposite ∧
  ExteriorVisits e a c q M i r ∧ ExteriorVisits e a c q T j s ∧
  ∀ t, e < t → t < q → t ≠ a → t ≠ c → visitCount (lapIter t Parity.blank) C = 0

/-- The condition at an endpoint lap t: the lap uses i at M and j at T, M pairs i with r, and T pairing j with s does not occur together
with C pairing its sides towards M and T. The last part is a local geometric premise, to be discharged in each application. -/
def EndpointCondition (t : Nat) (M T C : Cell) (i j r s : Side) : Prop :=
  OnGamma (lapIter t Parity.blank) ⟨M,i⟩ ∧
  OnGamma (lapIter t Parity.blank) ⟨T,j⟩ ∧
  (tiling (lapIter t Parity.blank) M).mate i = r ∧
  ¬ ((tiling (lapIter t Parity.blank) T).mate j = s ∧
     (tiling (lapIter t Parity.blank) C).mate r.opposite = s.opposite)

/-! ## Static tables -/

/-- A side is paired with one of the two sides perpendicular to it. -/
private theorem mate_perp : ∀ (T : Tile) (x y : Side), x ≠ y → x ≠ y.opposite → T.mate x = y ∨ T.mate x = y.opposite := by
  intro T x y
  cases T <;> cases x <;> cases y <;> decide

/-- Switching a tile exchanges the two possible partners of a side. -/
private theorem switch_perp : ∀ (T : Tile) (x y : Side), x ≠ y → x ≠ y.opposite → T.mate x ≠ y → T.switch.mate x = y := by
  intro T x y
  cases T <;> cases x <;> cases y <;> decide

/-- Opposites of perpendicular sides are perpendicular. -/
private theorem opposite_perp : ∀ x y : Side, x ≠ y → x ≠ y.opposite →
    x.opposite ≠ y.opposite ∧ x.opposite ≠ y.opposite.opposite := by
  intro x y
  cases x <;> cases y <;> decide

/-! ## Uses and counters -/

/-- Copied from the private declaration of this name in YFourOrder.lean. -/
private theorem use_iff (t : Nat) (p : LatticeHalfEdge) : OnGamma (lapIter t Parity.blank) p ↔ ind t 0 p = 1 :=
  (ind_one_iff t 0 p).symm

/-- The two half-edges of an edge have the same counter. Copied from the private declaration of this name in YFourOrder.lean. -/
private theorem countAt_cross (t : Nat) (p : LatticeHalfEdge) : countAt t (cross p) = countAt t p := by
  rw [countAt_eq, countAt_eq]
  exact blank_counters_crossConsistent t p

/-- The common side of X and C is used from X exactly when it is used from C. -/
private theorem use_across {X C : Cell} {r : Side} (h : neighbour X r = C) (t : Nat) :
    OnGamma (lapIter t Parity.blank) ⟨C,r.opposite⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨X,r⟩ := by
  subst h
  exact onGamma_cross (lapIter t Parity.blank) ⟨X,r⟩

private theorem count_across {X C : Cell} {r : Side} (h : neighbour X r = C) (t : Nat) :
    countAt t ⟨C,r.opposite⟩ = countAt t ⟨X,r⟩ := by
  subst h
  exact countAt_cross t ⟨X,r⟩

/-- Paired sides are used together. -/
private theorem use_mate {t : Nat} {X : Cell} {x y : Side} (h : (tiling (lapIter t Parity.blank) X).mate x = y) :
    OnGamma (lapIter t Parity.blank) ⟨X,y⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨X,x⟩ := by
  subst h
  exact onGamma_mate (lapIter t Parity.blank) X x

private theorem visit_pos {t : Nat} {X : Cell} {x : Side} (h : OnGamma (lapIter t Parity.blank) ⟨X,x⟩) :
    0 < visitCount (lapIter t Parity.blank) X :=
  Nat.pos_of_ne_zero (fun z => (visitCount_zero_iff _ _).mp z x h)

private theorem count_used {t : Nat} {p : LatticeHalfEdge} (h : OnGamma (lapIter t Parity.blank) p) :
    countAt (t+1) p = countAt t p + 1 := by
  rw [countAt_step, (use_iff t p).mp h]

/-- The counter of a side is constant over an interval of laps that do not use it. -/
private theorem count_const (p : LatticeHalfEdge) (m : Nat) : ∀ n, m ≤ n →
    (∀ t, m ≤ t → t < n → ¬ OnGamma (lapIter t Parity.blank) p) → countAt n p = countAt m p := by
  intro n
  induction n with
  | zero =>
    intro hm _
    rw [show m = 0 by omega]
  | succ n ih =>
    intro hm h
    by_cases g : m = n + 1
    · rw [g]
    · have k := ih (by omega) (fun t a b => h t a (by omega))
      have z := (ind_zero_iff n 0 p).mpr (h n (by omega) (by omega))
      rw [countAt_step, z, k, Nat.add_zero]

/-- The counters of opposite sides add up to the visit total. -/
private theorem count_opposite (t : Nat) (X : Cell) (x : Side) :
    countAt t ⟨X,x⟩ + countAt t ⟨X,x.opposite⟩ = blankVisitTotal t X := by
  have ns := blankVisitTotal_eq_north_add_south t X
  have ew := blankVisitTotal_eq_count t X
  rw [← countAt_eq, ← countAt_eq] at ns
  cases x <;> simp only [Side.opposite] <;> omega

/-! ## Tiles -/

/-- The symbol is odd exactly when the counters of two opposite sides have odd sum. -/
private theorem symbol_odd_iff (t : Nat) (X : Cell) (x : Side) :
    parity (lapIter t Parity.blank X) = 1 ↔ (countAt t ⟨X,x⟩ + countAt t ⟨X,x.opposite⟩) % 2 = 1 := by
  have h := blank_symbol_val_eq_visitTotal_mod_four t X
  rw [count_opposite]
  constructor
  · intro g
    have k : (lapIter t Parity.blank X).val % 2 = 1 := congrArg Fin.val g
    omega
  · intro g
    apply Fin.ext
    show (lapIter t Parity.blank X).val % 2 = 1
    omega

/-- A visit from an odd symbol switches the tile. -/
private theorem tile_switch_odd {t : Nat} {X : Cell} (x : Side) (hv : 0 < visitCount (lapIter t Parity.blank) X)
    (ho : (countAt t ⟨X,x⟩ + countAt t ⟨X,x.opposite⟩) % 2 = 1) :
    tiling (lapIter (t+1) Parity.blank) X = (tiling (lapIter t Parity.blank) X).switch := by
  rw [lapIter_succ']
  apply tiling_lap_of
  rw [exchanged_iff]
  rcases visitCount_cases (lapIter t Parity.blank) X with h | h | h
  · omega
  · exact Or.inl ⟨h, (symbol_odd_iff t X x).mpr ho⟩
  · exact Or.inr h

/-- A double visit switches the tile. -/
private theorem tile_switch_double {t : Nat} {X : Cell} (hv : visitCount (lapIter t Parity.blank) X = 2) :
    tiling (lapIter (t+1) Parity.blank) X = (tiling (lapIter t Parity.blank) X).switch := by
  rw [lapIter_succ']
  exact tiling_lap_of _ _ (exchanged_of_double _ _ hv)

/-- At most one visit, from an even symbol, leaves the tile. -/
private theorem tile_keep_even {t : Nat} {X : Cell} (x : Side) (hv : visitCount (lapIter t Parity.blank) X ≠ 2)
    (he : (countAt t ⟨X,x⟩ + countAt t ⟨X,x.opposite⟩) % 2 = 0) :
    tiling (lapIter (t+1) Parity.blank) X = tiling (lapIter t Parity.blank) X := by
  rw [lapIter_succ']
  apply tiling_lap_of_not
  rw [exchanged_iff]
  rintro (⟨-, h⟩ | h)
  · have := (symbol_odd_iff t X x).mp h
    omega
  · exact hv h

/-- The tile is constant over an interval of laps that do not visit the cell. -/
private theorem tile_const (X : Cell) (m : Nat) : ∀ n, m ≤ n →
    (∀ t, m ≤ t → t < n → visitCount (lapIter t Parity.blank) X = 0) →
    tiling (lapIter n Parity.blank) X = tiling (lapIter m Parity.blank) X := by
  intro n
  induction n with
  | zero =>
    intro hm _
    rw [show m = 0 by omega]
  | succ n ih =>
    intro hm h
    by_cases g : m = n + 1
    · rw [g]
    · rw [← ih (by omega) (fun t a b => h t a (by omega)), lapIter_succ']
      exact tiling_lap_of_not _ _ (not_exchanged_of_zero _ _ (h n (by omega) (by omega)))

/-! ## Exterior cells between the endpoints -/

private theorem exterior_quiet {e a c q : Nat} {X : Cell} {i r : Side} (h : ExteriorVisits e a c q X i r)
    {t : Nat} (h1 : e < t) (h2 : t < q) (ha : t ≠ a) (hc : t ≠ c) : visitCount (lapIter t Parity.blank) X = 0 := by
  apply Classical.byContradiction
  intro g
  rcases (h t h1 h2 (by omega)).1 with k | k
  · exact ha k
  · exact hc k

/-- The inward side is unused strictly between the endpoints. -/
private theorem inward_unused {e a c q : Nat} {X : Cell} {i r : Side} (h : ExteriorVisits e a c q X i r) (hir : i ≠ r)
    {t : Nat} (h1 : e < t) (h2 : t < q) : ¬ OnGamma (lapIter t Parity.blank) ⟨X,i⟩ := by
  intro g
  rcases ((h t h1 h2 (visit_pos g)).2.2 i).mp g with k | k
  · exact i.opposite_ne k.symm
  · exact hir k

/-- If the counter of the inward side is odd at a and X is visited at a, then X pairs the inward side with the side towards C on
lap a+1, and X is not visited at c. -/
private theorem visit_first {e a c q : Nat} {X : Cell} {i r : Side} (h : ExteriorVisits e a c q X i r)
    (hea : e < a) (hac : a < c) (hcq : c < q) (pa : a % 2 = 0) (h1 : i ≠ r) (h2 : i ≠ r.opposite)
    (hodd : countAt a ⟨X,i⟩ % 2 = 1) (hv : 0 < visitCount (lapIter a Parity.blank) X) :
    (tiling (lapIter (a+1) Parity.blank) X).mate i = r ∧ visitCount (lapIter c Parity.blank) X = 0 := by
  have uses := (h a hea (by omega) hv).2.2
  have even := countAt_mod_two_on_gamma a _ ((uses i.opposite).mpr (Or.inl rfl))
  have sw := tile_switch_odd i hv (by omega)
  have hne : (tiling (lapIter a Parity.blank) X).mate i ≠ r := fun g =>
    inward_unused h h1 hea (by omega) ((use_mate g).mp ((uses r).mpr (Or.inr rfl)))
  have new : (tiling (lapIter (a+1) Parity.blank) X).mate i = r := by
    rw [sw]
    exact switch_perp _ i r h1 h2 hne
  refine ⟨new, ?_⟩
  apply Classical.byContradiction
  intro g
  have usesc := (h c (by omega) hcq (by omega)).2.2
  have keep := tile_const X (a+1) c (by omega)
    (fun t x y => exterior_quiet h (by omega) (by omega) (by omega) (by omega))
  rw [← keep] at new
  exact inward_unused h h1 (by omega) hcq ((use_mate new).mp ((usesc r).mpr (Or.inr rfl)))

/-! ## The two tests -/

/-- **Right endpoint test.** Suppose the window data hold and the endpoint condition holds at the odd lap q. If M is not visited at a,
then T is not visited at a. The exclusion of simultaneous pairings at T and C in `EndpointCondition` is a local premise at q; nothing is
assumed about the uses and pairings at e. -/
theorem right_endpoint_test (e a c q : Nat) (M T C : Cell) (i j r s : Side)
    (hw : ExteriorWindow e a c q M T C i j r s)
    (hend : EndpointCondition q M T C i j r s)
    (hmiss : visitCount (lapIter a Parity.blank) M = 0) :
    visitCount (lapIter a Parity.blank) T = 0 := by
  obtain ⟨hea, hac, hcq, -, pa, pc, pq, nM, nT, ir, ir', js, js', rs, rs', vM, vT, vC⟩ := hw
  obtain ⟨uM, uT, mM, hnot⟩ := hend
  obtain ⟨p1, p2⟩ := opposite_perp r s rs rs'
  apply Classical.byContradiction
  intro hT
  have hTa : 0 < visitCount (lapIter a Parity.blank) T := by omega
  have qrM := countAt_mod_two_on_gamma q _ ((use_mate mM).mpr uM)
  -- M is not visited at c
  have hMc : visitCount (lapIter c Parity.blank) M = 0 := by
    apply Classical.byContradiction
    intro g
    have g1 := ((vM c (by omega) hcq (by omega)).2.2 r).mpr (Or.inr rfl)
    have g2 := countAt_mod_two_on_gamma c _ g1
    have g3 := count_used g1
    have g4 := count_const ⟨M,r⟩ (c+1) q (by omega) (fun t x y =>
      (visitCount_zero_iff _ _).mp (exterior_quiet vM (by omega) y (by omega) (by omega)) r)
    omega
  have quietM : ∀ t, a ≤ t → t < q → visitCount (lapIter t Parity.blank) M = 0 := by
    intro t x y
    by_cases g : t = a
    · rw [g]; exact hmiss
    by_cases g' : t = c
    · rw [g']; exact hMc
    exact exterior_quiet vM (by omega) y g g'
  -- T switches at a, misses c and keeps its pairing up to q
  have oddj : countAt a ⟨T,j⟩ % 2 = 1 := by
    have g1 := countAt_mod_two_on_gamma q _ uT
    have g2 := count_const ⟨T,j⟩ a q (by omega) (fun t x y => inward_unused vT js (by omega) y)
    omega
  obtain ⟨newT, hTc⟩ := visit_first vT hea hac hcq pa js js' oddj hTa
  have keepT := tile_const T (a+1) q (by omega) (fun t x y => by
    by_cases g : t = c
    · rw [g]; exact hTc
    exact exterior_quiet vT (by omega) y (by omega) g)
  rw [← keepT] at newT
  -- C uses at a its side towards T and not its side towards M
  have onT : OnGamma (lapIter a Parity.blank) ⟨C,s.opposite⟩ :=
    (use_across nT a).mpr (((vT a hea (by omega) hTa).2.2 s).mpr (Or.inr rfl))
  have offM : ∀ t, a ≤ t → t < q → ¬ OnGamma (lapIter t Parity.blank) ⟨C,r.opposite⟩ := fun t x y g =>
    (visitCount_zero_iff _ _).mp (quietM t x y) r ((use_across nM t).mp g)
  have oddC : ∀ t, a ≤ t → t ≤ q → countAt t ⟨C,r.opposite⟩ % 2 = 1 := by
    intro t x y
    have g1 := count_const ⟨C,r.opposite⟩ t q y (fun k l m => offM k (by omega) m)
    have g2 := count_across nM q
    omega
  have posC := visit_pos onT
  have opp : ∀ t, ind t 0 ⟨C,r⟩ + ind t 0 ⟨C,r.opposite⟩ = visitCount (lapIter t Parity.blank) C := fun t => ind_opp t 0 C r
  have onr : OnGamma (lapIter a Parity.blank) ⟨C,r⟩ := by
    have g1 := (ind_zero_iff a 0 _).mpr (offM a (by omega) (by omega))
    have g2 := opp a
    have g3 := ind_le_one a 0 ⟨C,r⟩
    exact (use_iff a _).mpr (by omega)
  have evenr := countAt_mod_two_on_gamma a _ onr
  have odda := oddC a (by omega) (by omega)
  have sw := tile_switch_odd r posC (by omega)
  have new : (tiling (lapIter (a+1) Parity.blank) C).mate r.opposite = s.opposite := by
    rw [sw]
    exact switch_perp _ _ _ p1 p2 (fun g => offM a (by omega) (by omega) ((use_mate g).mp onT))
  have keep1 := tile_const C (a+1) c (by omega) (fun t x y => vC t (by omega) (by omega) (by omega) (by omega))
  -- at c the symbol of C is even and C is visited at most once
  have oneC : visitCount (lapIter c Parity.blank) C ≠ 2 := fun g =>
    offM c (by omega) hcq ((visitCount_two_iff _ _).mp g r.opposite)
  have evenC : (countAt c ⟨C,r⟩ + countAt c ⟨C,r.opposite⟩) % 2 = 0 := by
    have g1 := oddC c (by omega) (by omega)
    have g2 := count_used onr
    have g3 := count_const ⟨C,r⟩ (a+1) c (by omega) (fun t x y =>
      (visitCount_zero_iff _ _).mp (vC t (by omega) (by omega) (by omega) (by omega)) r)
    omega
  have keep2 := tile_keep_even r oneC evenC
  have keep3 := tile_const C (c+1) q (by omega) (fun t x y => vC t (by omega) y (by omega) (by omega))
  rw [← keep1, ← keep2, ← keep3] at new
  exact hnot ⟨newT, new⟩

/-- **Left endpoint test.** Suppose the window data hold and the endpoint condition holds at the even lap e. If M is not visited at c,
then T is not visited at c. The exclusion of simultaneous pairings at T and C in `EndpointCondition` is a local premise at e; nothing is
assumed about the uses and pairings at q. -/
theorem left_endpoint_test (e a c q : Nat) (M T C : Cell) (i j r s : Side)
    (hw : ExteriorWindow e a c q M T C i j r s)
    (hend : EndpointCondition e M T C i j r s)
    (hmiss : visitCount (lapIter c Parity.blank) M = 0) :
    visitCount (lapIter c Parity.blank) T = 0 := by
  obtain ⟨hea, hac, hcq, pe, pa, pc, -, nM, nT, ir, ir', js, js', rs, rs', vM, vT, vC⟩ := hw
  obtain ⟨uM, uT, mM, hnot⟩ := hend
  obtain ⟨p1, p2⟩ := opposite_perp r s rs rs'
  apply Classical.byContradiction
  intro hT
  have hTc : 0 < visitCount (lapIter c Parity.blank) T := by omega
  -- the counter of j is odd after e
  have oddj : ∀ t, e < t → t < q → countAt t ⟨T,j⟩ % 2 = 1 := by
    intro t x y
    have g1 := countAt_mod_two_on_gamma e _ uT
    have g2 := count_used uT
    have g3 := count_const ⟨T,j⟩ (e+1) t (by omega) (fun k l m => inward_unused vT js (by omega) (by omega))
    omega
  -- T is not visited at a
  have hTa : visitCount (lapIter a Parity.blank) T = 0 := by
    apply Classical.byContradiction
    intro g
    exact hT (visit_first vT hea hac hcq pa js js' (oddj a hea (by omega)) (by omega)).2
  have quietT : ∀ t, e + 1 ≤ t → t < c → visitCount (lapIter t Parity.blank) T = 0 := by
    intro t x y
    by_cases g : t = a
    · rw [g]; exact hTa
    exact exterior_quiet vT (by omega) (by omega) g (by omega)
  have keepT := tile_const T (e+1) c (by omega) quietT
  have usesT := (vT c (by omega) hcq hTc).2.2
  have ons := (usesT s).mpr (Or.inr rfl)
  -- T switches at e, so it pairs j with s there
  have sumT : (countAt e ⟨T,j⟩ + countAt e ⟨T,j.opposite⟩) % 2 = 1 ∨ visitCount (lapIter e Parity.blank) T = 2 := by
    by_cases d : visitCount (lapIter e Parity.blank) T = 2
    · exact Or.inr d
    left
    have g1 := countAt_mod_two_on_gamma e _ uT
    have g2 := countAt_mod_two_on_gamma c _ ((usesT j.opposite).mpr (Or.inl rfl))
    have g3 := count_const ⟨T,j.opposite⟩ (e+1) c (by omega) (fun t x y => (visitCount_zero_iff _ _).mp (quietT t x y) _)
    have g4 := countAt_step e ⟨T,j.opposite⟩
    have g5 : ind e 0 ⟨T,j⟩ + ind e 0 ⟨T,j.opposite⟩ = visitCount (lapIter e Parity.blank) T := ind_opp e 0 T j
    have g6 := (use_iff e _).mp uT
    have g7 := visitCount_le_two (lapIter e Parity.blank) T
    omega
  have swT : tiling (lapIter (e+1) Parity.blank) T = (tiling (lapIter e Parity.blank) T).switch := by
    rcases sumT with g | g
    · exact tile_switch_odd j (visit_pos uT) g
    · exact tile_switch_double g
  have mT : (tiling (lapIter e Parity.blank) T).mate j = s := by
    apply Classical.byContradiction
    intro g
    have k := switch_perp _ j s js js' g
    rw [← swT, ← keepT] at k
    exact inward_unused vT js (by omega) hcq ((use_mate k).mp ons)
  -- C uses both sides at e on different arcs, hence it is visited twice and switches
  have onM : OnGamma (lapIter e Parity.blank) ⟨C,r.opposite⟩ := (use_across nM e).mpr ((use_mate mM).mpr uM)
  have onT : OnGamma (lapIter e Parity.blank) ⟨C,s.opposite⟩ := (use_across nT e).mpr ((use_mate mT).mpr uT)
  have mC : (tiling (lapIter e Parity.blank) C).mate r.opposite ≠ s.opposite := fun g => hnot ⟨mT, g⟩
  have onS : OnGamma (lapIter e Parity.blank) ⟨C,s⟩ := by
    rcases mate_perp (tiling (lapIter e Parity.blank) C) r.opposite s.opposite p1 p2 with g | g
    · exact absurd g mC
    · rw [Side.opposite_involutive] at g
      exact (use_mate g).mpr onM
  have opp : ∀ t, ind t 0 ⟨C,s⟩ + ind t 0 ⟨C,s.opposite⟩ = visitCount (lapIter t Parity.blank) C := fun t => ind_opp t 0 C s
  have twoC : visitCount (lapIter e Parity.blank) C = 2 := by
    rw [← opp e, (use_iff e _).mp onS, (use_iff e _).mp onT]
  have new : (tiling (lapIter (e+1) Parity.blank) C).mate r.opposite = s.opposite := by
    rw [tile_switch_double twoC]
    exact switch_perp _ _ _ p1 p2 mC
  -- C is not visited at a
  have hCa : visitCount (lapIter a Parity.blank) C = 0 := by
    apply Classical.byContradiction
    intro g
    have g1 : ¬ OnGamma (lapIter a Parity.blank) ⟨C,s.opposite⟩ := fun k =>
      (visitCount_zero_iff _ _).mp hTa s ((use_across nT a).mp k)
    have g2 := (ind_zero_iff a 0 _).mpr g1
    have g3 := opp a
    have g4 := ind_le_one a 0 ⟨C,s⟩
    have g5 := countAt_mod_two_on_gamma a _ ((use_iff a ⟨C,s⟩).mpr (by omega))
    have g6 := countAt_mod_two_on_gamma e _ onS
    have g7 := count_used onS
    have g8 := count_const ⟨C,s⟩ (e+1) a (by omega) (fun t x y =>
      (visitCount_zero_iff _ _).mp (vC t (by omega) (by omega) (by omega) (by omega)) s)
    omega
  have keepC := tile_const C (e+1) c (by omega) (fun t x y => by
    by_cases g : t = a
    · rw [g]; exact hCa
    exact vC t (by omega) (by omega) g (by omega))
  -- at c the use of the side towards T forces a use of the side towards M
  rw [← keepC] at new
  exact (visitCount_zero_iff _ _).mp hmiss r ((use_across nM c).mp ((use_mate new).mp ((use_across nT c).mpr ons)))

end TurmiteLean.Highways.PlateauBoundary
