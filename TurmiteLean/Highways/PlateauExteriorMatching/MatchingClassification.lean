import TurmiteLean.SequentialRepairing
import TurmiteLean.Highways.PlateauExteriorMatching.Noncrossing

/-!
# The exterior matchings at gap three: the matching classification for the two inside patterns (new module)

New in the M2 milestone of 2026-12-17 on the exterior first-return matchings at gap three. It formalises, for
arbitrary tilings, paragraphs [3.2], [3.5], [3.7] and [3.8] of the paper audit
`docs/m2_all_odd_support_curve_four_arc_audit.md` (inside pairings, one cycle, Lemma U, Proposition B) and §6 (i.5),
(i.7) and (i.8) of the report `docs/m2_four_arc_reduction_report.md`, paper reasoning until this module. It imports
the sibling module `Noncrossing` and, from the library, `TurmiteLean.SequentialRepairing`; nothing of the return
theory. It changes no existing module.

**The two patterns.** The loop pattern: T is neSw on c and on c + (1,1) and nwSe on c + (1,0) and on c + (0,1), the
tiles of a four-arc loop (`tiles_of_four_arc_loop`). The switched pattern: each of these four tiles switched.

**What is proved,** for an arbitrary tiling T and cell c.
* `interior_pairing_of_loop_pattern` (D1): with the loop pattern the tile mate of the boundary half-edge i is the
  boundary half-edge Q(i); `inner_loop_of_loop_pattern` (D3): the curve of ⟨c, north⟩ is then exactly the loop.
* `interior_pairing_of_switched_pattern` (D2): with the switched pattern the tile mate of the half-edge i and its
  cross partner lie on the loop, and the tile mate of that partner is the half-edge P(i).
* `boundary_single_cycle_of_loop_pattern` (D4), `boundary_single_cycle_of_switched_pattern` (D5): with hT and the
  eight boundary half-edges pairwise connected in T, a nonempty set of indices closed under the exterior matching and
  under the inside pairing (Q, resp. P) contains every index.
* `noncrossing_single_cycle_matching_unique` (D6): for a perfect matching M of the eight indices, noncrossing in
  their linear order, one cycle with Q forces M = P and one cycle with P forces M = Q.
* `exteriorMatching_eq_pairP_of_loop_pattern` (D7) and `exteriorMatching_eq_pairQ_of_switched_pattern` (D8).

**How.** D1, D2: the mate table cell by cell after rewriting the block tiles; `cross_west` and `cross_south` cross
into the cell to the west or south. D3: `loop_cross` and the four tile mates close the loop; the eight steps of the
cycle give the converse. D4, D5: `SequentialRepairing.intermediate_port_connectivity` with T and U both equal to T
(`AgreeOutside T T` holds by `rfl`) turns the connection of two boundary half-edges in T into a path on the sixteen
ports along first-return mates and local tile mates. The set of indices lifts to ports: for the loop pattern the
boundary ports of the set; for the switched pattern also the two inner half-edges of each of its pieces, whose
first-return mate is the immediate return across their side (B1). Induction along the path keeps the lift, and A7
reads the index back. D6: `abstract_interval_closed` and `abstract_outside_closed` (noncrossing) with the tables
`pairQ_interval_closed`, `pairQ_outside_closed`, `pairP_interval_closed` and `pairP_outside_closed` give closed sets
of indices; `pairs_of_single_cycle_Q` and `pairs_of_single_cycle_P` show, by induction on the gap of a pair a < b,
that a pair of M is an adjacent pair of P (resp. of Q, the wraparound pair 0, 7 included), and `pairP_of_adjacent`,
`pairQ_of_adjacent` conclude. The parity of a pair comes out of the induction; no orientation and no statement about
matchings of other sizes is used. D7 and D8 combine D4 or D5 with C1 and D6.

**Inherited, not reproved.** `intermediate_port_connectivity` and `fixedSkeleton` (`SequentialRepairing`);
`AlternatingGraph.Connected` with its constructors (`AlternatingGraph`); `SegmentExtraction.matching`; `Tile.mate`
(`TruchetTiles`); `Configuration.internal`, `Configuration.internal_involutive` and `Configuration.CurveConnected`
(`TilingConnectivity`); `ExchangedCells.global_injective`; `PerfectMatching` (`Matching`); `cross` (`Lattice`);
`FourArcLoop`; A7, A9, B1, B3 and C1 of the sibling modules; from Lean's core library `Int.add_sub_cancel`, `Fin.ext`
and `Classical.byContradiction`, with `decide` for the tables over the indices and `omega` for index arithmetic.

**General.** No turmite, lap or return hypothesis. Nothing here asserts that a configuration with given properties
exists. Still open, and outside this module: question (E) of the audit and P3.
-/

namespace TurmiteLean.Highways.PlateauExteriorMatching
open PlateauFourArcReduction SegmentExtraction

/-- A statement about the eight indices holds when it holds at 0, 1, ..., 7. -/
private theorem fin8_cases (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) : ∀ i : Fin 8, P i := by
  intro i
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact absurd hn (by omega)

/-- Crossing a west side from the cell (a + 1, b) lands on the east side of (a, b). -/
private theorem cross_west (a b : Int) : cross ⟨(a + 1, b), .west⟩ = ⟨(a, b), .east⟩ := by
  show (⟨(a + 1 - 1, b), .east⟩ : LatticeHalfEdge) = ⟨(a, b), .east⟩
  rw [Int.add_sub_cancel]

/-- Crossing a south side from the cell (a, b + 1) lands on the north side of (a, b). -/
private theorem cross_south (a b : Int) : cross ⟨(a, b + 1), .south⟩ = ⟨(a, b), .north⟩ := by
  show (⟨(a, b + 1 - 1), .north⟩ : LatticeHalfEdge) = ⟨(a, b), .north⟩
  rw [Int.add_sub_cancel]

/-- **The inside pairing of the loop pattern.** If T is neSw on `c` and on `c + (1,1)` and nwSe on `c + (1,0)` and
on `c + (0,1)`, the tile mate of each boundary half-edge i is the boundary half-edge Q(i): the four outer tile arcs of
the block join the ports as Q = (23)(45)(67)(81). -/
theorem interior_pairing_of_loop_pattern (T : Configuration) (c : Cell)
    (htiles : T c = .neSw ∧ T (c.1 + 1, c.2 + 1) = .neSw ∧ T (c.1 + 1, c.2) = .nwSe ∧ T (c.1, c.2 + 1) = .nwSe)
    (i : Fin 8) : T.internal (boundaryHalfEdge c i) = boundaryHalfEdge c (pairQ i) := by
  obtain ⟨hc, hd, he, hn⟩ := htiles
  revert i
  apply fin8_cases
  · show (⟨_, (T (c.1, c.2 + 1)).mate .north⟩ : LatticeHalfEdge) = _
    rw [hn]
    rfl
  · show (⟨_, (T (c.1 + 1, c.2 + 1)).mate .north⟩ : LatticeHalfEdge) = _
    rw [hd]
    rfl
  · show (⟨_, (T (c.1 + 1, c.2 + 1)).mate .east⟩ : LatticeHalfEdge) = _
    rw [hd]
    rfl
  · show (⟨_, (T (c.1 + 1, c.2)).mate .east⟩ : LatticeHalfEdge) = _
    rw [he]
    rfl
  · show (⟨_, (T (c.1 + 1, c.2)).mate .south⟩ : LatticeHalfEdge) = _
    rw [he]
    rfl
  · show (⟨_, (T c).mate .south⟩ : LatticeHalfEdge) = _
    rw [hc]
    rfl
  · show (⟨_, (T c).mate .west⟩ : LatticeHalfEdge) = _
    rw [hc]
    rfl
  · show (⟨_, (T (c.1, c.2 + 1)).mate .west⟩ : LatticeHalfEdge) = _
    rw [hn]
    rfl

/-- **The inside pairing of the switched pattern.** If T is nwSe on `c` and on `c + (1,1)` and neSw on `c + (1,0)`
and on `c + (0,1)`, the tile mate of each boundary half-edge i lies on the loop, so does its cross partner, and the
tile mate of that cross partner is the boundary half-edge P(i): each inside piece joins the ports as
P = (12)(34)(56)(78) through two tile arcs and one crossing inside the block. -/
theorem interior_pairing_of_switched_pattern (T : Configuration) (c : Cell)
    (htiles : T c = .nwSe ∧ T (c.1 + 1, c.2 + 1) = .nwSe ∧ T (c.1 + 1, c.2) = .neSw ∧ T (c.1, c.2 + 1) = .neSw)
    (i : Fin 8) :
    FourArcLoop c (T.internal (boundaryHalfEdge c i)) ∧ FourArcLoop c (cross (T.internal (boundaryHalfEdge c i))) ∧
      T.internal (cross (T.internal (boundaryHalfEdge c i))) = boundaryHalfEdge c (pairP i) := by
  obtain ⟨hc, hd, he, hn⟩ := htiles
  revert i
  apply fin8_cases
  · have h₁ : T.internal (boundaryHalfEdge c 0) = ⟨(c.1, c.2 + 1), .east⟩ := by
      show (⟨_, (T (c.1, c.2 + 1)).mate .north⟩ : LatticeHalfEdge) = _
      rw [hn]
      rfl
    rw [h₁]
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), ?_⟩
    show (⟨_, (T (c.1 + 1, c.2 + 1)).mate .west⟩ : LatticeHalfEdge) = _
    rw [hd]
    rfl
  · have h₁ : T.internal (boundaryHalfEdge c 1) = ⟨(c.1 + 1, c.2 + 1), .west⟩ := by
      show (⟨_, (T (c.1 + 1, c.2 + 1)).mate .north⟩ : LatticeHalfEdge) = _
      rw [hd]
      rfl
    rw [h₁, cross_west]
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ?_⟩
    show (⟨_, (T (c.1, c.2 + 1)).mate .east⟩ : LatticeHalfEdge) = _
    rw [hn]
    rfl
  · have h₁ : T.internal (boundaryHalfEdge c 2) = ⟨(c.1 + 1, c.2 + 1), .south⟩ := by
      show (⟨_, (T (c.1 + 1, c.2 + 1)).mate .east⟩ : LatticeHalfEdge) = _
      rw [hd]
      rfl
    rw [h₁, cross_south]
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    show (⟨_, (T (c.1 + 1, c.2)).mate .north⟩ : LatticeHalfEdge) = _
    rw [he]
    rfl
  · have h₁ : T.internal (boundaryHalfEdge c 3) = ⟨(c.1 + 1, c.2), .north⟩ := by
      show (⟨_, (T (c.1 + 1, c.2)).mate .east⟩ : LatticeHalfEdge) = _
      rw [he]
      rfl
    rw [h₁]
    refine ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), ?_⟩
    show (⟨_, (T (c.1 + 1, c.2 + 1)).mate .south⟩ : LatticeHalfEdge) = _
    rw [hd]
    rfl
  · have h₁ : T.internal (boundaryHalfEdge c 4) = ⟨(c.1 + 1, c.2), .west⟩ := by
      show (⟨_, (T (c.1 + 1, c.2)).mate .south⟩ : LatticeHalfEdge) = _
      rw [he]
      rfl
    rw [h₁, cross_west]
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inl rfl), ?_⟩
    show (⟨_, (T c).mate .east⟩ : LatticeHalfEdge) = _
    rw [hc]
    rfl
  · have h₁ : T.internal (boundaryHalfEdge c 5) = ⟨c, .east⟩ := by
      show (⟨_, (T c).mate .south⟩ : LatticeHalfEdge) = _
      rw [hc]
      rfl
    rw [h₁]
    refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
    show (⟨_, (T (c.1 + 1, c.2)).mate .west⟩ : LatticeHalfEdge) = _
    rw [he]
    rfl
  · have h₁ : T.internal (boundaryHalfEdge c 6) = ⟨c, .north⟩ := by
      show (⟨_, (T c).mate .west⟩ : LatticeHalfEdge) = _
      rw [hc]
      rfl
    rw [h₁]
    refine ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
    show (⟨_, (T (c.1, c.2 + 1)).mate .south⟩ : LatticeHalfEdge) = _
    rw [hn]
    rfl
  · have h₁ : T.internal (boundaryHalfEdge c 7) = ⟨(c.1, c.2 + 1), .south⟩ := by
      show (⟨_, (T (c.1, c.2 + 1)).mate .west⟩ : LatticeHalfEdge) = _
      rw [hn]
      rfl
    rw [h₁, cross_south]
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inl rfl, ?_⟩
    show (⟨_, (T (c.1, c.2)).mate .north⟩ : LatticeHalfEdge) = _
    rw [hc]
    rfl

/-- The loop is closed under `cross` (the eight half-edges, four shared sides). -/
private theorem loop_cross (c : Cell) (z : LatticeHalfEdge) (hz : FourArcLoop c z) : FourArcLoop c (cross z) := by
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · rw [cross_west]
    exact Or.inr (Or.inl rfl)
  · rw [cross_south]
    exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · rw [cross_south]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [cross_west]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- **The separate inner loop of the loop pattern.** If T is neSw on `c` and on `c + (1,1)` and nwSe on `c + (1,0)`
and on `c + (0,1)`, the curve of ⟨c, north⟩ in T is exactly the four-arc loop about the north-east corner of `c`: the
four inner tile arcs close up on themselves and meet no boundary port. -/
theorem inner_loop_of_loop_pattern (T : Configuration) (c : Cell)
    (htiles : T c = .neSw ∧ T (c.1 + 1, c.2 + 1) = .neSw ∧ T (c.1 + 1, c.2) = .nwSe ∧ T (c.1, c.2 + 1) = .nwSe)
    (z : LatticeHalfEdge) : T.CurveConnected ⟨c, .north⟩ z ↔ FourArcLoop c z := by
  obtain ⟨hc, hd, he, hn⟩ := htiles
  have i₀ : T.internal ⟨c, .north⟩ = ⟨c, .east⟩ := by
    show (⟨c, (T c).mate .north⟩ : LatticeHalfEdge) = _
    rw [hc]
    rfl
  have i₁ : T.internal ⟨(c.1 + 1, c.2), .west⟩ = ⟨(c.1 + 1, c.2), .north⟩ := by
    show (⟨_, (T (c.1 + 1, c.2)).mate .west⟩ : LatticeHalfEdge) = _
    rw [he]
    rfl
  have i₂ : T.internal ⟨(c.1 + 1, c.2 + 1), .south⟩ = ⟨(c.1 + 1, c.2 + 1), .west⟩ := by
    show (⟨_, (T (c.1 + 1, c.2 + 1)).mate .south⟩ : LatticeHalfEdge) = _
    rw [hd]
    rfl
  have i₃ : T.internal ⟨(c.1, c.2 + 1), .east⟩ = ⟨(c.1, c.2 + 1), .south⟩ := by
    show (⟨_, (T (c.1, c.2 + 1)).mate .east⟩ : LatticeHalfEdge) = _
    rw [hn]
    rfl
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @segment y _ ih => exact loop_cross c y ih
    | @repairing y _ ih =>
      show FourArcLoop c (T.internal y)
      rcases ih with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [i₀]
        exact Or.inr (Or.inl rfl)
      · rw [← i₀, Configuration.internal_involutive]
        exact Or.inl rfl
      · rw [← i₁, Configuration.internal_involutive]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [i₁]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [← i₃, Configuration.internal_involutive]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · rw [i₃]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [i₂]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · rw [← i₂, Configuration.internal_involutive]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · have hR : ∀ y y' : LatticeHalfEdge, T.CurveConnected ⟨c, .north⟩ y → T.internal y = y' →
        T.CurveConnected ⟨c, .north⟩ y' := by
      intro y y' hy e
      rw [← e]
      exact hy.repairing
    have hS : ∀ y y' : LatticeHalfEdge, T.CurveConnected ⟨c, .north⟩ y → cross y = y' →
        T.CurveConnected ⟨c, .north⟩ y' := by
      intro y y' hy e
      rw [← e]
      exact hy.segment
    have k₀ : T.CurveConnected ⟨c, .north⟩ ⟨c, .north⟩ := .refl _
    have k₁ := hR _ _ k₀ i₀
    have k₂ : T.CurveConnected ⟨c, .north⟩ ⟨(c.1 + 1, c.2), .west⟩ := hS _ _ k₁ rfl
    have k₃ := hR _ _ k₂ i₁
    have k₄ : T.CurveConnected ⟨c, .north⟩ ⟨(c.1 + 1, c.2 + 1), .south⟩ := hS _ _ k₃ rfl
    have k₅ := hR _ _ k₄ i₂
    have k₆ : T.CurveConnected ⟨c, .north⟩ ⟨(c.1, c.2 + 1), .east⟩ := hS _ _ k₅ (cross_west c.1 (c.2 + 1))
    have k₇ := hR _ _ k₆ i₃
    intro hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact k₀
    · exact k₁
    · exact k₃
    · exact k₂
    · exact k₇
    · exact k₆
    · exact k₄
    · exact k₅

/-- **One alternating cycle, loop pattern.** Let T have `Terminates` at the block of `c` and the loop pattern (neSw on
`c` and `c + (1,1)`, nwSe on `c + (1,0)` and `c + (0,1)`), and let the eight boundary half-edges be pairwise connected
in T. Then a nonempty set of indices closed under the exterior matching and under Q contains every index: the inside
pairing Q and the exterior matching form a single cycle on the eight ports. -/
theorem boundary_single_cycle_of_loop_pattern (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c))
    (htiles : T c = .neSw ∧ T (c.1 + 1, c.2 + 1) = .neSw ∧ T (c.1 + 1, c.2) = .nwSe ∧ T (c.1, c.2 + 1) = .nwSe)
    (hconn : ∀ i k : Fin 8, T.CurveConnected (boundaryHalfEdge c i) (boundaryHalfEdge c k)) (S : Fin 8 → Prop)
    (hS : ∃ i, S i) (hE : ∀ i, S i → S ((exteriorMatching T c hT).mate i)) (hI : ∀ i, S i → S (pairQ i))
    (i : Fin 8) : S i := by
  obtain ⟨i₀, hi₀⟩ := hS
  have hc := (SequentialRepairing.intermediate_port_connectivity T T (blockCells c) hT (fun _ _ => rfl)
    (boundaryPort c i₀) (boundaryPort c i)).mpr (hconn i₀ i)
  have key : ∀ p : (blockCells c).Port,
      (SequentialRepairing.fixedSkeleton T (blockCells c) hT T).Connected (boundaryPort c i₀) p →
      ∃ j : Fin 8, S j ∧ p = boundaryPort c j := by
    intro p hp
    induction hp with
    | refl => exact ⟨i₀, hi₀, rfl⟩
    | @segment q _ ih =>
      obtain ⟨j, hj, rfl⟩ := ih
      exact ⟨_, hE j hj, exteriorMatching_spec T c hT j⟩
    | @repairing q _ ih =>
      obtain ⟨j, hj, rfl⟩ := ih
      exact ⟨pairQ j, hI j hj, (blockCells c).global_injective (interior_pairing_of_loop_pattern T c htiles j)⟩
  obtain ⟨j, hj, hij⟩ := key _ hc
  rw [boundaryPort_injective c i j hij]
  exact hj

/-- **One alternating cycle, switched pattern.** Let T have `Terminates` at the block of `c` and the switched pattern
(nwSe on `c` and `c + (1,1)`, neSw on `c + (1,0)` and `c + (0,1)`), and let the eight boundary half-edges be pairwise
connected in T. Then a nonempty set of indices closed under the exterior matching and under P contains every index:
the inside pairing P and the exterior matching form a single cycle on the eight ports. -/
theorem boundary_single_cycle_of_switched_pattern (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c))
    (htiles : T c = .nwSe ∧ T (c.1 + 1, c.2 + 1) = .nwSe ∧ T (c.1 + 1, c.2) = .neSw ∧ T (c.1, c.2 + 1) = .neSw)
    (hconn : ∀ i k : Fin 8, T.CurveConnected (boundaryHalfEdge c i) (boundaryHalfEdge c k)) (S : Fin 8 → Prop)
    (hS : ∃ i, S i) (hE : ∀ i, S i → S ((exteriorMatching T c hT).mate i)) (hI : ∀ i, S i → S (pairP i))
    (i : Fin 8) : S i := by
  obtain ⟨i₀, hi₀⟩ := hS
  have hc := (SequentialRepairing.intermediate_port_connectivity T T (blockCells c) hT (fun _ _ => rfl)
    (boundaryPort c i₀) (boundaryPort c i)).mpr (hconn i₀ i)
  have key : ∀ p : (blockCells c).Port,
      (SequentialRepairing.fixedSkeleton T (blockCells c) hT T).Connected (boundaryPort c i₀) p →
      (∃ j : Fin 8, S j ∧ p = boundaryPort c j) ∨
        (∃ j : Fin 8, S j ∧ (blockCells c).global p = T.internal (boundaryHalfEdge c j)) := by
    intro p hp
    induction hp with
    | refl => exact Or.inl ⟨i₀, hi₀, rfl⟩
    | @segment q _ ih =>
      rcases ih with ⟨j, hj, rfl⟩ | ⟨j, hj, hqj⟩
      · exact Or.inl ⟨_, hE j hj, exteriorMatching_spec T c hT j⟩
      · obtain ⟨hl₁, -, hl₃⟩ := interior_pairing_of_switched_pattern T c htiles j
        have hloop : FourArcLoop c ((blockCells c).global q) := by
          rw [hqj]
          exact hl₁
        obtain ⟨q', hq'g, -, -, hmate⟩ := inner_port_immediate_return T c hT q hloop
        refine Or.inr ⟨pairP j, hI j hj, ?_⟩
        show (blockCells c).global ((SegmentExtraction.matching T (blockCells c) hT).mate q) =
          T.internal (boundaryHalfEdge c (pairP j))
        rw [hmate, hq'g, hqj, ← hl₃, Configuration.internal_involutive]
    | @repairing q _ ih =>
      rcases ih with ⟨j, hj, rfl⟩ | ⟨j, hj, hqj⟩
      · exact Or.inr ⟨j, hj, rfl⟩
      · refine Or.inl ⟨j, hj, (blockCells c).global_injective ?_⟩
        show T.internal ((blockCells c).global q) = boundaryHalfEdge c j
        rw [hqj, Configuration.internal_involutive]
  rcases key _ hc with ⟨j, hj, hij⟩ | ⟨j, -, hij⟩
  · rw [boundaryPort_injective c i j hij]
    exact hj
  · exact absurd ((interior_pairing_of_switched_pattern T c htiles j).1)
      (fun h => (not_boundaryPort_iff_fourArcLoop c (boundaryPort c i)).mpr (hij ▸ h) i rfl)

/-- Pairs inside the interval of a pair stay inside it (noncrossing, for an abstract matching). -/
private theorem abstract_interval_closed (M : PerfectMatching (Fin 8))
    (hnc : ∀ i k m s : Fin 8, i < k → k < m → m < s → ¬ (M.mate i = m ∧ M.mate k = s)) (a b j : Fin 8)
    (hab : M.mate a = b) (haj : a < j) (hjb : j < b) : a < M.mate j ∧ M.mate j < b := by
  have hnea : M.mate j ≠ a := by
    intro h
    have h' : M.mate a = j := by rw [← h, M.involutive]
    rw [hab] at h'
    rw [h'] at hjb
    omega
  have hneb : M.mate j ≠ b := by
    intro h
    have h₁ : M.mate b = j := by rw [← h, M.involutive]
    have h₂ : M.mate b = a := by rw [← hab, M.involutive]
    rw [h₁] at h₂
    rw [h₂] at haj
    omega
  have hta : (M.mate j).val ≠ a.val := fun h => hnea (Fin.ext h)
  have htb : (M.mate j).val ≠ b.val := fun h => hneb (Fin.ext h)
  constructor
  · apply Classical.byContradiction
    intro hcon
    have hlt : M.mate j < a := by
      show (M.mate j).val < a.val
      have hcon' : ¬ (a.val < (M.mate j).val) := hcon
      omega
    exact hnc _ a j b hlt haj hjb ⟨M.involutive j, hab⟩
  · apply Classical.byContradiction
    intro hcon
    have hlt : b < M.mate j := by
      show b.val < (M.mate j).val
      have hcon' : ¬ ((M.mate j).val < b.val) := hcon
      omega
    exact hnc a j b _ haj hjb hlt ⟨hab, rfl⟩

/-- Indices outside the closed interval of a pair are matched outside it. -/
private theorem abstract_outside_closed (M : PerfectMatching (Fin 8))
    (hnc : ∀ i k m s : Fin 8, i < k → k < m → m < s → ¬ (M.mate i = m ∧ M.mate k = s)) (a b j : Fin 8)
    (hab : M.mate a = b) (hlt : a < b) (hj : j < a ∨ b < j) : M.mate j < a ∨ b < M.mate j := by
  have hnea : M.mate j ≠ a := by
    intro h
    have h' : M.mate a = j := by rw [← h, M.involutive]
    rw [hab] at h'
    rw [h'] at hj
    rcases hj with h | h <;> omega
  have hneb : M.mate j ≠ b := by
    intro h
    have h₁ : M.mate b = j := by rw [← h, M.involutive]
    have h₂ : M.mate b = a := by rw [← hab, M.involutive]
    rw [h₁] at h₂
    rw [h₂] at hj
    rcases hj with h | h <;> omega
  have hta : (M.mate j).val ≠ a.val := fun h => hnea (Fin.ext h)
  have htb : (M.mate j).val ≠ b.val := fun h => hneb (Fin.ext h)
  apply Classical.byContradiction
  intro hcon
  have hin : a < M.mate j ∧ M.mate j < b := by
    have hcon' : ¬ ((M.mate j).val < a.val ∨ b.val < (M.mate j).val) := hcon
    constructor
    · show a.val < (M.mate j).val
      omega
    · show (M.mate j).val < b.val
      omega
  have hback := abstract_interval_closed M hnc a b (M.mate j) hab hin.1 hin.2
  rw [M.involutive] at hback
  rcases hj with h | h
  · have h' : j.val < a.val := h
    have h'' : a.val < j.val := hback.1
    omega
  · have h' : b.val < j.val := h
    have h'' : j.val < b.val := hback.2
    omega

/-- Q maps the open interval between an even and a larger odd index into itself (a table over the indices). -/
private theorem pairQ_interval_closed : ∀ a b j : Fin 8, a.val % 2 = 0 → b.val % 2 = 1 → a < j → j < b →
    a < pairQ j ∧ pairQ j < b := by
  decide

/-- Q maps the outside of the closed interval between an odd and a larger even index into itself (a table). -/
private theorem pairQ_outside_closed : ∀ a b j : Fin 8, a < b → a.val % 2 = 1 → b.val % 2 = 0 →
    (j < a ∨ b < j) → (pairQ j < a ∨ b < pairQ j) := by
  decide

/-- P maps the open interval between an odd and a larger even index into itself (a table over the indices). -/
private theorem pairP_interval_closed : ∀ a b j : Fin 8, a.val % 2 = 1 → b.val % 2 = 0 → a < j → j < b →
    a < pairP j ∧ pairP j < b := by
  decide

/-- P maps the outside of the closed interval between an even and a larger odd index into itself (a table). -/
private theorem pairP_outside_closed : ∀ a b j : Fin 8, a < b → a.val % 2 = 0 → b.val % 2 = 1 →
    (j < a ∨ b < j) → (pairP j < a ∨ b < pairP j) := by
  decide

/-- An adjacent pair from an even index is a pair of P, read from either end (a table). -/
private theorem pairP_of_adjacent : ∀ a b : Fin 8, b.val = a.val + 1 → a.val % 2 = 0 → pairP a = b ∧ pairP b = a := by
  decide

/-- An adjacent pair from an odd index, or the pair 0, 7, is a pair of Q, read from either end (a table). -/
private theorem pairQ_of_adjacent : ∀ a b : Fin 8, (b.val = a.val + 1 ∧ a.val % 2 = 1) ∨ (a.val = 0 ∧ b.val = 7) →
    pairQ a = b ∧ pairQ b = a := by
  decide

/-- One cycle with Q: every pair a < b of a noncrossing matching is b = a + 1, a even (induction on the gap). -/
private theorem pairs_of_single_cycle_Q (M : PerfectMatching (Fin 8))
    (hnc : ∀ i k m s : Fin 8, i < k → k < m → m < s → ¬ (M.mate i = m ∧ M.mate k = s))
    (hsingle : ∀ S : Fin 8 → Prop, (∃ i, S i) → (∀ i, S i → S (M.mate i)) → (∀ i, S i → S (pairQ i)) → ∀ i, S i) :
    ∀ n : Nat, ∀ a b : Fin 8, a < b → M.mate a = b → b.val - a.val ≤ n → b.val = a.val + 1 ∧ a.val % 2 = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b hab _ hn
    have : a.val < b.val := hab
    omega
  | succ n ih =>
    intro a b hab hm hn
    have hab' : a.val < b.val := hab
    have hb8 : b.val < 8 := b.isLt
    -- an odd start and an even end: the outside is a closed set
    have hoe : ¬ (a.val % 2 = 1 ∧ b.val % 2 = 0) := by
      rintro ⟨ha, hb⟩
      have hall := hsingle (fun j => j < a ∨ b < j) ⟨⟨0, by omega⟩, Or.inl (by show 0 < a.val; omega)⟩
        (fun j hj => abstract_outside_closed M hnc a b j hm hab hj)
        (fun j hj => pairQ_outside_closed a b j hab ha hb hj) a
      rcases hall with h | h
      · have : a.val < a.val := h
        omega
      · have : b.val < a.val := h
        omega
    by_cases hpar : a.val % 2 = b.val % 2
    · -- the same parity: the pairs of a + 1 and of b - 1, by induction
      exfalso
      have hgap : a.val + 2 ≤ b.val := by omega
      obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin 8, j₁.val = a.val + 1 := ⟨⟨a.val + 1, by omega⟩, rfl⟩
      have h₁ := abstract_interval_closed M hnc a b j₁ hm (by show a.val < j₁.val; omega)
        (by show j₁.val < b.val; omega)
      have hne₁ : (M.mate j₁).val ≠ j₁.val := fun h => M.fixedPointFree j₁ (Fin.ext h)
      have hlt₁ : j₁ < M.mate j₁ := by
        show j₁.val < (M.mate j₁).val
        have : a.val < (M.mate j₁).val := h₁.1
        omega
      have r₁ := ih j₁ (M.mate j₁) hlt₁ rfl (by have : (M.mate j₁).val < b.val := h₁.2; omega)
      obtain ⟨j₂, hj₂⟩ : ∃ j₂ : Fin 8, j₂.val = b.val - 1 := ⟨⟨b.val - 1, by omega⟩, rfl⟩
      have h₂ := abstract_interval_closed M hnc a b j₂ hm (by show a.val < j₂.val; omega)
        (by show j₂.val < b.val; omega)
      have hne₂ : (M.mate j₂).val ≠ j₂.val := fun h => M.fixedPointFree j₂ (Fin.ext h)
      have hlt₂ : M.mate j₂ < j₂ := by
        show (M.mate j₂).val < j₂.val
        have : (M.mate j₂).val < b.val := h₂.2
        omega
      have r₂ := ih (M.mate j₂) j₂ hlt₂ (M.involutive j₂) (by have : a.val < (M.mate j₂).val := h₂.1; omega)
      omega
    · -- an even start and an odd end: the open interval is a closed set, so it is empty
      have hae : a.val % 2 = 0 := by omega
      have hbo : b.val % 2 = 1 := by omega
      refine ⟨?_, hae⟩
      apply Classical.byContradiction
      intro hne
      have hall := hsingle (fun j => a < j ∧ j < b) ⟨⟨a.val + 1, by omega⟩,
          by show a.val < a.val + 1; omega, by show a.val + 1 < b.val; omega⟩
        (fun j hj => abstract_interval_closed M hnc a b j hm hj.1 hj.2)
        (fun j hj => pairQ_interval_closed a b j hae hbo hj.1 hj.2) a
      have : a.val < a.val := hall.1
      omega

/-- One cycle with P: every pair a < b is b = a + 1 with a odd, or the pair 0, 7 (induction on the gap). -/
private theorem pairs_of_single_cycle_P (M : PerfectMatching (Fin 8))
    (hnc : ∀ i k m s : Fin 8, i < k → k < m → m < s → ¬ (M.mate i = m ∧ M.mate k = s))
    (hsingle : ∀ S : Fin 8 → Prop, (∃ i, S i) → (∀ i, S i → S (M.mate i)) → (∀ i, S i → S (pairP i)) → ∀ i, S i) :
    ∀ n : Nat, ∀ a b : Fin 8, a < b → M.mate a = b → b.val - a.val ≤ n →
      (b.val = a.val + 1 ∧ a.val % 2 = 1) ∨ (a.val = 0 ∧ b.val = 7) := by
  intro n
  induction n with
  | zero =>
    intro a b hab _ hn
    have : a.val < b.val := hab
    omega
  | succ n ih =>
    intro a b hab hm hn
    have hab' : a.val < b.val := hab
    have hb8 : b.val < 8 := b.isLt
    by_cases hpar : a.val % 2 = b.val % 2
    · -- the same parity: the pairs of a + 1 and of b - 1, by induction
      exfalso
      have hgap : a.val + 2 ≤ b.val := by omega
      obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin 8, j₁.val = a.val + 1 := ⟨⟨a.val + 1, by omega⟩, rfl⟩
      have h₁ := abstract_interval_closed M hnc a b j₁ hm (by show a.val < j₁.val; omega)
        (by show j₁.val < b.val; omega)
      have hne₁ : (M.mate j₁).val ≠ j₁.val := fun h => M.fixedPointFree j₁ (Fin.ext h)
      have hlt₁ : j₁ < M.mate j₁ := by
        show j₁.val < (M.mate j₁).val
        have : a.val < (M.mate j₁).val := h₁.1
        omega
      have r₁ := ih j₁ (M.mate j₁) hlt₁ rfl (by have : (M.mate j₁).val < b.val := h₁.2; omega)
      obtain ⟨j₂, hj₂⟩ : ∃ j₂ : Fin 8, j₂.val = b.val - 1 := ⟨⟨b.val - 1, by omega⟩, rfl⟩
      have h₂ := abstract_interval_closed M hnc a b j₂ hm (by show a.val < j₂.val; omega)
        (by show j₂.val < b.val; omega)
      have hne₂ : (M.mate j₂).val ≠ j₂.val := fun h => M.fixedPointFree j₂ (Fin.ext h)
      have hlt₂ : M.mate j₂ < j₂ := by
        show (M.mate j₂).val < j₂.val
        have : (M.mate j₂).val < b.val := h₂.2
        omega
      have r₂ := ih (M.mate j₂) j₂ hlt₂ (M.involutive j₂) (by have : a.val < (M.mate j₂).val := h₂.1; omega)
      have hlo : a.val < (M.mate j₂).val := h₂.1
      omega
    · by_cases hae : a.val % 2 = 0
      · -- an even start and an odd end: the outside is a closed set, so it is empty
        have hbo : b.val % 2 = 1 := by omega
        refine Or.inr ?_
        apply Classical.byContradiction
        intro hne
        have hex : ∃ j : Fin 8, j < a ∨ b < j := by
          by_cases h0 : a.val = 0
          · exact ⟨⟨7, by omega⟩, Or.inr (by show b.val < 7; omega)⟩
          · exact ⟨⟨0, by omega⟩, Or.inl (by show 0 < a.val; omega)⟩
        have hall := hsingle (fun j => j < a ∨ b < j) hex
          (fun j hj => abstract_outside_closed M hnc a b j hm hab hj)
          (fun j hj => pairP_outside_closed a b j hab hae hbo hj) a
        rcases hall with h | h
        · have : a.val < a.val := h
          omega
        · have : b.val < a.val := h
          omega
      · -- an odd start and an even end: the open interval is a closed set, so it is empty
        have hao : a.val % 2 = 1 := by omega
        have hbe : b.val % 2 = 0 := by omega
        refine Or.inl ⟨?_, hao⟩
        apply Classical.byContradiction
        intro hne
        have hall := hsingle (fun j => a < j ∧ j < b) ⟨⟨a.val + 1, by omega⟩,
            by show a.val < a.val + 1; omega, by show a.val + 1 < b.val; omega⟩
          (fun j hj => abstract_interval_closed M hnc a b j hm hj.1 hj.2)
          (fun j hj => pairP_interval_closed a b j hao hbe hj.1 hj.2) a
        have : a.val < a.val := hall.1
        omega

/-- **Uniqueness of the noncrossing matching with one alternating cycle.** For a perfect matching M of the eight
indices that is noncrossing in their linear order: if M and Q form a single cycle (every nonempty set of indices
closed under M and Q is everything), then M = P; and if M and P form a single cycle, then M = Q. -/
theorem noncrossing_single_cycle_matching_unique (M : PerfectMatching (Fin 8))
    (hnc : ∀ i k m s : Fin 8, i < k → k < m → m < s → ¬ (M.mate i = m ∧ M.mate k = s)) :
    ((∀ S : Fin 8 → Prop, (∃ i, S i) → (∀ i, S i → S (M.mate i)) → (∀ i, S i → S (pairQ i)) → ∀ i, S i) →
        ∀ i, M.mate i = pairP i) ∧
      ((∀ S : Fin 8 → Prop, (∃ i, S i) → (∀ i, S i → S (M.mate i)) → (∀ i, S i → S (pairP i)) → ∀ i, S i) →
        ∀ i, M.mate i = pairQ i) := by
  have hne : ∀ i : Fin 8, (M.mate i).val ≠ i.val := fun i h => M.fixedPointFree i (Fin.ext h)
  constructor
  · intro hsingle i
    have hp := pairs_of_single_cycle_Q M hnc hsingle 8
    by_cases hlt : i < M.mate i
    · obtain ⟨h₁, h₂⟩ := hp i (M.mate i) hlt rfl (by omega)
      exact ((pairP_of_adjacent i (M.mate i) h₁ h₂).1).symm
    · have hlt' : M.mate i < i := by
        show (M.mate i).val < i.val
        have : ¬ (i.val < (M.mate i).val) := hlt
        have := hne i
        omega
      obtain ⟨h₁, h₂⟩ := hp (M.mate i) i hlt' (M.involutive i) (by omega)
      exact ((pairP_of_adjacent (M.mate i) i h₁ h₂).2).symm
  · intro hsingle i
    have hp := pairs_of_single_cycle_P M hnc hsingle 8
    by_cases hlt : i < M.mate i
    · exact ((pairQ_of_adjacent i (M.mate i) (hp i (M.mate i) hlt rfl (by omega))).1).symm
    · have hlt' : M.mate i < i := by
        show (M.mate i).val < i.val
        have : ¬ (i.val < (M.mate i).val) := hlt
        have := hne i
        omega
      exact ((pairQ_of_adjacent (M.mate i) i (hp (M.mate i) i hlt' (M.involutive i) (by omega))).2).symm

/-- **The exterior matching of the loop pattern is P.** Let T have `Terminates` at the block of `c`, the loop pattern
(neSw on `c` and `c + (1,1)`, nwSe on `c + (1,0)` and `c + (0,1)`), and the eight boundary half-edges pairwise
connected in T. Then the exterior matching pairs i with P(i) at every index. -/
theorem exteriorMatching_eq_pairP_of_loop_pattern (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c))
    (htiles : T c = .neSw ∧ T (c.1 + 1, c.2 + 1) = .neSw ∧ T (c.1 + 1, c.2) = .nwSe ∧ T (c.1, c.2 + 1) = .nwSe)
    (hconn : ∀ i k : Fin 8, T.CurveConnected (boundaryHalfEdge c i) (boundaryHalfEdge c k)) (i : Fin 8) :
    (exteriorMatching T c hT).mate i = pairP i :=
  (noncrossing_single_cycle_matching_unique (exteriorMatching T c hT) (exteriorMatching_noncrossing T c hT)).1
    (fun S hS hE hI => boundary_single_cycle_of_loop_pattern T c hT htiles hconn S hS hE hI) i

/-- **The exterior matching of the switched pattern is Q.** Let T have `Terminates` at the block of `c`, the switched
pattern (nwSe on `c` and `c + (1,1)`, neSw on `c + (1,0)` and `c + (0,1)`), and the eight boundary half-edges pairwise
connected in T. Then the exterior matching pairs i with Q(i) at every index. -/
theorem exteriorMatching_eq_pairQ_of_switched_pattern (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c))
    (htiles : T c = .nwSe ∧ T (c.1 + 1, c.2 + 1) = .nwSe ∧ T (c.1 + 1, c.2) = .neSw ∧ T (c.1, c.2 + 1) = .neSw)
    (hconn : ∀ i k : Fin 8, T.CurveConnected (boundaryHalfEdge c i) (boundaryHalfEdge c k)) (i : Fin 8) :
    (exteriorMatching T c hT).mate i = pairQ i :=
  (noncrossing_single_cycle_matching_unique (exteriorMatching T c hT) (exteriorMatching_noncrossing T c hT)).2
    (fun S hS hE hI => boundary_single_cycle_of_switched_pattern T c hT htiles hconn S hS hE hI) i

#print axioms interior_pairing_of_loop_pattern
#print axioms interior_pairing_of_switched_pattern
#print axioms inner_loop_of_loop_pattern
#print axioms boundary_single_cycle_of_loop_pattern
#print axioms boundary_single_cycle_of_switched_pattern
#print axioms noncrossing_single_cycle_matching_unique
#print axioms exteriorMatching_eq_pairP_of_loop_pattern
#print axioms exteriorMatching_eq_pairQ_of_switched_pattern

end TurmiteLean.Highways.PlateauExteriorMatching
