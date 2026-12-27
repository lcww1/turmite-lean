import TurmiteLean.Highways.PlateauExteriorMatching.ExteriorMatching

/-!
# The exterior matchings at gap three: the exterior matching is noncrossing (new module)

New in the M2 milestone of 2026-12-17 on the exterior first-return matchings at gap three. It formalises Lemma N,
paragraph [3.6] of the paper audit `docs/m2_all_odd_support_curve_four_arc_audit.md`, with the repair in §6 (i.8) of
the report `docs/m2_four_arc_reduction_report.md` (the cross partners of the second path), paper reasoning until this
module. It imports the sibling module `ExteriorMatching` only (`CornerPotential` comes through `FourArcLoop`); nothing
of the return theory. It changes no existing module.

**What is proved.** For an arbitrary tiling T, a cell c and hT : `Terminates T (blockCells c)`, with E the exterior
matching `exteriorMatching T c hT` and the indices 0 to 7 in their linear order:
* `exteriorMatching_noncrossing` (C1): i < k < m < s excludes E(i) = m together with E(k) = s.
* `exteriorMatching_interval_closed` (C2): if E(i) = m and i < k < m, then i < E(k) < m.
No plane separation theorem and no noncrossing assumption is used: the separation comes from Lemma V.

**How (C1).** Let π be the first return from the port i to the port m and π′ the one from k to s (B4).
1. μ₀ marks the surviving component of the half-edge of the port i (a classical indicator); by
   `firstReturn_trace_iff` that component is the trace of π. It is the same on z and on `cross z`, and at a cell
   outside the block the same on z and on its tile mate, so every exterior cell sum is 0 for either tile
   (`fin2_cell_neSw`, `fin2_cell_nwSe`), also when π uses both arcs of a cell. In the block it marks exactly the ports
   i and m (`firstReturn_two_ports` with A7) and no inner half-edge.
2. μ₁ (`inner_mark_exists`) gives the four inner sides, on both half-edges of each, the values c–n ↦ 0, c–e ↦ w_c,
   e–d ↦ w_c + w_e and d–n ↦ w_n, w_x the sum of μ₀ at the two boundary half-edges of the block cell x; its three
   marked pairs are closed under `cross` (`pair_cross_iff`) and lie on the loop. With μ = μ₀ + μ₁ the four block cell
   sums vanish (`fin2_cell_c`, `fin2_cell_e`, `fin2_cell_n`, and `fin2_cell_d` with `two_marks_parity`: exactly two of
   the eight ports are marked); this covers the two ports of the pair lying in one cell.
3. `exists_corner_potential` gives f with f (cornerLow z) + f (cornerHigh z) = μ z at every half-edge.
4. Every half-edge of π′ is unmarked: it is outside the component of i (else k would be an end of π), and it is no
   inner half-edge (its block half-edges are the ports k and s; A10). By induction on `SurvivingConnected`
   (`transport_on_surviving`, each step `one_step`, which is `potential_constant_on_unmarked_path` with n = 1) both
   ends of the sides of the ports k and s carry one bit: no full-tiling connectivity of the second pair is used.
5. `perimeter_values` takes at each boundary side its clockwise start corner (the seven shared corners by `rfl` or
   `Int.add_sub_cancel`); from the side k to the side s that value changes exactly once, at m (`chain_flip`, an
   induction on the distance), against step 4.
C2 applies C1 on either side, with the involution of E (`exteriorMatching_interval_closed`).

**Inherited, not reproved.** `cornerLow`, `cornerHigh`, `exists_corner_potential` and
`potential_constant_on_unmarked_path` (`PlateauFourArcReduction.CornerPotential`); `FourArcLoop`; `FirstReturn`,
`SurvivingConnected` with its constructors, `surviving_trans`, `surviving_symm`, `firstReturn_two_ports` and
`firstReturn_connected` (`SegmentExtraction`); `cross` and `cross_involutive` (`Lattice`); `Configuration.internal`
and `Configuration.internal_involutive` (`TilingConnectivity`); `PerfectMatching` (`Matching`); A1, A7, A9 and A10
(`BlockPorts`), B4 (`ExteriorMatching`); from Lean's core library `Classical.propDecidable`,
`Classical.byContradiction`, `ite_eq_left`, `ite_eq_right`, `Int.add_sub_cancel`, `Fin.ext`, `Nat.le_refl` and
`congrArg`, with `decide` for the `Fin 2` tables and the table of two marks, and `omega` for index and coordinate
arithmetic.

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

/-- A `Fin 2` table: a + 0 = a. -/
private theorem fin2_add_zero (a : Fin 2) : a + 0 = a := by
  revert a
  decide

/-- A `Fin 2` table: a + b = 0 gives a = b. -/
private theorem fin2_eq_of_add_eq_zero (a b : Fin 2) (h : a + b = 0) : a = b := by
  revert a b
  decide

/-- A `Fin 2` table: a + b = e gives b = a + e. -/
private theorem fin2_right (a b e : Fin 2) (h : a + b = e) : b = a + e := by
  revert a b e
  decide

/-- A `Fin 2` table: a + b = e gives a = b + e. -/
private theorem fin2_left (a b e : Fin 2) (h : a + b = e) : a = b + e := by
  revert a b e
  decide

/-- A `Fin 2` table: b + 1 differs from b. -/
private theorem fin2_succ_ne (b : Fin 2) : b + 1 ≠ b := by
  revert b
  decide

/-- A `Fin 2` table: the cell sum at `c`. -/
private theorem fin2_cell_c (x y : Fin 2) : (0 + 0) + (0 + (x + y)) + (x + 0) + (y + 0) = 0 := by
  revert x y
  decide

/-- A `Fin 2` table: the cell sum at `c + (1,0)`. -/
private theorem fin2_cell_e (w p q : Fin 2) : (0 + (w + (p + q))) + (p + 0) + (q + 0) + (0 + w) = 0 := by
  revert w p q
  decide

/-- A `Fin 2` table: the cell sum at `c + (0,1)`. -/
private theorem fin2_cell_n (a b : Fin 2) : (a + 0) + (0 + (a + b)) + (0 + 0) + (b + 0) = 0 := by
  revert a b
  decide

/-- A `Fin 2` table: the cell sum at `c + (1,1)`, from the parity of the two marked ports. -/
private theorem fin2_cell_d (a b u v : Fin 2) (h : a + b + u + v = 0) : (a + 0) + (b + 0) + (0 + u) + (0 + v) = 0 := by
  revert a b u v
  decide

/-- A `Fin 2` table: the cell sum outside the block for the tile neSw. -/
private theorem fin2_cell_neSw (a b p q : Fin 2) (h₁ : b = a) (h₂ : q = p) :
    (a + 0) + (b + 0) + (p + 0) + (q + 0) = 0 := by
  revert a b p q
  decide

/-- A `Fin 2` table: the cell sum outside the block for the tile nwSe. -/
private theorem fin2_cell_nwSe (a b p q : Fin 2) (h₁ : q = a) (h₂ : b = p) :
    (a + 0) + (b + 0) + (p + 0) + (q + 0) = 0 := by
  revert a b p q
  decide

/-- Exactly two marked indices have even sum over the eight sides (a table over the indices). -/
private theorem two_marks_parity : ∀ i m : Fin 8, i ≠ m →
    (if (1 : Fin 8) = i ∨ (1 : Fin 8) = m then (1 : Fin 2) else 0) +
      (if (2 : Fin 8) = i ∨ (2 : Fin 8) = m then (1 : Fin 2) else 0) +
      ((if (5 : Fin 8) = i ∨ (5 : Fin 8) = m then (1 : Fin 2) else 0) +
          (if (6 : Fin 8) = i ∨ (6 : Fin 8) = m then (1 : Fin 2) else 0) +
        ((if (3 : Fin 8) = i ∨ (3 : Fin 8) = m then (1 : Fin 2) else 0) +
          (if (4 : Fin 8) = i ∨ (4 : Fin 8) = m then (1 : Fin 2) else 0))) +
      ((if (0 : Fin 8) = i ∨ (0 : Fin 8) = m then (1 : Fin 2) else 0) +
        (if (7 : Fin 8) = i ∨ (7 : Fin 8) = m then (1 : Fin 2) else 0)) = 0 := by
  decide

/-- Two half-edges on different sides differ. -/
private theorem ne_of_side {x y : Cell} {s t : Side} (h : s ≠ t) : (⟨x, s⟩ : LatticeHalfEdge) ≠ ⟨y, t⟩ :=
  fun e => h (congrArg HalfEdge.side e)

/-- Two half-edges whose cells differ in the first coordinate differ. -/
private theorem ne_of_fst {a b a' b' : Int} {s t : Side} (h : a ≠ a') :
    (⟨(a, b), s⟩ : LatticeHalfEdge) ≠ ⟨(a', b'), t⟩ :=
  fun e => h (congrArg (fun z : LatticeHalfEdge => z.cell.1) e)

/-- Two half-edges whose cells differ in the second coordinate differ. -/
private theorem ne_of_snd {a b a' b' : Int} {s t : Side} (h : b ≠ b') :
    (⟨(a, b), s⟩ : LatticeHalfEdge) ≠ ⟨(a', b'), t⟩ :=
  fun e => h (congrArg (fun z : LatticeHalfEdge => z.cell.2) e)

/-- A pair {A, cross A} is closed under `cross`. -/
private theorem pair_cross_iff (A B z : LatticeHalfEdge) (hAB : cross A = B) :
    (cross z = A ∨ cross z = B) ↔ (z = A ∨ z = B) := by
  have hBA : cross B = A := by rw [← hAB, cross_involutive]
  constructor
  · rintro (h | h)
    · exact Or.inr (by rw [← hAB, ← h, cross_involutive])
    · exact Or.inl (by rw [← hBA, ← h, cross_involutive])
  · rintro (rfl | rfl)
    · exact Or.inr hAB
    · exact Or.inl hBA

/-- The mark of the four inner sides: c–n ↦ 0, c–e ↦ wc, e–d ↦ wc + we, d–n ↦ wn, on both half-edges of each side. -/
private theorem inner_mark_exists (c : Cell) (wc we wn : Fin 2) :
    ∃ μ₁ : LatticeHalfEdge → Fin 2, (∀ z, μ₁ (cross z) = μ₁ z) ∧ (∀ z, ¬ FourArcLoop c z → μ₁ z = 0) ∧
      μ₁ ⟨c, .north⟩ = 0 ∧ μ₁ ⟨c, .east⟩ = wc ∧ μ₁ ⟨(c.1 + 1, c.2), .north⟩ = wc + we ∧
      μ₁ ⟨(c.1 + 1, c.2), .west⟩ = wc ∧ μ₁ ⟨(c.1, c.2 + 1), .south⟩ = 0 ∧ μ₁ ⟨(c.1, c.2 + 1), .east⟩ = wn ∧
      μ₁ ⟨(c.1 + 1, c.2 + 1), .south⟩ = wc + we ∧ μ₁ ⟨(c.1 + 1, c.2 + 1), .west⟩ = wn := by
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨μ₁, hA, hB, hC, hO⟩ : ∃ μ₁ : LatticeHalfEdge → Fin 2,
      (∀ z, (z = ⟨(c₁, c₂), .east⟩ ∨ z = ⟨(c₁ + 1, c₂), .west⟩) → μ₁ z = wc) ∧
      (∀ z, ¬ (z = ⟨(c₁, c₂), .east⟩ ∨ z = ⟨(c₁ + 1, c₂), .west⟩) →
        (z = ⟨(c₁ + 1, c₂), .north⟩ ∨ z = ⟨(c₁ + 1, c₂ + 1), .south⟩) → μ₁ z = wc + we) ∧
      (∀ z, ¬ (z = ⟨(c₁, c₂), .east⟩ ∨ z = ⟨(c₁ + 1, c₂), .west⟩) →
        ¬ (z = ⟨(c₁ + 1, c₂), .north⟩ ∨ z = ⟨(c₁ + 1, c₂ + 1), .south⟩) →
        (z = ⟨(c₁, c₂ + 1), .east⟩ ∨ z = ⟨(c₁ + 1, c₂ + 1), .west⟩) → μ₁ z = wn) ∧
      (∀ z, ¬ (z = ⟨(c₁, c₂), .east⟩ ∨ z = ⟨(c₁ + 1, c₂), .west⟩) →
        ¬ (z = ⟨(c₁ + 1, c₂), .north⟩ ∨ z = ⟨(c₁ + 1, c₂ + 1), .south⟩) →
        ¬ (z = ⟨(c₁, c₂ + 1), .east⟩ ∨ z = ⟨(c₁ + 1, c₂ + 1), .west⟩) → μ₁ z = 0) :=
    ⟨fun z => if z = ⟨(c₁, c₂), .east⟩ ∨ z = ⟨(c₁ + 1, c₂), .west⟩ then wc
      else if z = ⟨(c₁ + 1, c₂), .north⟩ ∨ z = ⟨(c₁ + 1, c₂ + 1), .south⟩ then wc + we
      else if z = ⟨(c₁, c₂ + 1), .east⟩ ∨ z = ⟨(c₁ + 1, c₂ + 1), .west⟩ then wn else 0,
     fun _ h => ite_eq_left h,
     fun _ h₁ h₂ => (ite_eq_right h₁).trans (ite_eq_left h₂),
     fun _ h₁ h₂ h₃ => (ite_eq_right h₁).trans ((ite_eq_right h₂).trans (ite_eq_left h₃)),
     fun _ h₁ h₂ h₃ => (ite_eq_right h₁).trans ((ite_eq_right h₂).trans (ite_eq_right h₃))⟩
  refine ⟨μ₁, fun z => ?_, fun z hz => ?_, ?_, hA _ (Or.inl rfl), ?_, hA _ (Or.inr rfl), ?_, ?_, ?_, ?_⟩
  · have p₁ := pair_cross_iff ⟨(c₁, c₂), .east⟩ ⟨(c₁ + 1, c₂), .west⟩ z rfl
    have p₂ := pair_cross_iff ⟨(c₁ + 1, c₂), .north⟩ ⟨(c₁ + 1, c₂ + 1), .south⟩ z rfl
    have p₃ := pair_cross_iff ⟨(c₁, c₂ + 1), .east⟩ ⟨(c₁ + 1, c₂ + 1), .west⟩ z rfl
    by_cases h₁ : z = ⟨(c₁, c₂), .east⟩ ∨ z = ⟨(c₁ + 1, c₂), .west⟩
    · rw [hA _ (p₁.mpr h₁), hA _ h₁]
    · have h₁' : ¬ (cross z = ⟨(c₁, c₂), .east⟩ ∨ cross z = ⟨(c₁ + 1, c₂), .west⟩) := fun h => h₁ (p₁.mp h)
      by_cases h₂ : z = ⟨(c₁ + 1, c₂), .north⟩ ∨ z = ⟨(c₁ + 1, c₂ + 1), .south⟩
      · rw [hB _ h₁' (p₂.mpr h₂), hB _ h₁ h₂]
      · have h₂' : ¬ (cross z = ⟨(c₁ + 1, c₂), .north⟩ ∨ cross z = ⟨(c₁ + 1, c₂ + 1), .south⟩) :=
          fun h => h₂ (p₂.mp h)
        by_cases h₃ : z = ⟨(c₁, c₂ + 1), .east⟩ ∨ z = ⟨(c₁ + 1, c₂ + 1), .west⟩
        · rw [hC _ h₁' h₂' (p₃.mpr h₃), hC _ h₁ h₂ h₃]
        · have h₃' : ¬ (cross z = ⟨(c₁, c₂ + 1), .east⟩ ∨ cross z = ⟨(c₁ + 1, c₂ + 1), .west⟩) :=
            fun h => h₃ (p₃.mp h)
          rw [hO _ h₁' h₂' h₃', hO _ h₁ h₂ h₃]
  · apply hO z
    · rintro (rfl | rfl)
      · exact hz (Or.inr (Or.inl rfl))
      · exact hz (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rintro (rfl | rfl)
      · exact hz (Or.inr (Or.inr (Or.inl rfl)))
      · exact hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · rintro (rfl | rfl)
      · exact hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  · exact hO _ (fun h => h.elim (ne_of_side (by decide)) (ne_of_side (by decide)))
      (fun h => h.elim (ne_of_fst (by omega)) (ne_of_side (by decide)))
      (fun h => h.elim (ne_of_side (by decide)) (ne_of_side (by decide)))
  · exact hB _ (fun h => h.elim (ne_of_side (by decide)) (ne_of_side (by decide))) (Or.inl rfl)
  · exact hO _ (fun h => h.elim (ne_of_side (by decide)) (ne_of_side (by decide)))
      (fun h => h.elim (ne_of_side (by decide)) (ne_of_fst (by omega)))
      (fun h => h.elim (ne_of_side (by decide)) (ne_of_side (by decide)))
  · exact hC _ (fun h => h.elim (ne_of_snd (by omega)) (ne_of_side (by decide)))
      (fun h => h.elim (ne_of_side (by decide)) (ne_of_side (by decide))) (Or.inl rfl)
  · exact hB _ (fun h => h.elim (ne_of_side (by decide)) (ne_of_side (by decide))) (Or.inr rfl)
  · exact hC _ (fun h => h.elim (ne_of_side (by decide)) (ne_of_snd (by omega)))
      (fun h => h.elim (ne_of_side (by decide)) (ne_of_side (by decide))) (Or.inr rfl)

/-- One cross or tile-mate step between unmarked half-edges keeps the value of the low end (from P1 with n = 1). -/
private theorem one_step (μ : LatticeHalfEdge → Fin 2) (f : Cell → Fin 2)
    (hf : ∀ z : LatticeHalfEdge, f (cornerLow z) + f (cornerHigh z) = μ z) (T : Configuration)
    (z z' : LatticeHalfEdge) (hstep : z' = cross z ∨ z' = T.internal z) (hz : μ z = 0) (hz' : μ z' = 0) :
    f (cornerLow z') = f (cornerLow z) ∧ f (cornerHigh z') = f (cornerLow z) := by
  have h := potential_constant_on_unmarked_path μ f hf T (fun t => if t = 0 then z else z') 1
    (fun t ht => by
      obtain rfl : t = 0 := by omega
      exact hstep)
    (fun t ht => by
      by_cases h0 : t = 0
      · subst h0
        exact hz
      · obtain rfl : t = 1 := by omega
        exact hz')
  exact h

/-- Along a surviving connection through unmarked half-edges both ends of every side keep the first low-end value. -/
private theorem transport_on_surviving (T : Configuration) (F : ExchangedCells) (μ : LatticeHalfEdge → Fin 2)
    (f : Cell → Fin 2) (hf : ∀ z : LatticeHalfEdge, f (cornerLow z) + f (cornerHigh z) = μ z) (g : LatticeHalfEdge)
    (hzero : ∀ z : LatticeHalfEdge, SegmentExtraction.SurvivingConnected T F g z → μ z = 0) (z : LatticeHalfEdge)
    (hz : SegmentExtraction.SurvivingConnected T F g z) :
    f (cornerLow z) = f (cornerLow g) ∧ f (cornerHigh z) = f (cornerLow g) := by
  induction hz with
  | refl =>
    exact ⟨rfl, (fin2_eq_of_add_eq_zero _ _ ((hf g).trans (hzero g (.refl g)))).symm⟩
  | @external q hq ih =>
    obtain ⟨h₁, h₂⟩ := one_step μ f hf T q (cross q) (Or.inl rfl) (hzero q hq) (hzero _ hq.external)
    exact ⟨h₁.trans ih.1, h₂.trans ih.1⟩
  | @internal q hq hout ih =>
    obtain ⟨h₁, h₂⟩ :=
      one_step μ f hf T q (T.internal q) (Or.inr rfl) (hzero q hq) (hzero _ (hq.internal hout))
    exact ⟨h₁.trans ih.1, h₂.trans ih.1⟩

/-- The perimeter: a value S j at the clockwise start corner of each boundary side, carried round by the marks. -/
private theorem perimeter_values (c : Cell) (f : Cell → Fin 2) (μb : Fin 8 → Fin 2)
    (hf : ∀ j : Fin 8, f (cornerLow (boundaryHalfEdge c j)) + f (cornerHigh (boundaryHalfEdge c j)) = μb j) :
    ∃ S : Fin 8 → Fin 2, (∀ (a : Fin 8) (h : a.val + 1 < 8), S ⟨a.val + 1, h⟩ = S a + μb a) ∧
      ∀ (j : Fin 8) (v : Fin 2), f (cornerLow (boundaryHalfEdge c j)) = v →
        f (cornerHigh (boundaryHalfEdge c j)) = v → S j = v := by
  have k01 : cornerHigh (boundaryHalfEdge c 0) = cornerLow (boundaryHalfEdge c 1) := by
    show ((c.1, c.2 + 1) : Cell) = (c.1 + 1 - 1, c.2 + 1)
    rw [Int.add_sub_cancel]
  have k12 : cornerHigh (boundaryHalfEdge c 1) = cornerHigh (boundaryHalfEdge c 2) := rfl
  have k23 : cornerLow (boundaryHalfEdge c 2) = cornerHigh (boundaryHalfEdge c 3) := by
    show ((c.1 + 1, c.2 + 1 - 1) : Cell) = (c.1 + 1, c.2)
    rw [Int.add_sub_cancel]
  have k34 : cornerLow (boundaryHalfEdge c 3) = cornerHigh (boundaryHalfEdge c 4) := rfl
  have k45 : cornerLow (boundaryHalfEdge c 4) = cornerHigh (boundaryHalfEdge c 5) := by
    show ((c.1 + 1 - 1, c.2 - 1) : Cell) = (c.1, c.2 - 1)
    rw [Int.add_sub_cancel]
  have k56 : cornerLow (boundaryHalfEdge c 5) = cornerLow (boundaryHalfEdge c 6) := rfl
  have k67 : cornerHigh (boundaryHalfEdge c 6) = cornerLow (boundaryHalfEdge c 7) := by
    show ((c.1 - 1, c.2) : Cell) = (c.1 - 1, c.2 + 1 - 1)
    rw [Int.add_sub_cancel]
  refine ⟨fun j => if j.val < 2 ∨ 5 < j.val then f (cornerLow (boundaryHalfEdge c j))
      else f (cornerHigh (boundaryHalfEdge c j)), ?_, ?_⟩
  · apply fin8_cases <;> intro h
    · show f (cornerLow (boundaryHalfEdge c 1)) = f (cornerLow (boundaryHalfEdge c 0)) + μb 0
      rw [← k01]
      exact fin2_right _ _ _ (hf 0)
    · show f (cornerHigh (boundaryHalfEdge c 2)) = f (cornerLow (boundaryHalfEdge c 1)) + μb 1
      rw [← k12]
      exact fin2_right _ _ _ (hf 1)
    · show f (cornerHigh (boundaryHalfEdge c 3)) = f (cornerHigh (boundaryHalfEdge c 2)) + μb 2
      rw [← k23]
      exact fin2_left _ _ _ (hf 2)
    · show f (cornerHigh (boundaryHalfEdge c 4)) = f (cornerHigh (boundaryHalfEdge c 3)) + μb 3
      rw [← k34]
      exact fin2_left _ _ _ (hf 3)
    · show f (cornerHigh (boundaryHalfEdge c 5)) = f (cornerHigh (boundaryHalfEdge c 4)) + μb 4
      rw [← k45]
      exact fin2_left _ _ _ (hf 4)
    · show f (cornerLow (boundaryHalfEdge c 6)) = f (cornerHigh (boundaryHalfEdge c 5)) + μb 5
      rw [← k56]
      exact fin2_left _ _ _ (hf 5)
    · show f (cornerLow (boundaryHalfEdge c 7)) = f (cornerLow (boundaryHalfEdge c 6)) + μb 6
      rw [← k67]
      exact fin2_right _ _ _ (hf 6)
    · exact absurd h (by decide)
  · intro j v h₁ h₂
    show (if j.val < 2 ∨ 5 < j.val then f (cornerLow (boundaryHalfEdge c j))
      else f (cornerHigh (boundaryHalfEdge c j))) = v
    split
    · exact h₁
    · exact h₂

/-- From the side k to the side s, with only the side m marked between them, the start value changes once. -/
private theorem chain_flip (S : Fin 8 → Fin 2) (i k m s : Fin 8) (hik : i < k) (hkm : k < m) (hms : m < s)
    (hS : ∀ (a : Fin 8) (h : a.val + 1 < 8), S ⟨a.val + 1, h⟩ = S a + (if a = i ∨ a = m then 1 else 0)) :
    S s = S k + 1 := by
  have hik' : i.val < k.val := hik
  have hkm' : k.val < m.val := hkm
  have hms' : m.val < s.val := hms
  have hs8 : s.val < 8 := s.isLt
  have step : ∀ a b : Fin 8, b.val = a.val + 1 → S b = S a + (if a = i ∨ a = m then 1 else 0) := by
    intro a b hb
    have e : b = ⟨a.val + 1, by omega⟩ := Fin.ext hb
    rw [e]
    exact hS a (by omega)
  have unmarked : ∀ a : Fin 8, a.val ≠ i.val → a.val ≠ m.val → (if a = i ∨ a = m then (1 : Fin 2) else 0) = 0 := by
    intro a h₁ h₂
    apply ite_eq_right
    rintro (h | h)
    · exact h₁ (congrArg Fin.val h)
    · exact h₂ (congrArg Fin.val h)
  have claim₁ : ∀ d : Nat, ∀ a : Fin 8, a.val = k.val + d → a.val ≤ m.val → S a = S k := by
    intro d
    induction d with
    | zero =>
      intro a ha _
      have e : a = k := Fin.ext (by omega)
      rw [e]
    | succ d ih =>
      intro a ha ham
      obtain ⟨a', ha'⟩ : ∃ a' : Fin 8, a'.val = k.val + d := ⟨⟨k.val + d, by omega⟩, rfl⟩
      rw [step a' a (by omega), unmarked a' (by omega) (by omega), fin2_add_zero]
      exact ih a' ha' (by omega)
  have claim₂ : ∀ d : Nat, ∀ a : Fin 8, a.val = m.val + 1 + d → S a = S k + 1 := by
    intro d
    induction d with
    | zero =>
      intro a ha
      rw [step m a (by omega), ite_eq_left (Or.inr rfl), claim₁ (m.val - k.val) m (by omega) (Nat.le_refl _)]
    | succ d ih =>
      intro a ha
      obtain ⟨a', ha'⟩ : ∃ a' : Fin 8, a'.val = m.val + 1 + d := ⟨⟨m.val + 1 + d, by omega⟩, rfl⟩
      rw [step a' a (by omega), unmarked a' (by omega) (by omega), fin2_add_zero]
      exact ih a' ha'
  exact claim₂ (s.val - m.val - 1) s (by omega)

/-- **The exterior matching is noncrossing.** For any tiling T with `Terminates` at the block of `c` and indices
i < k < m < s in the linear order 0 to 7 of the boundary ports, the exterior matching does not pair i with m and k
with s at once. -/
theorem exteriorMatching_noncrossing (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c)) (i k m s : Fin 8) (hik : i < k) (hkm : k < m)
    (hms : m < s) :
    ¬ ((exteriorMatching T c hT).mate i = m ∧ (exteriorMatching T c hT).mate k = s) := by
  rintro ⟨him, hks⟩
  obtain ⟨n, hn⟩ := (exteriorMatching_mate_iff_segment T c hT i m).mp him
  obtain ⟨n', hn'⟩ := (exteriorMatching_mate_iff_segment T c hT k s).mp hks
  have hki : k ≠ i := fun h => by rw [h] at hik; omega
  have hkm₀ : k ≠ m := fun h => by rw [h] at hkm; omega
  have him₀ : i ≠ m := fun h => by rw [h] at hik; omega
  -- the surviving component of the first pair and its mark
  have F₁ : ∀ z : LatticeHalfEdge, SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) (cross z) ↔
      SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) z := fun z =>
    ⟨fun h => by
      have h' := h.external
      rwa [cross_involutive] at h',
     fun h => h.external⟩
  have F₂ : ∀ z : LatticeHalfEdge, ¬ (blockCells c).Contains z.cell →
      (SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) (T.internal z) ↔
        SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) z) := fun z hz =>
    ⟨fun h => by
      have h' := h.internal hz
      rwa [Configuration.internal_involutive] at h',
     fun h => h.internal hz⟩
  have F₃ : ∀ j : Fin 8, SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) (boundaryHalfEdge c j) ↔
      (j = i ∨ j = m) := by
    intro j
    constructor
    · intro h
      rcases (firstReturn_two_ports T (blockCells c) hn (boundaryPort c j)).mp h with h | h
      · exact Or.inl (boundaryPort_injective c j i h)
      · exact Or.inr (boundaryPort_injective c j m h)
    · rintro (rfl | rfl)
      · exact .refl _
      · exact firstReturn_connected T (blockCells c) hn
  have F₄ : ∀ z : LatticeHalfEdge, FourArcLoop c z →
      ¬ SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) z := by
    intro z hz h
    obtain ⟨p, hpz, hpn⟩ := (fourArcLoop_iff_inner_port c z).mp hz
    subst hpz
    rcases (firstReturn_two_ports T (blockCells c) hn p).mp h with h | h
    · exact hpn i h
    · exact hpn m h
  obtain ⟨μ₀, hμ₀₁, hμ₀₀⟩ : ∃ μ₀ : LatticeHalfEdge → Fin 2,
      (∀ z, SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) z → μ₀ z = 1) ∧
      (∀ z, ¬ SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) z → μ₀ z = 0) :=
    ⟨fun z => @ite _ (SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) z) (Classical.propDecidable _) 1 0,
     fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
  have hμ₀iff : ∀ z z' : LatticeHalfEdge, (SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) z ↔
      SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) z') → μ₀ z = μ₀ z' := by
    intro z z' h
    by_cases hz : SurvivingConnected T (blockCells c) (boundaryHalfEdge c i) z
    · rw [hμ₀₁ z hz, hμ₀₁ z' (h.mp hz)]
    · rw [hμ₀₀ z hz, hμ₀₀ z' (fun h' => hz (h.mpr h'))]
  have hμb : ∀ j : Fin 8, μ₀ (boundaryHalfEdge c j) = if j = i ∨ j = m then 1 else 0 := by
    intro j
    by_cases hj : j = i ∨ j = m
    · rw [ite_eq_left hj, hμ₀₁ _ ((F₃ j).mpr hj)]
    · rw [ite_eq_right hj, hμ₀₀ _ (fun h => hj ((F₃ j).mp h))]
  -- the inner sides, the total mark and its potential
  obtain ⟨μ₁, hμ₁cross, hμ₁₀, v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇⟩ := inner_mark_exists c
    (μ₀ (boundaryHalfEdge c 5) + μ₀ (boundaryHalfEdge c 6)) (μ₀ (boundaryHalfEdge c 3) + μ₀ (boundaryHalfEdge c 4))
    (μ₀ (boundaryHalfEdge c 0) + μ₀ (boundaryHalfEdge c 7))
  obtain ⟨μ, hμ⟩ : ∃ μ : LatticeHalfEdge → Fin 2, ∀ z, μ z = μ₀ z + μ₁ z := ⟨fun z => μ₀ z + μ₁ z, fun _ => rfl⟩
  have hbnl : ∀ j : Fin 8, ¬ FourArcLoop c (boundaryHalfEdge c j) := fun j h =>
    (not_boundaryPort_iff_fourArcLoop c (boundaryPort c j)).mpr h j rfl
  have hout : ∀ z : LatticeHalfEdge, ¬ (blockCells c).Contains z.cell → ¬ FourArcLoop c z := by
    intro z hz hl
    obtain ⟨p, hpz, -⟩ := (fourArcLoop_iff_inner_port c z).mp hl
    apply hz
    rw [← hpz]
    exact p.cell.property
  have hcross : ∀ z : LatticeHalfEdge, μ (cross z) = μ z := by
    intro z
    rw [hμ, hμ, hμ₁cross z, hμ₀iff (cross z) z (F₁ z)]
  have hpar : μ₀ (boundaryHalfEdge c 1) + μ₀ (boundaryHalfEdge c 2) +
      ((μ₀ (boundaryHalfEdge c 5) + μ₀ (boundaryHalfEdge c 6)) +
        (μ₀ (boundaryHalfEdge c 3) + μ₀ (boundaryHalfEdge c 4))) +
      (μ₀ (boundaryHalfEdge c 0) + μ₀ (boundaryHalfEdge c 7)) = 0 := by
    rw [hμb 0, hμb 1, hμb 2, hμb 3, hμb 4, hμb 5, hμb 6, hμb 7]
    exact two_marks_parity i m him₀
  -- the inner mark vanishes at the eight boundary half-edges, the first mark at the eight inner ones
  have u₀ : μ₁ ⟨(c.1, c.2 + 1), .north⟩ = 0 := hμ₁₀ _ (hbnl 0)
  have u₁ : μ₁ ⟨(c.1 + 1, c.2 + 1), .north⟩ = 0 := hμ₁₀ _ (hbnl 1)
  have u₂ : μ₁ ⟨(c.1 + 1, c.2 + 1), .east⟩ = 0 := hμ₁₀ _ (hbnl 2)
  have u₃ : μ₁ ⟨(c.1 + 1, c.2), .east⟩ = 0 := hμ₁₀ _ (hbnl 3)
  have u₄ : μ₁ ⟨(c.1 + 1, c.2), .south⟩ = 0 := hμ₁₀ _ (hbnl 4)
  have u₅ : μ₁ ⟨c, .south⟩ = 0 := hμ₁₀ _ (hbnl 5)
  have u₆ : μ₁ ⟨c, .west⟩ = 0 := hμ₁₀ _ (hbnl 6)
  have u₇ : μ₁ ⟨(c.1, c.2 + 1), .west⟩ = 0 := hμ₁₀ _ (hbnl 7)
  have z₀ : μ₀ ⟨c, .north⟩ = 0 := hμ₀₀ _ (F₄ _ (Or.inl rfl))
  have z₁ : μ₀ ⟨c, .east⟩ = 0 := hμ₀₀ _ (F₄ _ (Or.inr (Or.inl rfl)))
  have z₂ : μ₀ ⟨(c.1 + 1, c.2), .north⟩ = 0 := hμ₀₀ _ (F₄ _ (Or.inr (Or.inr (Or.inl rfl))))
  have z₃ : μ₀ ⟨(c.1 + 1, c.2), .west⟩ = 0 := hμ₀₀ _ (F₄ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have z₄ : μ₀ ⟨(c.1, c.2 + 1), .south⟩ = 0 :=
    hμ₀₀ _ (F₄ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have z₅ : μ₀ ⟨(c.1, c.2 + 1), .east⟩ = 0 :=
    hμ₀₀ _ (F₄ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have z₆ : μ₀ ⟨(c.1 + 1, c.2 + 1), .south⟩ = 0 :=
    hμ₀₀ _ (F₄ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have z₇ : μ₀ ⟨(c.1 + 1, c.2 + 1), .west⟩ = 0 :=
    hμ₀₀ _ (F₄ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  have hcell : ∀ x : Cell, μ ⟨x, .north⟩ + μ ⟨x, .east⟩ + μ ⟨x, .south⟩ + μ ⟨x, .west⟩ = 0 := by
    intro x
    rw [hμ, hμ, hμ, hμ]
    by_cases hx : (blockCells c).Contains x
    · rcases (blockCells_contains_iff c x).mp hx with rfl | rfl | rfl | rfl
      · rw [v₀, v₁, u₅, u₆, z₀, z₁]
        exact fin2_cell_c _ _
      · rw [v₂, v₃, u₃, u₄, z₂, z₃]
        exact fin2_cell_e _ _ _
      · rw [v₅, v₄, u₀, u₇, z₄, z₅]
        exact fin2_cell_n _ _
      · rw [v₆, v₇, u₁, u₂, z₆, z₇]
        exact fin2_cell_d _ _ _ _ hpar
    · rw [hμ₁₀ _ (hout _ hx), hμ₁₀ _ (hout _ hx), hμ₁₀ _ (hout _ hx), hμ₁₀ _ (hout _ hx)]
      have hmate : ∀ s : Side, μ₀ ⟨x, (T x).mate s⟩ = μ₀ ⟨x, s⟩ := fun s => hμ₀iff _ _ (F₂ ⟨x, s⟩ hx)
      revert hmate
      cases T x
      · intro hmate
        exact fin2_cell_neSw _ _ _ _ (hmate .north) (hmate .south)
      · intro hmate
        exact fin2_cell_nwSe _ _ _ _ (hmate .north) (hmate .south)
  obtain ⟨f, hf⟩ := exists_corner_potential μ hcross hcell
  -- the second pair is unmarked, and transports one bit from the port k to the port s
  have hzero : ∀ z : LatticeHalfEdge, SurvivingConnected T (blockCells c) (boundaryHalfEdge c k) z → μ z = 0 := by
    intro z hz
    have h₀ : μ₀ z = 0 := by
      apply hμ₀₀ z
      intro h
      rcases (F₃ k).mp (surviving_trans T (blockCells c) h (surviving_symm T (blockCells c) hz)) with h₁ | h₁
      · exact hki h₁
      · exact hkm₀ h₁
    have h₁ : μ₁ z = 0 := by
      apply hμ₁₀ z
      intro hl
      obtain ⟨p, hpz, hpn⟩ := (fourArcLoop_iff_inner_port c z).mp hl
      subst hpz
      rcases (firstReturn_two_ports T (blockCells c) hn' p).mp hz with h | h
      · exact hpn k h
      · exact hpn s h
    rw [hμ, h₀, h₁]
    rfl
  have htr := transport_on_surviving T (blockCells c) μ f hf (boundaryHalfEdge c k) hzero
  have hks' : SurvivingConnected T (blockCells c) (boundaryHalfEdge c k) (boundaryHalfEdge c s) :=
    firstReturn_connected T (blockCells c) hn'
  -- round the perimeter
  have hfb : ∀ j : Fin 8, f (cornerLow (boundaryHalfEdge c j)) + f (cornerHigh (boundaryHalfEdge c j)) =
      if j = i ∨ j = m then 1 else 0 := by
    intro j
    rw [hf, hμ, hμb j, hμ₁₀ _ (hbnl j), fin2_add_zero]
  obtain ⟨S, hS, hSv⟩ := perimeter_values c f _ hfb
  have hSk : S k = f (cornerLow (boundaryHalfEdge c k)) :=
    hSv k _ rfl (htr _ (.refl _)).2
  have hSs : S s = f (cornerLow (boundaryHalfEdge c k)) :=
    hSv s _ (htr _ hks').1 (htr _ hks').2
  have hflip := chain_flip S i k m s hik hkm hms hS
  rw [hSk, hSs] at hflip
  exact fin2_succ_ne _ hflip.symm

/-- **The interval form of noncrossing.** If the exterior matching pairs i with m and i < k < m, then the mate of k
lies strictly between i and m. -/
theorem exteriorMatching_interval_closed (T : Configuration) (c : Cell)
    (hT : SegmentExtraction.Terminates T (blockCells c)) (i k m : Fin 8)
    (him : (exteriorMatching T c hT).mate i = m) (hik : i < k) (hkm : k < m) :
    i < (exteriorMatching T c hT).mate k ∧ (exteriorMatching T c hT).mate k < m := by
  have hnei : (exteriorMatching T c hT).mate k ≠ i := by
    intro h
    have h' : (exteriorMatching T c hT).mate i = k := by
      rw [← h, (exteriorMatching T c hT).involutive]
    rw [him] at h'
    rw [h'] at hkm
    omega
  have hnem : (exteriorMatching T c hT).mate k ≠ m := by
    intro h
    have h₁ : (exteriorMatching T c hT).mate m = k := by
      rw [← h, (exteriorMatching T c hT).involutive]
    have h₂ : (exteriorMatching T c hT).mate m = i := by
      rw [← him, (exteriorMatching T c hT).involutive]
    rw [h₁] at h₂
    rw [h₂] at hik
    omega
  have hti : ((exteriorMatching T c hT).mate k).val ≠ i.val := fun h => hnei (Fin.ext h)
  have htm : ((exteriorMatching T c hT).mate k).val ≠ m.val := fun h => hnem (Fin.ext h)
  constructor
  · apply Classical.byContradiction
    intro hcon
    have hlt : (exteriorMatching T c hT).mate k < i := by
      show ((exteriorMatching T c hT).mate k).val < i.val
      have hcon' : ¬ (i.val < ((exteriorMatching T c hT).mate k).val) := hcon
      omega
    exact exteriorMatching_noncrossing T c hT _ i k m hlt hik hkm
      ⟨(exteriorMatching T c hT).involutive k, him⟩
  · apply Classical.byContradiction
    intro hcon
    have hlt : m < (exteriorMatching T c hT).mate k := by
      show m.val < ((exteriorMatching T c hT).mate k).val
      have hcon' : ¬ (((exteriorMatching T c hT).mate k).val < m.val) := hcon
      omega
    exact exteriorMatching_noncrossing T c hT i k m _ hik hkm hlt ⟨him, rfl⟩

#print axioms exteriorMatching_noncrossing
#print axioms exteriorMatching_interval_closed

end TurmiteLean.Highways.PlateauExteriorMatching
