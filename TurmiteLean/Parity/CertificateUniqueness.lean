import TurmiteLean.Parity.ComponentToggle

/-!
# Certificate uniqueness for a fixed symbol field and origin label

For two certificates of ONE symbol field σ with ONE origin label o — an arbitrary o, and visited sets that may
differ — the label functions are equal (`Certificate.τ_unique`; the statement of Lemma U of
`docs/m6_current_data_determination_report.md`, §5.2). The proof follows the commissioned route, each step derived
from the certificate fields alone:

* `labels_cell_constant`: the difference d q := τ₁ q + τ₂ q of two label functions that are constant along the tile
  arcs of `tiling σ` and satisfy the cell equation of σ agrees on both arcs of every cell — on the mate side by arc
  constancy, on a side of the other arc because both cell equations give τᵢ⟨x, s⟩ + τᵢ⟨x, u⟩ = parity (σ x)
  (`labels_cell_equation_arcs`) — hence on every side of the cell;
* `labels_neighbour_constant`: with cross consistency, d propagates across the physical edge on side s of x to
  every side of `neighbour x s`;
* `cell_reach`: the lattice connectivity step, proved explicitly — a cell predicate that holds at (0, 0) and is
  preserved by every neighbour step holds at every cell (runs along the two axes by induction on their length,
  `cell_reach_east`, `cell_reach_west`, `cell_reach_north`, `cell_reach_south`, with `Int.eq_nat_or_neg`); no
  connectivity premise is assumed;
* `labels_unique`: d vanishes on the four sides of (0, 0), whose south side is the axis edge carrying o in both
  labellings (o + o = 0), hence everywhere; so the labels are equal.

Not used: finiteness, reflection invariance, block alignment, actual history, reachability, and the visited set —
`unvisited_zero` is never invoked, so `τ_unique` takes two separate visited-set parameters V₁, V₂.

**Full-field sufficiency, not necessity.** Uniqueness shows that the full symbol field σ, with the origin label,
determines every certificate label. It does NOT show that recovering the full field is necessary for recovering a
requested label: nothing here bounds which data a label requires.

**Certificate-level consequences for the reviewed twin.** For a certificate C and a component satisfying
`StageAnchorFree`, the toggled field differs from σ (`toggleComponent_ne`): were it σ, the labels C.τ and
`toggledLabels C p` would both satisfy the hypotheses of `labels_unique` for σ, yet they differ at p. Hence the
one-arc toggle set is nonempty (`exists_oneArcOn`). Nothing here asserts that the twin is a reachable return,
occurs on R or can be recovered operationally.
-/

namespace TurmiteLean.Parity

/-! ## Parity identities (finite tables) -/

/-- Two parities with sum zero are equal (a four-case table). -/
theorem parity_eq_of_add_eq_zero {a b : Parity} (h : a + b = 0) : a = b := by
  revert a b; decide

/-- Rearranging an equality of two sums (a sixteen-case table). -/
theorem parity_add_swap_of_eq {a b c d : Parity} (h : a + b = c + d) : a + c = b + d := by
  revert a b c d; decide

/-- Adding one changes a parity (a two-case table). -/
theorem parity_add_one_ne (a : Parity) : a + 1 ≠ a := by
  revert a; decide

open Classical

/-! ## The difference of two label functions on one cell -/

section Labels
variable {σ : SymbolField}

/-- A side's label is the label of the entry side on its arc, for any label function constant along the tile arcs
of `tiling σ` (the labels-only form of the reviewed `Certificate.label_arcEntry`). -/
theorem labels_arcEntry {τ : Labels} (harc : ∀ p, τ ((tiling σ).internal p) = τ p) (x : Cell) (s : Side) :
    τ ⟨x, s⟩ = τ ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ := by
  rcases arcEntry_mem (oddColour x) (tiling σ x) s with h | h
  · rw [h]
  · rw [h]
    exact (harc ⟨x, s⟩).symm

/-- The cell equation for any two sides on different arcs, for a label function constant along the tile arcs of
`tiling σ` and satisfying the cell equation of σ on the entry sides (the labels-only form of the reviewed
`Certificate.cell_equation_arcs`). -/
theorem labels_cell_equation_arcs {τ : Labels} (harc : ∀ p, τ ((tiling σ).internal p) = τ p)
    (hcell : ∀ x, parity (σ x) = τ ⟨x, (entryPair (oddColour x)).1⟩ + τ ⟨x, (entryPair (oddColour x)).2⟩)
    (x : Cell) (s u : Side) (hu : u ≠ s) (hm : u ≠ (tiling σ x).mate s) :
    parity (σ x) = τ ⟨x, s⟩ + τ ⟨x, u⟩ := by
  rw [labels_arcEntry harc x s, labels_arcEntry harc x u, hcell x]
  rcases arcEntry_pair (oddColour x) (tiling σ x) s u hu hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, parity_add_comm]

/-- **The difference agrees on both arcs of every cell, hence on every side.** For two label functions constant
along the tile arcs of `tiling σ` and satisfying the cell equation of σ, the sum τ₁ + τ₂ (their difference modulo 2)
takes one value on the four sides of each cell: on the mate side of s by arc constancy, and on a side u of the
other arc because both cell equations give τᵢ⟨x, s⟩ + τᵢ⟨x, u⟩ = parity (σ x). -/
theorem labels_cell_constant {τ₁ τ₂ : Labels} (h₁arc : ∀ p, τ₁ ((tiling σ).internal p) = τ₁ p)
    (h₂arc : ∀ p, τ₂ ((tiling σ).internal p) = τ₂ p)
    (h₁cell : ∀ x, parity (σ x) = τ₁ ⟨x, (entryPair (oddColour x)).1⟩ + τ₁ ⟨x, (entryPair (oddColour x)).2⟩)
    (h₂cell : ∀ x, parity (σ x) = τ₂ ⟨x, (entryPair (oddColour x)).1⟩ + τ₂ ⟨x, (entryPair (oddColour x)).2⟩)
    (x : Cell) (s u : Side) : τ₁ ⟨x, s⟩ + τ₂ ⟨x, s⟩ = τ₁ ⟨x, u⟩ + τ₂ ⟨x, u⟩ := by
  by_cases hu : u = s
  · rw [hu]
  · by_cases hm : u = (tiling σ x).mate s
    · rw [hm, show τ₁ ⟨x, (tiling σ x).mate s⟩ = τ₁ ⟨x, s⟩ from h₁arc ⟨x, s⟩,
        show τ₂ ⟨x, (tiling σ x).mate s⟩ = τ₂ ⟨x, s⟩ from h₂arc ⟨x, s⟩]
    · exact parity_add_swap_of_eq ((labels_cell_equation_arcs h₁arc h₁cell x s u hu hm).symm.trans
        (labels_cell_equation_arcs h₂arc h₂cell x s u hu hm))

/-- **The difference propagates across neighbouring cells.** With cross consistency, the value of τ₁ + τ₂ on the
side s of x is its value on every side t of the neighbouring cell `neighbour x s`: `cross ⟨x, s⟩` is
`⟨neighbour x s, s.opposite⟩`, and the difference is constant on that cell (`labels_cell_constant`). -/
theorem labels_neighbour_constant {τ₁ τ₂ : Labels} (h₁cross : ∀ p, τ₁ (cross p) = τ₁ p)
    (h₂cross : ∀ p, τ₂ (cross p) = τ₂ p) (h₁arc : ∀ p, τ₁ ((tiling σ).internal p) = τ₁ p)
    (h₂arc : ∀ p, τ₂ ((tiling σ).internal p) = τ₂ p)
    (h₁cell : ∀ x, parity (σ x) = τ₁ ⟨x, (entryPair (oddColour x)).1⟩ + τ₁ ⟨x, (entryPair (oddColour x)).2⟩)
    (h₂cell : ∀ x, parity (σ x) = τ₂ ⟨x, (entryPair (oddColour x)).1⟩ + τ₂ ⟨x, (entryPair (oddColour x)).2⟩)
    (x : Cell) (s t : Side) :
    τ₁ ⟨neighbour x s, t⟩ + τ₂ ⟨neighbour x s, t⟩ = τ₁ ⟨x, s⟩ + τ₂ ⟨x, s⟩ := by
  rw [labels_cell_constant h₁arc h₂arc h₁cell h₂cell (neighbour x s) t s.opposite,
    show τ₁ ⟨neighbour x s, s.opposite⟩ = τ₁ ⟨x, s⟩ from h₁cross ⟨x, s⟩,
    show τ₂ ⟨neighbour x s, s.opposite⟩ = τ₂ ⟨x, s⟩ from h₂cross ⟨x, s⟩]

end Labels

/-! ## The lattice connectivity step, proved explicitly -/

/-- A run of east steps: a cell predicate preserved by every neighbour step and holding at (a, b) holds at
(a + n, b). -/
theorem cell_reach_east (Q : Cell → Prop) (hstep : ∀ x s, Q x → Q (neighbour x s)) (a b : Int) (h : Q (a, b))
    (n : Nat) : Q (a + n, b) := by
  induction n with
  | zero =>
    have e : a + ((0 : Nat) : Int) = a := by omega
    rw [e]
    exact h
  | succ n ih =>
    have hn : Q (a + n + 1, b) := hstep (a + n, b) .east ih
    have e : a + (n : Int) + 1 = a + ((n + 1 : Nat) : Int) := by omega
    rw [e] at hn
    exact hn

/-- A run of west steps: from (a, b) to (a − n, b). -/
theorem cell_reach_west (Q : Cell → Prop) (hstep : ∀ x s, Q x → Q (neighbour x s)) (a b : Int) (h : Q (a, b))
    (n : Nat) : Q (a - n, b) := by
  induction n with
  | zero =>
    have e : a - ((0 : Nat) : Int) = a := by omega
    rw [e]
    exact h
  | succ n ih =>
    have hn : Q (a - n - 1, b) := hstep (a - n, b) .west ih
    have e : a - (n : Int) - 1 = a - ((n + 1 : Nat) : Int) := by omega
    rw [e] at hn
    exact hn

/-- A run of north steps: from (a, b) to (a, b + n). -/
theorem cell_reach_north (Q : Cell → Prop) (hstep : ∀ x s, Q x → Q (neighbour x s)) (a b : Int) (h : Q (a, b))
    (n : Nat) : Q (a, b + n) := by
  induction n with
  | zero =>
    have e : b + ((0 : Nat) : Int) = b := by omega
    rw [e]
    exact h
  | succ n ih =>
    have hn : Q (a, b + n + 1) := hstep (a, b + n) .north ih
    have e : b + (n : Int) + 1 = b + ((n + 1 : Nat) : Int) := by omega
    rw [e] at hn
    exact hn

/-- A run of south steps: from (a, b) to (a, b − n). -/
theorem cell_reach_south (Q : Cell → Prop) (hstep : ∀ x s, Q x → Q (neighbour x s)) (a b : Int) (h : Q (a, b))
    (n : Nat) : Q (a, b - n) := by
  induction n with
  | zero =>
    have e : b - ((0 : Nat) : Int) = b := by omega
    rw [e]
    exact h
  | succ n ih =>
    have hn : Q (a, b - n - 1) := hstep (a, b - n) .south ih
    have e : b - (n : Int) - 1 = b - ((n + 1 : Nat) : Int) := by omega
    rw [e] at hn
    exact hn

/-- **The lattice connectivity step.** A cell predicate that holds at the origin cell (0, 0) and is preserved by
every neighbour step holds at every cell (a, b): a run of |a| east or west steps reaches (a, 0), then a run of |b|
north or south steps reaches (a, b) (`Int.eq_nat_or_neg` gives each run's length and direction). No connectivity
premise is assumed. -/
theorem cell_reach (Q : Cell → Prop) (h0 : Q (0, 0)) (hstep : ∀ x s, Q x → Q (neighbour x s)) (c : Cell) :
    Q c := by
  obtain ⟨a, b⟩ := c
  have ha : Q (a, 0) := by
    obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg a
    · have hq := cell_reach_east Q hstep 0 0 h0 n
      rw [Int.zero_add, ← h] at hq
      exact hq
    · have hq := cell_reach_west Q hstep 0 0 h0 n
      rw [Int.zero_sub, ← h] at hq
      exact hq
  obtain ⟨m, h | h⟩ := Int.eq_nat_or_neg b
  · have hq := cell_reach_north Q hstep a 0 ha m
    rw [Int.zero_add, ← h] at hq
    exact hq
  · have hq := cell_reach_south Q hstep a 0 ha m
    rw [Int.zero_sub, ← h] at hq
    exact hq

/-! ## Uniqueness -/

/-- **Uniqueness of the labels, labels-only form.** Two label functions that are consistent across physical edges,
constant along the tile arcs of `tiling σ`, satisfy the cell equation of σ and take the same value o on the axis
edge are equal. The difference vanishes on the four sides of (0, 0) (`labels_cell_constant`, the axis edge being
its south side, o + o = 0), is carried to every neighbouring cell (`labels_neighbour_constant`), hence vanishes at
every cell (`cell_reach`). Nothing about visited sets, finiteness, reflection, block alignment, history or
reachability is assumed. -/
theorem labels_unique {σ : SymbolField} {o : Parity} {τ₁ τ₂ : Labels}
    (h₁cross : ∀ p, τ₁ (cross p) = τ₁ p) (h₂cross : ∀ p, τ₂ (cross p) = τ₂ p)
    (h₁arc : ∀ p, τ₁ ((tiling σ).internal p) = τ₁ p) (h₂arc : ∀ p, τ₂ ((tiling σ).internal p) = τ₂ p)
    (h₁cell : ∀ x, parity (σ x) = τ₁ ⟨x, (entryPair (oddColour x)).1⟩ + τ₁ ⟨x, (entryPair (oddColour x)).2⟩)
    (h₂cell : ∀ x, parity (σ x) = τ₂ ⟨x, (entryPair (oddColour x)).1⟩ + τ₂ ⟨x, (entryPair (oddColour x)).2⟩)
    (h₁o : τ₁ axisEdge = o) (h₂o : τ₂ axisEdge = o) : τ₁ = τ₂ := by
  have h0 : ∀ s, τ₁ ⟨(0, 0), s⟩ + τ₂ ⟨(0, 0), s⟩ = 0 := by
    intro s
    rw [labels_cell_constant h₁arc h₂arc h₁cell h₂cell (0, 0) s .south,
      show τ₁ ⟨(0, 0), .south⟩ = o from h₁o, show τ₂ ⟨(0, 0), .south⟩ = o from h₂o]
    exact parity_double o
  have hstep : ∀ x s, (∀ t, τ₁ ⟨x, t⟩ + τ₂ ⟨x, t⟩ = 0) →
      ∀ t, τ₁ ⟨neighbour x s, t⟩ + τ₂ ⟨neighbour x s, t⟩ = 0 := by
    intro x s hx t
    rw [labels_neighbour_constant h₁cross h₂cross h₁arc h₂arc h₁cell h₂cell x s t]
    exact hx s
  have hall := cell_reach (fun x => ∀ t, τ₁ ⟨x, t⟩ + τ₂ ⟨x, t⟩ = 0) h0 hstep
  funext q
  obtain ⟨x, s⟩ := q
  exact parity_eq_of_add_eq_zero (hall x s)

namespace Certificate

/-- **Certificate uniqueness** (Lemma U), for an arbitrary origin label o: two certificates of the same symbol field
σ with the same origin label have equal label functions, also when their visited sets V₁ and V₂ differ
(`unvisited_zero` is not used). This is full-field SUFFICIENCY: σ and o determine every label. It is not a
necessity statement — it does not show that a requested label can be recovered only by recovering the full field. -/
theorem τ_unique {σ : SymbolField} {V₁ V₂ : Cell → Bool} {o : Parity} (C₁ : Certificate σ V₁ o)
    (C₂ : Certificate σ V₂ o) : C₁.τ = C₂.τ :=
  labels_unique C₁.cross_consistent C₂.cross_consistent C₁.arc_constant C₂.arc_constant C₁.cell_equation
    C₂.cell_equation C₁.origin_label C₂.origin_label

/-- Certificate uniqueness at one half-edge. -/
theorem τ_unique_apply {σ : SymbolField} {V₁ V₂ : Cell → Bool} {o : Parity} (C₁ : Certificate σ V₁ o)
    (C₂ : Certificate σ V₂ o) (q : LatticeHalfEdge) : C₁.τ q = C₂.τ q :=
  congrFun (τ_unique C₁ C₂) q

end Certificate

/-! ## Certificate-level consequences for the reviewed component twin -/

section Twin
variable {σ : SymbolField} {V : Cell → Bool} {o : Parity}

/-- **The anchor-free component twin differs from σ.** For a certificate C of (σ, V, o) and a component satisfying
`StageAnchorFree`, `toggleComponent σ p ≠ σ`: were the two fields equal, the toggled labels
`toggledLabels C p` would satisfy, for σ itself, every hypothesis of `labels_unique` that C.τ satisfies (the tiling
is unchanged, and the cell equation of the twin becomes that of σ), so they would equal C.τ, against
`C.τ p + 1 ≠ C.τ p` at p. A certificate-level statement: nothing is asserted about reachability. -/
theorem toggleComponent_ne (C : Certificate σ V o) {p : LatticeHalfEdge} (hK : StageAnchorFree σ V p) :
    toggleComponent σ p ≠ σ := by
  intro heq
  have harc : ∀ q, toggledLabels C p ((tiling σ).internal q) = toggledLabels C p q := by
    intro q
    have h := toggled_arc_constant C p q
    rw [tiling_toggleComponent] at h
    exact h
  have hcell : ∀ x, parity (σ x) =
      toggledLabels C p ⟨x, (entryPair (oddColour x)).1⟩ + toggledLabels C p ⟨x, (entryPair (oddColour x)).2⟩ := by
    intro x
    have h := toggled_cell_equation C p x
    rw [heq] at h
    exact h
  have hlab : toggledLabels C p = C.τ := labels_unique (toggled_cross_consistent C p) C.cross_consistent harc
    C.arc_constant hcell C.cell_equation (toggled_origin C hK) C.origin_label
  have hp : C.τ p + memInd σ p p = C.τ p := congrFun hlab p
  rw [memInd_of σ p p (.refl _)] at hp
  exact parity_add_one_ne (C.τ p) hp

/-- **The one-arc toggle set of an anchor-free component is nonempty**: otherwise the toggle would change no cell
and the twin would be σ itself (`toggleComponent_ne`). A certificate-level statement. -/
theorem exists_oneArcOn (C : Certificate σ V o) {p : LatticeHalfEdge} (hK : StageAnchorFree σ V p) :
    ∃ x, OneArcOn σ p x := by
  apply Classical.byContradiction
  intro hno
  apply toggleComponent_ne C hK
  funext x
  exact toggleOn_of_not σ (T := OneArcOn σ p) (fun hx => hno ⟨x, hx⟩)

end Twin

end TurmiteLean.Parity
