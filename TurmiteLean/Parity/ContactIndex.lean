import TurmiteLean.Parity.DecisionDomains

/-!
# Last contact I: contact of the fixed current component with the earlier origin curves

**The fixed component.** Throughout, K is the component of a half-edge p in the T_i tiling
`tiling (lapIter i σ₀)` — the half-edges q with `(tiling (lapIter i σ₀)).CurveConnected p q` — and its cell set is
the set of cells w carrying a half-edge ⟨w, s⟩ of K. K is fixed once and for all: an earlier index j enters only
through the cell set `GammaCells σ₀ j` of the origin curve Γ_j, never through a component of an earlier tiling. The
component through p in the T_j tiling may differ from K before a persistence theorem is proved, and it is not used
here.

**Contact.** `Contact σ₀ i p j`: some cell of K lies on Γ_j. It is meant for j < i; that bound is carried by
`LastContact` and by every theorem using it. `LastContact σ₀ i p j`: j < i, K has contact with Γ_j, and K has no
contact with Γ_{j'} for any j' with j < j' < i.

**From visitedness.** `visited_gammaCells`: from the reviewed visited-set recurrence (`visitedIter_succ'`, the
definition of `lapVisited`, and `gammaCell_iff` at the lap that adds the cell), a cell visited at T_i lies on Γ_j for
some j < i. The case i = 0 is explicit: nothing is visited at T_0 (`visitedIter_zero_eq_false`,
`not_visited_at_zero`), so there is no contact index below 0 and no last contact (`no_contact_below_zero`,
`not_lastContact_zero`). `contact_of_visited`: a visited cell of K gives a contact index below i.

**The greatest contact index.** `exists_greatest_below` is the pure fact that a property holding at some index
below n holds at a greatest index below n — the bounded range supplies the maximum; its existence is proved, not
assumed. `exists_lastContact`, `lastContact_of_visited` and `lastContact_of_walker_visited` (a cell visited by the
actual walker at T_i, through `W_returnTime_visited`): if some cell of K is visited at T_i, a last-contact index
exists; `lastContact_unique` and `exists_unique_lastContact`: it is unique. `lastContact_witness`: a cell of K on
Γ_j at that index; `lastContact_no_later`: no cell of K lies on Γ_{j'} for j < j' < i. `contact_iff_of_connected`
and `lastContact_iff_of_connected`: both notions depend only on K, not on the half-edge chosen in it.

No label, oracle, record, cache or tracer occurs in this module. The index is exactly what the definition says — the
greatest j < i at which the cell set of K meets cells(Γ_j) — and nothing further is claimed about it.
-/

namespace TurmiteLean.Parity

/-! ## Contact of the fixed T_i component with Γ_j -/

/-- **Contact of the fixed current component with Γ_j**: some cell of the T_i component of p — a cell w with a side
s such that ⟨w, s⟩ is T_i-connected to p — lies on Γ_j (`GammaCells σ₀ j w`). The component is always the T_i one;
the index j enters only through the cell set of Γ_j. Meant for j < i; the bound is carried by `LastContact`. -/
def Contact (σ₀ : SymbolField) (i : Nat) (p : LatticeHalfEdge) (j : Nat) : Prop :=
  ∃ (w : Cell) (s : Side), (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩ ∧ GammaCells σ₀ j w

/-- **The last contact before i**: j < i, the fixed T_i component of p has contact with Γ_j, and it has no contact
with Γ_{j'} for any j' strictly between j and i. -/
def LastContact (σ₀ : SymbolField) (i : Nat) (p : LatticeHalfEdge) (j : Nat) : Prop :=
  j < i ∧ Contact σ₀ i p j ∧ ∀ j', j < j' → j' < i → ¬ Contact σ₀ i p j'

/-! ## From visitedness to a contact index -/

/-- Nothing is visited at T_0: the stage visited set after zero laps is the empty one. -/
theorem visitedIter_zero_eq_false (σ₀ : SymbolField) (w : Cell) : visitedIter 0 σ₀ emptyVisited w = false := rfl

/-- **The case i = 0, explicitly**: no cell is visited at T_0. -/
theorem not_visited_at_zero (σ₀ : SymbolField) (w : Cell) : ¬ visitedIter 0 σ₀ emptyVisited w = true := by
  intro h
  rw [visitedIter_zero_eq_false] at h
  exact Bool.false_ne_true h

/-- **A cell visited at T_i was on Γ_j for some j < i**, from the reviewed visited-set recurrence: the stage
visited set after k + 1 laps is the one after k laps together with the cells of Γ_k (`visitedIter_succ'`, the
definition of `lapVisited`, and `gammaCell_iff`). At i = 0 the premise is impossible (`not_visited_at_zero`). -/
theorem visited_gammaCells (σ₀ : SymbolField) : ∀ (i : Nat) (w : Cell),
    visitedIter i σ₀ emptyVisited w = true → ∃ j, j < i ∧ GammaCells σ₀ j w := by
  intro i
  induction i with
  | zero =>
    intro w h
    exact absurd h (not_visited_at_zero σ₀ w)
  | succ i ih =>
    intro w h
    rw [visitedIter_succ'] at h
    have h' : (visitedIter i σ₀ emptyVisited w || decide (0 < visitCount (lapIter i σ₀) w)) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h1 | h2
    · obtain ⟨j, hj, hg⟩ := ih w h1
      exact ⟨j, Nat.lt_succ_of_lt hj, hg⟩
    · exact ⟨i, Nat.lt_succ_self i, (gammaCell_iff (lapIter i σ₀) w).mpr (of_decide_eq_true h2)⟩

/-- **A visited cell of the fixed component gives a contact index below i.** -/
theorem contact_of_visited (σ₀ : SymbolField) (i : Nat) (p : LatticeHalfEdge) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (hv : visitedIter i σ₀ emptyVisited w = true) :
    ∃ j, j < i ∧ Contact σ₀ i p j := by
  obtain ⟨j, hj, hg⟩ := visited_gammaCells σ₀ i w hv
  exact ⟨j, hj, w, s, hw, hg⟩

/-- At i = 0 there is no contact index below i. -/
theorem no_contact_below_zero (σ₀ : SymbolField) (p : LatticeHalfEdge) : ¬ ∃ j, j < 0 ∧ Contact σ₀ 0 p j := by
  rintro ⟨j, hj, _⟩
  exact absurd hj (Nat.not_lt_zero j)

/-- At i = 0 there is no last contact. -/
theorem not_lastContact_zero (σ₀ : SymbolField) (p : LatticeHalfEdge) (j : Nat) : ¬ LastContact σ₀ 0 p j :=
  fun h => absurd h.1 (Nat.not_lt_zero j)

/-! ## The greatest contact index -/

/-- **A greatest witness below a bound.** If a property holds at some index below n, it holds at a greatest index
below n: the bounded range supplies the maximum (induction on n, with a classical case split on the property at
the top index). -/
theorem exists_greatest_below {P : Nat → Prop} : ∀ n, (∃ j, j < n ∧ P j) →
    ∃ j, j < n ∧ P j ∧ ∀ j', j < j' → j' < n → ¬ P j' := by
  intro n
  induction n with
  | zero =>
    rintro ⟨j, hj, _⟩
    exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro h
    rcases Classical.em (P n) with hn | hn
    · exact ⟨n, Nat.lt_succ_self n, hn, fun j' h1 h2 => absurd h2 (by omega)⟩
    · obtain ⟨j, hj, hP⟩ := h
      have hjn : j < n := by
        rcases (show j < n ∨ j = n by omega) with h' | h'
        · exact h'
        · exact (hn (h' ▸ hP)).elim
      obtain ⟨k, hk, hPk, hmax⟩ := ih ⟨j, hjn, hP⟩
      refine ⟨k, Nat.lt_succ_of_lt hk, hPk, fun j' h1 h2 => ?_⟩
      rcases (show j' < n ∨ j' = n by omega) with h' | h'
      · exact hmax j' h1 h'
      · rw [h']
        exact hn

/-- **Existence of the last contact**, from a contact index below i (`exists_greatest_below`). -/
theorem exists_lastContact (σ₀ : SymbolField) (i : Nat) (p : LatticeHalfEdge)
    (h : ∃ j, j < i ∧ Contact σ₀ i p j) : ∃ j, LastContact σ₀ i p j := by
  obtain ⟨j, hj, hc, hmax⟩ := exists_greatest_below (P := Contact σ₀ i p) i h
  exact ⟨j, hj, hc, hmax⟩

/-- **Uniqueness of the last contact**: two last-contact indices of the same fixed component coincide. -/
theorem lastContact_unique {σ₀ : SymbolField} {i : Nat} {p : LatticeHalfEdge} {j₁ j₂ : Nat}
    (h1 : LastContact σ₀ i p j₁) (h2 : LastContact σ₀ i p j₂) : j₁ = j₂ := by
  rcases Nat.lt_trichotomy j₁ j₂ with h | h | h
  · exact absurd h2.2.1 (h1.2.2 j₂ h h2.1)
  · exact h
  · exact absurd h1.2.1 (h2.2.2 j₁ h h1.1)

/-- **Existence and uniqueness of the last contact** when some cell of the fixed component is visited at T_i. -/
theorem exists_unique_lastContact (σ₀ : SymbolField) (i : Nat) (p : LatticeHalfEdge) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (hv : visitedIter i σ₀ emptyVisited w = true) :
    ∃ j, LastContact σ₀ i p j ∧ ∀ j', LastContact σ₀ i p j' → j' = j := by
  obtain ⟨j, hj⟩ := exists_lastContact σ₀ i p (contact_of_visited σ₀ i p w s hw hv)
  exact ⟨j, hj, fun _ hj' => lastContact_unique hj' hj⟩

/-- **A visited cell of the fixed component gives a last contact.** -/
theorem lastContact_of_visited (σ₀ : SymbolField) (i : Nat) (p : LatticeHalfEdge) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (hv : visitedIter i σ₀ emptyVisited w = true) :
    ∃ j, LastContact σ₀ i p j :=
  exists_lastContact σ₀ i p (contact_of_visited σ₀ i p w s hw hv)

/-- **The actual-walker form**: a cell of the fixed component visited by the actual walker at the return time of i
(block-aligned σ₀; through `W_returnTime_visited`) gives a unique last contact. -/
theorem lastContact_of_walker_visited (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (p : LatticeHalfEdge)
    (w : Cell) (s : Side) (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩)
    (hv : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w = true) :
    ∃ j, LastContact σ₀ i p j ∧ ∀ j', LastContact σ₀ i p j' → j' = j := by
  rw [W_returnTime_visited σ₀ hb i] at hv
  exact exists_unique_lastContact σ₀ i p w s hw hv

/-- **The contact witness at the last contact**: a cell of the fixed component on Γ_j. -/
theorem lastContact_witness {σ₀ : SymbolField} {i : Nat} {p : LatticeHalfEdge} {j : Nat}
    (h : LastContact σ₀ i p j) :
    ∃ (w : Cell) (s : Side), (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩ ∧ GammaCells σ₀ j w :=
  h.2.1

/-- **No later contact before i**: no cell of the fixed component lies on Γ_{j'} for j < j' < i. -/
theorem lastContact_no_later {σ₀ : SymbolField} {i : Nat} {p : LatticeHalfEdge} {j : Nat}
    (h : LastContact σ₀ i p j) : ∀ j', j < j' → j' < i → ∀ (w : Cell) (s : Side),
      (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩ → ¬ GammaCells σ₀ j' w :=
  fun j' h1 h2 w s hw hg => h.2.2 j' h1 h2 ⟨w, s, hw, hg⟩

/-! ## Independence of the chosen half-edge of the component -/

/-- Contact depends only on the fixed component: it is the same for every half-edge T_i-connected to p. -/
theorem contact_iff_of_connected {σ₀ : SymbolField} {i : Nat} {p p' : LatticeHalfEdge}
    (h : (tiling (lapIter i σ₀)).CurveConnected p p') (j : Nat) : Contact σ₀ i p j ↔ Contact σ₀ i p' j := by
  constructor
  · rintro ⟨w, s, hw, hg⟩
    exact ⟨w, s, (tiling (lapIter i σ₀)).curveGraph.connected_trans
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm h) hw, hg⟩
  · rintro ⟨w, s, hw, hg⟩
    exact ⟨w, s, (tiling (lapIter i σ₀)).curveGraph.connected_trans h hw, hg⟩

/-- The last contact depends only on the fixed component. -/
theorem lastContact_iff_of_connected {σ₀ : SymbolField} {i : Nat} {p p' : LatticeHalfEdge}
    (h : (tiling (lapIter i σ₀)).CurveConnected p p') (j : Nat) :
    LastContact σ₀ i p j ↔ LastContact σ₀ i p' j := by
  constructor
  · rintro ⟨hj, hc, hmax⟩
    exact ⟨hj, (contact_iff_of_connected h j).mp hc,
      fun j' h1 h2 hc' => hmax j' h1 h2 ((contact_iff_of_connected h j').mpr hc')⟩
  · rintro ⟨hj, hc, hmax⟩
    exact ⟨hj, (contact_iff_of_connected h j).mpr hc,
      fun j' h1 h2 hc' => hmax j' h1 h2 ((contact_iff_of_connected h j').mp hc')⟩

end TurmiteLean.Parity
