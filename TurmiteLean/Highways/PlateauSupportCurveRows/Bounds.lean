import TurmiteLean.Highways.PlateauSupportCurveRows.TopRight

/-!
# Support curves at the shortest strict gap: at least four incident cells on every curve, and lower bounds on support curves and on mask cells (new module)

New in the M2 milestone of 2026-12-14 on support curves at the shortest strict gap. It formalises the commission's
items I and J (lower bounds), which no earlier module states and which were not kernel-checked before. This module
changes no existing module, definition or theorem statement. It imports the sibling module
`TurmiteLean.Highways.PlateauSupportCurveRows.TopRight` (and through it the other sibling modules and the inherited
modules they import).

**Setting.** As in the sibling modules: T_u is `tiling (lapIter u Parity.blank)`, h_m(p) is
`historyParity Parity.blank blank_blockAligned m p` (the parity of the actual crossing counter of `p` at the time of the
return `m`), δ is `labelDifference u v`, M is `returnMask u v`, K(q) is the curve of `q` in T_u, I is
`CurveIncident u`; qS and qN are the south sides of the top-right cell `c` and of the cell above it, and Top is the
top-right conjunction written out as the premise `hc`, as in `TopRight`.

**Definition (new, transparent).** `AtLeast n P`, the commission's AtLeast(n, P): some map `f : Fin n → Cell` is
injective and takes values in `P`, that is, there are `n` pairwise different cells satisfying `P`. Cells are counted,
never half-edges, sides or visits. `atLeast_iff` states the meaning (`Iff.rfl`); later steps open the definition only
through it. Curves are counted by supporting representatives that are pairwise NOT connected in T_u.

**What is proved.**
* `curveIncident_atLeast_four` (I1): for every `u` and every half-edge `q` (no hypothesis at all), at least four
  different cells are incident to the curve of `q` in T_u.
* `support_curve_atLeast_four_mask_cells_of_gap_three` (I2): under the common hypotheses, for δ q = 1, at least four
  different mask cells are incident to the curve of `q`.
* `two_history_one_support_curves_and_eight_mask_cells_of_gap_three` (J1): the common hypotheses alone give two
  supporting half-edges with h_u = 1 that are not connected in T_u, and at least eight different mask cells.
* `four_support_curves_and_sixteen_mask_cells_of_south_history_zero_of_gap_three` (J2): with Top and h_u(qS) = 0, four
  supporting half-edges with h_u = 0, 0, 1, 1, pairwise not connected in T_u (all six pairs), and at least sixteen
  different mask cells.
* `four_support_curves_and_sixteen_mask_cells_of_last_pass_odd_of_gap_three` (J2k): the same from a last visiting lap
  `k` of `c` with `k` odd.
* `north_history_one_of_not_sixteen_mask_cells_of_gap_three` (J3): with Top, if there are NOT sixteen different mask
  cells, then h_u(qN) = 1 and every last visiting lap of `c` is even (the even alternative). No converse, sharpness or
  smallness of the mask is claimed.

**Hypotheses.** I1 has none beyond `u` and `q`. I2 to J3 take the six common hypotheses in that order, then their
fixed premises (I2 `q` and δ q = 1; J2, J2k and J3 `c` and Top, J2 also h_u(qS) = 0, J2k a last visiting lap `k` with
its three clauses and `k % 2 = 1`, J3 the failure of `AtLeast 16 (returnMask u v)`). There is no terminality,
reachability or slide-outcome hypothesis (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation) and no bound
or parity of ρ beyond `FirstSinglePass u v ρ`. Every fixed hypothesis is used.

**How.**
(1) I1, the commission's local route, with no plane topology: write q = ⟨x, s⟩, m for the mate of `s` in T_u, b for
`neighbour x s` (the cell across `s`, the cell of `cross q`), and m' for the mate in T_u at b of `s.opposite`. The four
cells are x, b, `neighbour x m` (the cell of `cross` of the tile-mate of q) and `neighbour b m'` (the cell of `cross` of
the tile-mate of `cross q`); their incidences are the connections q → cross q, q → mate → cross, q → cross → mate →
cross (the constructors `segment` and `repairing` of `AlternatingGraph.Connected`). The six inequalities
(`four_cells_distinct`): x ≠ b and x ≠ `neighbour x m` and b ≠ `neighbour b m'` because a neighbour is another cell
(`neighbour_ne`); b ≠ `neighbour x m` because s ≠ m (`Tile.mate_ne`) and the neighbours of one cell across different
sides differ (`neighbour_side_inj`); x ≠ `neighbour b m'` because x is `neighbour b s.opposite`
(`neighbour_back`, from `cross_involutive`) and m' ≠ s.opposite (`Tile.mate_ne`: the mate differs from the incoming
side); and `neighbour x m` ≠ `neighbour b m'` by the parity of the coordinate sum (`neighbour_sum`: one step changes
it by one, two steps by zero or two), the checkerboard argument. The map from `Fin 4` lists the four cells
(`List.getD`); `four_list_injective` is a table over the indices 0 to 3.
(2) I2: I1 and A2 (an incident cell is a mask cell), through `atLeast_mono`.
(3) J1: F1 of `Reflection` gives a contact's supporting side ⟨y, s⟩ and its reflection, both with δ = 1 and h_u = 1
and not connected; I2 on each curve; A5 (different curves have no common incident cell) makes the two families
disjoint; `atLeast_add` joins them into 4 + 4 cells.
(4) J2: qS (δ = 1, `topRight_cell_south_support_side`) and its reflection (E1: δ = 1, the same label 0, not connected),
⟨y, s⟩ and its reflection from F1 (label 1, not connected); across the labels no two are connected
(`not_connected_of_history_zero_one`, by A1: the label is constant on a curve); I2 on the four curves and A5 for the
six pairs; `atLeast_add` three times assembles (4 + 4) + (4 + 4) = 16 cells. J2k: G1 turns `k % 2 = 1` into
h_u(qS) = 0. J3: if h_u(qS) were 0, J2 would give sixteen cells; so h_u(qS) = 1, h_u(qN) = h_u(qS) (F1 of
`ColumnHistory`), and G1 turns h_u(qS) = 1 into the evenness of every last visiting lap.
Where things are read: the tiling T_u and the history labels at the return `u` (and, inside δ, at `v`); cell
coordinates (Int) in I1. No lap, field, symbol, visit count, counter, label, walk, footprint, tiling, curve or return
time is evaluated at a concrete index; the tables are over sides and the indices of `Fin 4`.

**Inherited, not reproved.** From the sibling modules: `CurveIncident` and `curveIncident_iff`, A1, A2 and A5
(`Incidence`); E1 and F1 (`Reflection`); G1 (`TopRight`). From the library: `topRight_cell_south_support_side`
(`PlateauSouthSupportSide.SouthSide`); `topRight_cell_even_and_south_history_eq_north_history`
(`PlateauNorthEdgeHistory.ColumnHistory`); `labelDifference` and `returnMask` (`PlateauSeparation.Shadow`); `SinglePass`
and `FirstSinglePass` (`PlateauFirstContact.Contact`); `parity_one_ne_zero` (`PlateauFirstContact.Bounds`);
`historyParity` (`Parity.DecisionDomains`); `parity_cases` (`Parity.Symbols`); `reflectHalfEdge` (`Parity.Reflection`);
`neighbour`, `cross`, `cross_involutive`, `Cell` and `LatticeHalfEdge` (`Lattice`); `Tile.mate` and `Tile.mate_ne`
(`TruchetTiles`); `Configuration.internal` (`TilingConnectivity`); the constructors of `AlternatingGraph.Connected`;
`Side` and `Side.opposite` (`Matching`, `Lattice`); and, from Lean's core library, among others `Fin.ext`,
`List.getD`, `dite_eq_left` and `dite_eq_right`, with the tactic `omega` for the arithmetic on cell coordinates and
indices.

**Proved again, privately.** No private helper of a frozen module is proved again here. Two private helpers each have
the statement of an inherited PUBLIC theorem that lies in this module's import closure and is not used here:
`neighbour_ne` (as `TurmiteLean.Parity.neighbour_ne`, `TurmiteLean/Parity/VisitedSet.lean`; proved here in another
way, from the private helper `neighbour_cases`) and `neighbour_back` (as `TurmiteLean.Parity.neighbour_opposite`,
`TurmiteLean/Parity/Visited2Domain.lean`; with the same one-line proof).

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists, nor that the mask is small or large beyond the stated lower bounds; it
asserts no converse and no sharpness.

**Still open, and outside this module.** P3 is not decided here: J3 only says what a mask without sixteen different
cells would force. Whether every support curve has an even incident cell, the all-odd four-arc obstruction, a fresh P3
forcing or existence audit, longer gaps, base anchors and terminal reachability are deferred.
-/

namespace TurmiteLean.Highways.PlateauSupportCurveRows
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- AtLeast(n, P): there are `n` pairwise different cells that satisfy `P` (an injective map from `Fin n` into the
cells satisfying `P`). -/
def AtLeast (n : Nat) (P : Cell → Prop) : Prop :=
  ∃ f : Fin n → Cell, (∀ i j, f i = f j → i = j) ∧ ∀ i, P (f i)

/-- **The meaning of `AtLeast`.** `AtLeast n P` holds exactly when some map from `Fin n` to the cells is injective and
takes its values in `P`. -/
theorem atLeast_iff (n : Nat) (P : Cell → Prop) :
    AtLeast n P ↔ ∃ f : Fin n → Cell, (∀ i j, f i = f j → i = j) ∧ ∀ i, P (f i) :=
  Iff.rfl

/-- Step (2): a weaker property keeps the count. -/
private theorem atLeast_mono (n : Nat) (P Q : Cell → Prop) (hPQ : ∀ x, P x → Q x) (hP : AtLeast n P) :
    AtLeast n Q := by
  obtain ⟨f, hf, hfP⟩ := (atLeast_iff n P).mp hP
  exact (atLeast_iff n Q).mpr ⟨f, hf, fun i => hPQ _ (hfP i)⟩

/-- Step (3): two families of different cells with no common member give m + n different cells. -/
private theorem atLeast_add (m n : Nat) (P Q : Cell → Prop) (hP : AtLeast m P) (hQ : AtLeast n Q)
    (hd : ∀ x, P x → Q x → False) : AtLeast (m + n) (fun x => P x ∨ Q x) := by
  obtain ⟨f, hf, hfP⟩ := (atLeast_iff m P).mp hP
  obtain ⟨g, hg, hgQ⟩ := (atLeast_iff n Q).mp hQ
  have hlt : ∀ i : Fin (m + n), ¬ i.val < m → i.val - m < n := by
    intro i hi
    have := i.isLt
    omega
  refine (atLeast_iff (m + n) (fun x => P x ∨ Q x)).mpr
    ⟨fun i => if hi : i.val < m then f ⟨i.val, hi⟩ else g ⟨i.val - m, hlt i hi⟩, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · rw [dite_eq_left hi, dite_eq_left hj] at hij
      have e := hf _ _ hij
      have e' := congrArg Fin.val e
      dsimp only at e'
      exact Fin.ext e'
    · rw [dite_eq_left hi, dite_eq_right hj] at hij
      have hq := hgQ ⟨j.val - m, hlt j hj⟩
      rw [← hij] at hq
      exact (hd _ (hfP ⟨i.val, hi⟩) hq).elim
    · rw [dite_eq_right hi, dite_eq_left hj] at hij
      have hq := hgQ ⟨i.val - m, hlt i hi⟩
      rw [hij] at hq
      exact (hd _ (hfP ⟨j.val, hj⟩) hq).elim
    · rw [dite_eq_right hi, dite_eq_right hj] at hij
      have e := hg _ _ hij
      have e' := congrArg Fin.val e
      dsimp only at e'
      exact Fin.ext (by omega)
  · intro i
    dsimp only
    by_cases hi : i.val < m
    · rw [dite_eq_left hi]
      exact Or.inl (hfP _)
    · rw [dite_eq_right hi]
      exact Or.inr (hgQ _)

/-- Step (1): the neighbour across each side, coordinate by coordinate (definitional unfolding of `neighbour`). -/
private theorem neighbour_cases (c : Cell) (s : Side) :
    (s = Side.north ∧ (neighbour c s).1 = c.1 ∧ (neighbour c s).2 = c.2 + 1) ∨
      (s = Side.east ∧ (neighbour c s).1 = c.1 + 1 ∧ (neighbour c s).2 = c.2) ∨
      (s = Side.south ∧ (neighbour c s).1 = c.1 ∧ (neighbour c s).2 = c.2 - 1) ∨
      (s = Side.west ∧ (neighbour c s).1 = c.1 - 1 ∧ (neighbour c s).2 = c.2) := by
  cases s
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

/-- Step (1): a neighbour is another cell. -/
private theorem neighbour_ne (c : Cell) (s : Side) : neighbour c s ≠ c := by
  intro e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  rcases neighbour_cases c s with ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ <;> omega

/-- Step (1): the neighbours of one cell across two sides are equal only for equal sides. -/
private theorem neighbour_side_inj (c : Cell) (s t : Side) (h : neighbour c s = neighbour c t) : s = t := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  rcases neighbour_cases c s with ⟨es, a1, a2⟩ | ⟨es, a1, a2⟩ | ⟨es, a1, a2⟩ | ⟨es, a1, a2⟩ <;>
    rcases neighbour_cases c t with ⟨et, b1, b2⟩ | ⟨et, b1, b2⟩ | ⟨et, b1, b2⟩ | ⟨et, b1, b2⟩ <;>
    first
      | exact es.trans et.symm
      | (exfalso; omega)

/-- Step (1): one step to a neighbour changes the coordinate sum by one. -/
private theorem neighbour_sum (c : Cell) (s : Side) :
    (neighbour c s).1 + (neighbour c s).2 = c.1 + c.2 + 1 ∨
      (neighbour c s).1 + (neighbour c s).2 = c.1 + c.2 - 1 := by
  rcases neighbour_cases c s with ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)

/-- Step (1): crossing back over the opposite side returns to the cell (`cross_involutive`). -/
private theorem neighbour_back (x : Cell) (s : Side) : neighbour (neighbour x s) s.opposite = x :=
  congrArg HalfEdge.cell (cross_involutive ⟨x, s⟩)

/-- Step (1): the six inequalities between the four cells of the local route, in any configuration. -/
private theorem four_cells_distinct (T : Configuration) (x : Cell) (s : Side) :
    x ≠ neighbour x s ∧ x ≠ neighbour x ((T x).mate s) ∧
      x ≠ neighbour (neighbour x s) ((T (neighbour x s)).mate s.opposite) ∧
      neighbour x s ≠ neighbour x ((T x).mate s) ∧
      neighbour x s ≠ neighbour (neighbour x s) ((T (neighbour x s)).mate s.opposite) ∧
      neighbour x ((T x).mate s) ≠ neighbour (neighbour x s) ((T (neighbour x s)).mate s.opposite) := by
  refine ⟨(neighbour_ne x s).symm, (neighbour_ne x _).symm, ?_, ?_, (neighbour_ne _ _).symm, ?_⟩
  · intro e
    have hs := neighbour_side_inj (neighbour x s) _ _ ((neighbour_back x s).trans e)
    exact Tile.mate_ne (T (neighbour x s)) s.opposite hs.symm
  · intro e
    have hs := neighbour_side_inj x _ _ e
    exact Tile.mate_ne (T x) s hs.symm
  · intro e
    have e' : (neighbour x ((T x).mate s)).1 + (neighbour x ((T x).mate s)).2 =
        (neighbour (neighbour x s) ((T (neighbour x s)).mate s.opposite)).1 +
          (neighbour (neighbour x s) ((T (neighbour x s)).mate s.opposite)).2 := by
      rw [e]
    have s1 := neighbour_sum x ((T x).mate s)
    have s2 := neighbour_sum x s
    have s3 := neighbour_sum (neighbour x s) ((T (neighbour x s)).mate s.opposite)
    rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2 <;> rcases s3 with s3 | s3 <;> omega

/-- Step (1), a table over the indices 0 to 3: four pairwise different cells sit at different places of the list. -/
private theorem four_list_injective (a b c d : Cell) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (i j : Nat) (hi : i < 4) (hj : j < 4)
    (h : [a, b, c, d].getD i a = [a, b, c, d].getD j a) : i = j := by
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j
  all_goals first
    | rfl
    | (exfalso; omega)
    | exact absurd h hab
    | exact absurd h.symm hab
    | exact absurd h hac
    | exact absurd h.symm hac
    | exact absurd h had
    | exact absurd h.symm had
    | exact absurd h hbc
    | exact absurd h.symm hbc
    | exact absurd h hbd
    | exact absurd h.symm hbd
    | exact absurd h hcd
    | exact absurd h.symm hcd

/-- Index arithmetic: an index i + 4 is not below 4. -/
private theorem index_lt_four (i : Nat) (hi : i + 1 + 1 + 1 + 1 < 4) : False := by
  omega

/-- **At least four different cells on every curve.** For every index `u` and every half-edge `q`, at least four
pairwise different cells have a side connected to `q` in the tiling of the stage field at `u`: the cell of `q`, the
two cells across the two sides of its arc, and the cell reached from the first of these along its own arc and across.
No hypothesis is made. -/
theorem curveIncident_atLeast_four (u : Nat) (q : LatticeHalfEdge) : AtLeast 4 (CurveIncident u q) := by
  obtain ⟨x, s⟩ := q
  have k₁ : (tiling (lapIter u Parity.blank)).CurveConnected ⟨x, s⟩ ⟨neighbour x s, s.opposite⟩ :=
    (AlternatingGraph.Connected.refl (G := (tiling (lapIter u Parity.blank)).curveGraph) _).segment
  have k₂ : (tiling (lapIter u Parity.blank)).CurveConnected ⟨x, s⟩
      ⟨neighbour x ((tiling (lapIter u Parity.blank) x).mate s),
        ((tiling (lapIter u Parity.blank) x).mate s).opposite⟩ :=
    ((AlternatingGraph.Connected.refl (G := (tiling (lapIter u Parity.blank)).curveGraph) _).repairing).segment
  have k₃ : (tiling (lapIter u Parity.blank)).CurveConnected ⟨x, s⟩
      ⟨neighbour (neighbour x s) ((tiling (lapIter u Parity.blank) (neighbour x s)).mate s.opposite),
        ((tiling (lapIter u Parity.blank) (neighbour x s)).mate s.opposite).opposite⟩ :=
    k₁.repairing.segment
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_cells_distinct (tiling (lapIter u Parity.blank)) x s
  refine (atLeast_iff 4 (CurveIncident u ⟨x, s⟩)).mpr
    ⟨fun i => [x, neighbour x s, neighbour x ((tiling (lapIter u Parity.blank) x).mate s),
      neighbour (neighbour x s) ((tiling (lapIter u Parity.blank) (neighbour x s)).mate s.opposite)].getD i.val x,
      fun i j hij => Fin.ext (four_list_injective _ _ _ _ hab hac had hbc hbd hcd i.val j.val i.isLt j.isLt hij),
      fun i => ?_⟩
  obtain ⟨i, hi⟩ := i
  rcases i with _ | _ | _ | _ | i
  · exact (curveIncident_iff u ⟨x, s⟩ _).mpr ⟨s, .refl _⟩
  · exact (curveIncident_iff u ⟨x, s⟩ _).mpr ⟨_, k₁⟩
  · exact (curveIncident_iff u ⟨x, s⟩ _).mpr ⟨_, k₂⟩
  · exact (curveIncident_iff u ⟨x, s⟩ _).mpr ⟨_, k₃⟩
  · exact (index_lt_four i hi).elim

/-- **At least four different mask cells on every support curve.** For odd return indices `u < v` of the blank start
with equal return data, least single-pass offset ρ and `v = u + ρ + 3`, and a half-edge `q` with label difference 1,
at least four pairwise different cells of the return mask are incident to the curve of `q` in the tiling at `u`. -/
theorem support_curve_atLeast_four_mask_cells_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (q : LatticeHalfEdge) (hq : labelDifference u v q = 1) :
    AtLeast 4 (fun x => CurveIncident u q x ∧ returnMask u v x) :=
  atLeast_mono 4 _ _
    (fun x hx => ⟨hx, (support_curve_incident_cell_of_gap_three u v ρ hu hv huv h hρ hgap q hq x hx).1⟩)
    (curveIncident_atLeast_four u q)

/-- Step (4): a supporting half-edge with label 0 at `u` is not connected to a half-edge with label 1 at `u` (A1). -/
private theorem not_connected_of_history_zero_one (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q q' : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (h0 : historyParity Parity.blank blank_blockAligned u q = 0)
    (h1 : historyParity Parity.blank blank_blockAligned u q' = 1) :
    ¬ (tiling (lapIter u Parity.blank)).CurveConnected q q' := by
  intro hc
  have e := (support_curve_label_and_history_of_gap_three u v ρ hu hv huv h hρ hgap q q' hq hc).2
  rw [h0, h1] at e
  exact parity_one_ne_zero e

/-- **The common hypotheses force two support curves with label 1 and eight mask cells.** Under the hypotheses of
`support_curve_atLeast_four_mask_cells_of_gap_three`, there are two half-edges with label difference 1 and actual
history label 1 at `u` that are not connected in the tiling at `u`, and at least eight pairwise different cells of the
return mask. -/
theorem two_history_one_support_curves_and_eight_mask_cells_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1)
    (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ)
    (hgap : v = u + ρ + 3) :
    (∃ q₁ q₂ : LatticeHalfEdge, labelDifference u v q₁ = 1 ∧ labelDifference u v q₂ = 1 ∧
      historyParity Parity.blank blank_blockAligned u q₁ = 1 ∧ historyParity Parity.blank blank_blockAligned u q₂ = 1 ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₁ q₂) ∧ AtLeast 8 (returnMask u v) := by
  obtain ⟨y, s, -, -, -, -, hδ₁, hh₁, hδ₂, hh₂, hnc⟩ :=
    first_contact_upper_and_reflected_lower_of_gap_three u v ρ hu hv huv h hρ hgap
  refine ⟨⟨⟨y, s⟩, reflectHalfEdge ⟨y, s⟩, hδ₁, hδ₂, hh₁, hh₂, hnc⟩, ?_⟩
  have c₁ := support_curve_atLeast_four_mask_cells_of_gap_three u v ρ hu hv huv h hρ hgap ⟨y, s⟩ hδ₁
  have c₂ := support_curve_atLeast_four_mask_cells_of_gap_three u v ρ hu hv huv h hρ hgap (reflectHalfEdge ⟨y, s⟩) hδ₂
  have c₁₂ := atLeast_add 4 4 _ _ c₁ c₂ (fun x hx₁ hx₂ =>
    support_curves_incident_cells_disjoint_of_gap_three u v ρ hu hv huv h hρ hgap ⟨y, s⟩ (reflectHalfEdge ⟨y, s⟩)
      hδ₁ hδ₂ hnc x ⟨hx₁.1, hx₂.1⟩)
  exact atLeast_mono 8 _ _ (fun x hx => hx.elim (fun a => a.2) (fun b => b.2)) c₁₂

/-- **With label 0 at the south side of the top-right cell: four support curves and sixteen mask cells.** Under the
hypotheses of `support_curve_atLeast_four_mask_cells_of_gap_three`, for a top-right cell `c` of the half-open walk
footprint of the return times of `u` and `v` whose south side has actual history label 0 at `u`, there are four
half-edges with label difference 1, with history labels 0, 0, 1 and 1 at `u`, no two of them connected in the tiling at
`u`, and at least sixteen pairwise different cells of the return mask. -/
theorem four_support_curves_and_sixteen_mask_cells_of_south_history_zero_of_gap_three (u v ρ : Nat)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ)
    (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (h0 : historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0) :
    (∃ q₁ q₂ q₃ q₄ : LatticeHalfEdge, labelDifference u v q₁ = 1 ∧ labelDifference u v q₂ = 1 ∧
      labelDifference u v q₃ = 1 ∧ labelDifference u v q₄ = 1 ∧
      historyParity Parity.blank blank_blockAligned u q₁ = 0 ∧ historyParity Parity.blank blank_blockAligned u q₂ = 0 ∧
      historyParity Parity.blank blank_blockAligned u q₃ = 1 ∧ historyParity Parity.blank blank_blockAligned u q₄ = 1 ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₁ q₂ ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₁ q₃ ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₁ q₄ ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₂ q₃ ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₂ q₄ ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₃ q₄) ∧ AtLeast 16 (returnMask u v) := by
  have hδ₁ := PlateauSouthSupportSide.topRight_cell_south_support_side u v hu hv huv h c hc
  obtain ⟨hδ₂, hh₂, n₁₂, -⟩ := support_curve_reflection_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hδ₁
  have l₂ : historyParity Parity.blank blank_blockAligned u (reflectHalfEdge ⟨c, Side.south⟩) = 0 := hh₂.trans h0
  obtain ⟨y, s, -, -, -, -, hδ₃, hh₃, hδ₄, hh₄, n₃₄⟩ :=
    first_contact_upper_and_reflected_lower_of_gap_three u v ρ hu hv huv h hρ hgap
  have n₁₃ := not_connected_of_history_zero_one u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ ⟨y, s⟩ hδ₁ h0 hh₃
  have n₁₄ := not_connected_of_history_zero_one u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩
    (reflectHalfEdge ⟨y, s⟩) hδ₁ h0 hh₄
  have n₂₃ := not_connected_of_history_zero_one u v ρ hu hv huv h hρ hgap (reflectHalfEdge ⟨c, Side.south⟩) ⟨y, s⟩
    hδ₂ l₂ hh₃
  have n₂₄ := not_connected_of_history_zero_one u v ρ hu hv huv h hρ hgap (reflectHalfEdge ⟨c, Side.south⟩)
    (reflectHalfEdge ⟨y, s⟩) hδ₂ l₂ hh₄
  refine ⟨⟨⟨c, Side.south⟩, reflectHalfEdge ⟨c, Side.south⟩, ⟨y, s⟩, reflectHalfEdge ⟨y, s⟩, hδ₁, hδ₂, hδ₃, hδ₄,
    h0, l₂, hh₃, hh₄, n₁₂, n₁₃, n₁₄, n₂₃, n₂₄, n₃₄⟩, ?_⟩
  have c₁ := support_curve_atLeast_four_mask_cells_of_gap_three u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩ hδ₁
  have c₂ := support_curve_atLeast_four_mask_cells_of_gap_three u v ρ hu hv huv h hρ hgap
    (reflectHalfEdge ⟨c, Side.south⟩) hδ₂
  have c₃ := support_curve_atLeast_four_mask_cells_of_gap_three u v ρ hu hv huv h hρ hgap ⟨y, s⟩ hδ₃
  have c₄ := support_curve_atLeast_four_mask_cells_of_gap_three u v ρ hu hv huv h hρ hgap (reflectHalfEdge ⟨y, s⟩) hδ₄
  have dj := support_curves_incident_cells_disjoint_of_gap_three u v ρ hu hv huv h hρ hgap
  have c₁₂ := atLeast_add 4 4 _ _ c₁ c₂ (fun x hx₁ hx₂ => dj _ _ hδ₁ hδ₂ n₁₂ x ⟨hx₁.1, hx₂.1⟩)
  have c₃₄ := atLeast_add 4 4 _ _ c₃ c₄ (fun x hx₃ hx₄ => dj _ _ hδ₃ hδ₄ n₃₄ x ⟨hx₃.1, hx₄.1⟩)
  have call := atLeast_add (4 + 4) (4 + 4) _ _ c₁₂ c₃₄ (fun x hx hy => by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact dj _ _ hδ₁ hδ₃ n₁₃ x ⟨hx.1, hy.1⟩
    · exact dj _ _ hδ₁ hδ₄ n₁₄ x ⟨hx.1, hy.1⟩
    · exact dj _ _ hδ₂ hδ₃ n₂₃ x ⟨hx.1, hy.1⟩
    · exact dj _ _ hδ₂ hδ₄ n₂₄ x ⟨hx.1, hy.1⟩)
  exact atLeast_mono 16 _ _ (fun x hx => hx.elim (fun a => a.elim (fun a' => a'.2) (fun b' => b'.2))
    (fun b => b.elim (fun a' => a'.2) (fun b' => b'.2))) call

/-- **The same bounds from an odd last visiting lap.** Under the hypotheses of
`four_support_curves_and_sixteen_mask_cells_of_south_history_zero_of_gap_three` without the label premise, and for a
last lap `k < u` visiting `c` before `u` with `k` odd: four half-edges with label difference 1 and history labels 0, 0,
1 and 1 at `u`, pairwise not connected in the tiling at `u`, and at least sixteen pairwise different mask cells. -/
theorem four_support_curves_and_sixteen_mask_cells_of_last_pass_odd_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1)
    (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ)
    (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (k : Nat) (hk : k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0)) (hodd : k % 2 = 1) :
    (∃ q₁ q₂ q₃ q₄ : LatticeHalfEdge, labelDifference u v q₁ = 1 ∧ labelDifference u v q₂ = 1 ∧
      labelDifference u v q₃ = 1 ∧ labelDifference u v q₄ = 1 ∧
      historyParity Parity.blank blank_blockAligned u q₁ = 0 ∧ historyParity Parity.blank blank_blockAligned u q₂ = 0 ∧
      historyParity Parity.blank blank_blockAligned u q₃ = 1 ∧ historyParity Parity.blank blank_blockAligned u q₄ = 1 ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₁ q₂ ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₁ q₃ ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₁ q₄ ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₂ q₃ ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₂ q₄ ∧
      ¬ (tiling (lapIter u Parity.blank)).CurveConnected q₃ q₄) ∧ AtLeast 16 (returnMask u v) :=
  four_support_curves_and_sixteen_mask_cells_of_south_history_zero_of_gap_three u v ρ hu hv huv h hρ hgap c hc
    (((topRight_curve_rows_by_last_pass_parity_of_gap_three u v ρ hu hv huv h hρ hgap c hc).2 k hk).2.2.1.mp hodd)

/-- **Without sixteen different mask cells, the even alternative.** Under the hypotheses of
`four_support_curves_and_sixteen_mask_cells_of_south_history_zero_of_gap_three` without the label premise: if there
are not sixteen pairwise different cells of the return mask, then the actual history label at `u` of the south side of
the cell above `c` is 1, and every last lap `k < u` visiting `c` before `u` is even. -/
theorem north_history_one_of_not_sixteen_mask_cells_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
      (∀ d ∈ walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (hsmall : ¬ AtLeast 16 (returnMask u v)) :
    historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩ = 1 ∧
      ∀ k : Nat, (k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
        (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0)) → k % 2 = 0 := by
  obtain ⟨-, hcol⟩ :=
    PlateauNorthEdgeHistory.topRight_cell_even_and_south_history_eq_north_history u v hu hv huv h c hc
  have hb : historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1 := by
    rcases parity_cases (historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩) with h0 | h1
    · exact absurd
        (four_support_curves_and_sixteen_mask_cells_of_south_history_zero_of_gap_three u v ρ hu hv huv h hρ hgap c hc
          h0).2 hsmall
    · exact h1
  refine ⟨hcol.symm.trans hb, fun k hk => ?_⟩
  exact ((topRight_curve_rows_by_last_pass_parity_of_gap_three u v ρ hu hv huv h hρ hgap c hc).2 k hk).1.mpr hb

#print axioms atLeast_iff
#print axioms curveIncident_atLeast_four
#print axioms support_curve_atLeast_four_mask_cells_of_gap_three
#print axioms two_history_one_support_curves_and_eight_mask_cells_of_gap_three
#print axioms four_support_curves_and_sixteen_mask_cells_of_south_history_zero_of_gap_three
#print axioms four_support_curves_and_sixteen_mask_cells_of_last_pass_odd_of_gap_three
#print axioms north_history_one_of_not_sixteen_mask_cells_of_gap_three

end TurmiteLean.Highways.PlateauSupportCurveRows
