import TurmiteLean.Parity.Companions
import TurmiteLean.Parity.History
import TurmiteLean.Parity.Decision

/-!
# M6 decision domains and the decision formulas on actual history

For a block-aligned start σ₀ and an odd return index i the semantic objects of M6_DEPENDENCY_GRAPH.md §0 are
defined at exact times from the stage fields `lapIter j σ₀` (which are the actual return symbols by
`W_returnTime`): the origin curves Γ_j (`GammaCells`, `passCount`), the exchange sets F_j (`ExchangeSet`), the
companions attached by lap j in the T_j tiling (`AttachedArcs`, `AttachedCells` — A_i for j = i, the fossils
Φ_i for j = i+1, A_{i+2} for j = i+2, Φ_{i+2} for j = i+3), the stored domain
Π_i = cells(Φ_i) ∖ (cells(Γ_i) ∪ cells(Γ_{i+1})) (`PiDomain`) and K2_i (`K2`, with `K2_iff` proving the
equality with cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ cells(Φ_i)). No parity label enters a definition.

`StoredProjection`/`storedProjection` is the semantic projection D₂′(i) used here (arcs and pass counts of
Γ_i, Γ_{i+1}, their exchange sets, the attached and fossil arcs, visitedness on dom(N_i), and π on Π_i only);
`parity_recovered` proves the symbol parity on K2_i from the pass counts, the exchange sets and π.

The decision domains are M6's own: `Node7Domain` (on Γ_{i+3} passed once, off cells(Γ_{i+2}), off K2_i) and
`Node11Domain` (Π_{i+2}, off K2_i). `node7_extract`/`node11_extract` derive from membership alone the
untouchedness, the role arc on a lap-(i+2) companion (through the one-lap confinement lemma) or on a
lap-(i+3) fossil, the site witness and its curve incidence; `node7_history`/`node11_history` instantiate the
existing formula theorems with the odd-return certificate (origin label 1 by `originIter_odd`) and express the
result through `stageCertificate_eq_history` as actual crossing parities at T_i. The class is exactly the
actual returns of block-aligned starts.
-/

namespace TurmiteLean.Parity
open Classical

theorem lapIter_add (n m : Nat) (σ : SymbolField) : lapIter (n + m) σ = lapIter m (lapIter n σ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show lapIter (n + m + 1) σ = lapIter (m + 1) (lapIter n σ)
    rw [lapIter_succ', ih, ← lapIter_succ']

/-! ## The semantic objects at exact times -/

section Objects
variable (σ₀ : SymbolField)

/-- cells(Γ_j). -/
def GammaCells (j : Nat) (x : Cell) : Prop := GammaCell (lapIter j σ₀) x

/-- c_j(x): the pass multiplicity of Γ_j at x. -/
noncomputable def passCount (j : Nat) (x : Cell) : Nat := visitCount (lapIter j σ₀) x

/-- F_j: the exchange set of lap j. -/
def ExchangeSet (j : Nat) (x : Cell) : Prop := Exchanged (lapIter j σ₀) x

/-- The sites of lap j: cells passed once by Γ_j and exchanged by lap j, with a side of the other arc. -/
def SiteAt (j : Nat) (x : Cell) (u : Side) : Prop := AttachedAt (lapIter j σ₀) x u

/-- The arcs of the companions attached by lap j, in the T_j tiling: A_j (odd j) or the fossils Φ_{j−1}
(even j). -/
def AttachedArcs (j : Nat) (p : LatticeHalfEdge) : Prop := OnCompanion (lapIter j σ₀) p

/-- The cells of those companions. -/
def AttachedCells (j : Nat) (x : Cell) : Prop := CompanionCell (lapIter j σ₀) x

/-- Π_i = cells(Φ_i) ∖ (cells(Γ_i) ∪ cells(Γ_{i+1})), with Φ_i the fossils attached by lap i+1. -/
def PiDomain (i : Nat) (x : Cell) : Prop :=
  AttachedCells σ₀ (i + 1) x ∧ ¬ GammaCells σ₀ i x ∧ ¬ GammaCells σ₀ (i + 1) x

/-- K2_i = cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ Π_i. -/
def K2 (i : Nat) (x : Cell) : Prop := GammaCells σ₀ i x ∨ GammaCells σ₀ (i + 1) x ∨ PiDomain σ₀ i x

/-- K2_i equals cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ cells(Φ_i). -/
theorem K2_iff (i : Nat) (x : Cell) :
    K2 σ₀ i x ↔ GammaCells σ₀ i x ∨ GammaCells σ₀ (i + 1) x ∨ AttachedCells σ₀ (i + 1) x := by
  unfold K2 PiDomain
  constructor
  · rintro (h | h | ⟨h, _, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h0 : GammaCells σ₀ i x
      · exact Or.inl h0
      · by_cases h1 : GammaCells σ₀ (i + 1) x
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨h, h0, h1⟩)

/-- cells(Γ_{j+1}) ⊆ cells(Γ_j) ∪ cells of the companions attached by lap j; for j = i+1 this is
cells(Γ_{i+2}) ⊆ cells(Γ_{i+1}) ∪ cells(Φ_i). -/
theorem gammaCells_succ_subset (j : Nat) (x : Cell) (h : GammaCells σ₀ (j + 1) x) :
    GammaCells σ₀ j x ∨ AttachedCells σ₀ j x := by
  unfold GammaCells at h
  rw [lapIter_succ'] at h
  exact gammaCell_lap_confined _ x h

/-- dom(N_i): K2_i and its 4-neighbours. -/
def NDomain (i : Nat) (x : Cell) : Prop := K2 σ₀ i x ∨ ∃ s, K2 σ₀ i (neighbour x s)

end Objects

/-! ## The stored projection and parity recovery on K2 -/

/-- The semantic projection D₂′(i) used in this milestone: the arcs and pass counts of Γ_i and Γ_{i+1}, their
exchange sets, the attached-companion and fossil arcs, visitedness on dom(N_i), and π on Π_i only. -/
structure StoredProjection (σ₀ : SymbolField) (i : Nat) where
  G0 : LatticeHalfEdge → Prop
  c0 : Cell → Nat
  F0 : Cell → Prop
  att : LatticeHalfEdge → Prop
  G1 : LatticeHalfEdge → Prop
  c1 : Cell → Nat
  F1 : Cell → Prop
  fos : LatticeHalfEdge → Prop
  N : {x : Cell // NDomain σ₀ i x} → Bool
  π : {x : Cell // PiDomain σ₀ i x} → Parity

/-- The projection of the actual stage states. -/
noncomputable def storedProjection (σ₀ : SymbolField) (i : Nat) : StoredProjection σ₀ i where
  G0 := OnGamma (lapIter i σ₀)
  c0 := visitCount (lapIter i σ₀)
  F0 := Exchanged (lapIter i σ₀)
  att := OnCompanion (lapIter i σ₀)
  G1 := OnGamma (lapIter (i + 1) σ₀)
  c1 := visitCount (lapIter (i + 1) σ₀)
  F1 := Exchanged (lapIter (i + 1) σ₀)
  fos := OnCompanion (lapIter (i + 1) σ₀)
  N := fun x => visitedIter i σ₀ emptyVisited x.val
  π := fun x => parity (lapIter i σ₀ x.val)

/-- The parity recovered from the stored data on K2_i. -/
noncomputable def recoveredParity (σ₀ : SymbolField) (i : Nat) (S : StoredProjection σ₀ i) (x : Cell) :
    Parity :=
  if GammaCells σ₀ i x then (if S.c0 x = 1 then (if S.F0 x then 1 else 0) else 0)
  else if GammaCells σ₀ (i + 1) x then (if S.c1 x = 1 then (if S.F1 x then 1 else 0) else 0)
  else if h : PiDomain σ₀ i x then S.π ⟨x, h⟩ else 0

/-- On an origin-curve cell the symbol parity is the exchange indicator of a singly passed cell and 0 for a
doubly passed one (H1). -/
theorem parity_on_gamma (σ : SymbolField) (h1 : H1 σ) (x : Cell) (hx : GammaCell σ x) :
    parity (σ x) = if visitCount σ x = 1 then (if Exchanged σ x then 1 else 0) else 0 := by
  have hpos := (gammaCell_iff σ x).mp hx
  rcases visitCount_cases σ x with h | h | h
  · omega
  · simp only [h, ↓reduceIte]
    by_cases he : Exchanged σ x
    · simp only [he, ↓reduceIte]
      exact (exchanged_single_iff σ x h).mp he
    · simp only [he, ↓reduceIte]
      rcases parity_cases (parity (σ x)) with hp | hp
      · exact hp
      · exact absurd ((exchanged_single_iff σ x h).mpr hp) he
  · have : ¬ visitCount σ x = 1 := by omega
    simp only [this, ↓reduceIte]
    exact h1 x h

/-- The symbol parity on K2_i is recovered from the stored pass counts, exchange sets and π. -/
theorem parity_recovered (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (x : Cell)
    (hx : K2 σ₀ i x) :
    parity (lapIter i σ₀ x) = recoveredParity σ₀ i (storedProjection σ₀ i) x := by
  unfold recoveredParity
  by_cases h0 : GammaCells σ₀ i x
  · simp only [h0, ↓reduceIte]
    exact parity_on_gamma _ (stageH1 σ₀ hb i) x h0
  · simp only [h0, ↓reduceIte]
    by_cases h1 : GammaCells σ₀ (i + 1) x
    · simp only [h1, ↓reduceIte]
      have hu : Untouched (lapIter i σ₀) x := (not_gammaCell_iff _ x).mp h0
      have hs : lapIter (i + 1) σ₀ x = lapIter i σ₀ x := by
        rw [lapIter_succ']
        exact untouched_symbol hu
      show parity (lapIter i σ₀ x) = _
      rw [← hs]
      exact parity_on_gamma _ (stageH1 σ₀ hb (i + 1)) x h1
    · simp only [h1, ↓reduceIte]
      have hp : PiDomain σ₀ i x := by
        rcases hx with h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact h
      simp only [hp, ↓reduceDIte]
      rfl

/-! ## The decision domains and their extracted premises -/

section Domains
variable (σ₀ : SymbolField)

/-- The unknown node-(7) cells: on Γ_{i+3} passed once, off cells(Γ_{i+2}), off K2_i. -/
def Node7Domain (i : Nat) (y : Cell) : Prop :=
  passCount σ₀ (i + 3) y = 1 ∧ ¬ GammaCells σ₀ (i + 2) y ∧ ¬ K2 σ₀ i y

/-- The unknown node-(11) cells: Π_{i+2} (the lap-(i+3) fossils' cells off Γ_{i+2} and Γ_{i+3}), off K2_i. -/
def Node11Domain (i : Nat) (z : Cell) : Prop := PiDomain σ₀ (i + 2) z ∧ ¬ K2 σ₀ i z

/-- A cell off K2_i and off Γ_{i+2} is untouched during laps i, i+1, i+2. -/
theorem untouched_of_not_K2 (i : Nat) (y : Cell) (h : ¬ K2 σ₀ i y) (h2 : ¬ GammaCells σ₀ (i + 2) y) :
    UntouchedDuring (lapIter i σ₀) 3 y := by
  intro j hj
  rw [← lapIter_add, ← not_gammaCell_iff]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact fun hg => h (Or.inl hg)
  · exact fun hg => h (Or.inr (Or.inl hg))
  · exact h2

/-- **Node-(7) extraction.** Membership alone gives untouchedness during laps i, i+1, i+2, a role arc of y on
Γ_{i+3} lying on a lap-(i+2) attached companion, and the site witness with its curve incidence. -/
theorem node7_extract (i : Nat) (y : Cell) (h : Node7Domain σ₀ i y) :
    UntouchedDuring (lapIter i σ₀) 3 y ∧
    ∃ a, OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩ ∧
      ∃ x u, SiteAt σ₀ (i + 2) x u ∧ (tiling (lapIter (i + 2) σ₀)).CurveConnected ⟨x, u⟩ ⟨y, a⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨untouched_of_not_K2 σ₀ i y h3 h2, ?_⟩
  have : ∃ a, OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩ := by
    rcases (visitCount_one_iff _ y).mp h1 with ⟨ha, _⟩ | ⟨_, ha⟩
    · exact ⟨_, ha⟩
    · exact ⟨_, ha⟩
  obtain ⟨a, ha⟩ := this
  refine ⟨a, ha, ?_⟩
  have ha' : OnGamma (lapSymbols (lapIter (i + 2) σ₀)) ⟨y, a⟩ := by
    rw [← lapIter_succ']
    exact ha
  exact gamma_lap_arc_on_companion _ y a ha' h2

/-- Every arc of y on Γ_{i+3} lies on a lap-(i+2) attached companion, with its site witness. -/
theorem node7_role_arc (i : Nat) (y : Cell) (h : Node7Domain σ₀ i y) (a : Side)
    (ha : OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩) :
    ∃ x u, SiteAt σ₀ (i + 2) x u ∧ (tiling (lapIter (i + 2) σ₀)).CurveConnected ⟨x, u⟩ ⟨y, a⟩ := by
  have ha' : OnGamma (lapSymbols (lapIter (i + 2) σ₀)) ⟨y, a⟩ := by
    rw [← lapIter_succ']
    exact ha
  exact gamma_lap_arc_on_companion _ y a ha' h.2.1

/-- **Node-(11) extraction.** Membership alone gives untouchedness during laps i, i+1, i+2, avoidance of
Γ_{i+3}, and a fossil arc of z with its site witness in the T_{i+3} tiling. -/
theorem node11_extract (i : Nat) (z : Cell) (h : Node11Domain σ₀ i z) :
    UntouchedDuring (lapIter i σ₀) 3 z ∧ ¬ GammaCells σ₀ (i + 3) z ∧
    ∃ f x u, SiteAt σ₀ (i + 3) x u ∧ (tiling (lapIter (i + 3) σ₀)).CurveConnected ⟨x, u⟩ ⟨z, f⟩ := by
  obtain ⟨⟨hf, h2, h3⟩, hk⟩ := h
  refine ⟨untouched_of_not_K2 σ₀ i z hk h2, h3, ?_⟩
  obtain ⟨f, x, u, hx, hc⟩ := hf
  exact ⟨f, x, u, hx, hc⟩

/-- The tile of a decision cell is the same at T_i and T_{i+3} (P1), so "the other arc" is the same at both
times. -/
theorem tile_unchanged_of_untouched (i : Nat) (y : Cell) (hy : UntouchedDuring (lapIter i σ₀) 3 y) :
    tiling (lapIter (i + 3) σ₀) y = tiling (lapIter i σ₀) y := by
  rw [lapIter_add]
  exact iter_tile 3 y hy

/-- A side off a given arc always exists. -/
theorem exists_other_side (t : Tile) (a : Side) : ∃ b, b ≠ a ∧ b ≠ t.mate a := by
  refine ⟨if a = .north ∨ t.mate a = .north then .south else .north, ?_⟩
  cases t <;> cases a <;> decide

end Domains

/-! ## The odd-return certificate and the formulas on actual history -/

theorem originIter_odd (i : Nat) (hi : i % 2 = 1) : originIter i 0 = 1 := by
  rw [originIter_eq, parity_zero_add]
  exact Fin.ext hi

/-- The certificate at the odd return T_i, with origin label 1. -/
noncomputable def oddCertificate (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) :
    Certificate (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) 1 :=
  (stageCertificate σ₀ hb i).castOrigin (originIter_odd i hi)

/-- The actual crossing parity of a half-edge at the return T_i. -/
noncomputable def historyParity (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat)
    (p : LatticeHalfEdge) : Parity :=
  ⟨(W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters p % 2, Nat.mod_lt _ (by decide)⟩

theorem oddCertificate_τ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1)
    (p : LatticeHalfEdge) : (oddCertificate σ₀ hb i hi).τ p = historyParity σ₀ hb i p := by
  show (stageCertificate σ₀ hb i).τ p = _
  exact stageCertificate_eq_history σ₀ hb i p

/-- **Node (7′) on actual history.** For a block-aligned start, an odd return i, a cell y of the node-(7)
domain, an arc a of y on Γ_{i+3} and a side b of y's other arc: the parity of y's symbol at T_{i+3} is the
actual crossing parity, at T_i, of y's other arc. -/
theorem node7_history (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (y : Cell)
    (h : Node7Domain σ₀ i y) (a : Side) (ha : OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩)
    (b : Side) (hb1 : b ≠ a) (hb2 : b ≠ (tiling (lapIter (i + 3) σ₀) y).mate a) :
    parity (lapIter (i + 3) σ₀ y) = historyParity σ₀ hb i ⟨y, b⟩ := by
  obtain ⟨hy, _⟩ := node7_extract σ₀ i y h
  obtain ⟨x, u, ⟨hx1, hx, hu⟩, hinc⟩ := node7_role_arc σ₀ i y h a ha
  have hb2' : b ≠ (tiling (lapIter i σ₀) y).mate a := by
    rw [← tile_unchanged_of_untouched σ₀ i y hy]
    exact hb2
  rw [lapIter_add i 2 σ₀] at hx1 hx hu hinc
  rw [lapIter_add i 3 σ₀, ← oddCertificate_τ σ₀ hb i hi]
  exact (oddCertificate σ₀ hb i hi).node7_formula y hy x hx1 hx u hu a hinc b hb1 hb2'

/-- The node-(7) bit decides membership of F_{i+3}: lap i+3 exchanges y iff the actual crossing count at
T_i of y's other arc is odd. -/
theorem node7_exchange_history (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1)
    (y : Cell) (h : Node7Domain σ₀ i y) (a : Side) (ha : OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩)
    (b : Side) (hb1 : b ≠ a) (hb2 : b ≠ (tiling (lapIter (i + 3) σ₀) y).mate a) :
    ExchangeSet σ₀ (i + 3) y ↔ historyParity σ₀ hb i ⟨y, b⟩ = 1 := by
  unfold ExchangeSet
  rw [exchanged_single_iff _ y h.1, node7_history σ₀ hb i hi y h a ha b hb1 hb2]

/-- **Node (11′) on actual history.** For a block-aligned start, an odd return i, a cell z of the node-(11)
domain, a fossil arc f of z (on a lap-(i+3) fossil) and a side b of z's other arc — which may itself be a
fossil arc: the parity of z's symbol at T_{i+2}, the stored π_{i+2}(z), is the complement of the actual
crossing parity, at T_i, of z's other arc. -/
theorem node11_history (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (z : Cell)
    (h : Node11Domain σ₀ i z) (f : Side) (hf : AttachedArcs σ₀ (i + 3) ⟨z, f⟩)
    (b : Side) (hb1 : b ≠ f) (hb2 : b ≠ (tiling (lapIter (i + 3) σ₀) z).mate f) :
    parity (lapIter (i + 2) σ₀ z) = 1 + historyParity σ₀ hb i ⟨z, b⟩ := by
  obtain ⟨hz, _, _⟩ := node11_extract σ₀ i z h
  obtain ⟨w, u, ⟨hw1, hw, hu⟩, hinc⟩ := hf
  have hb2' : b ≠ (tiling (lapIter i σ₀) z).mate f := by
    rw [← tile_unchanged_of_untouched σ₀ i z hz]
    exact hb2
  rw [lapIter_add i 3 σ₀] at hw1 hw hu hinc
  rw [lapIter_add i 2 σ₀, ← oddCertificate_τ σ₀ hb i hi]
  exact (oddCertificate σ₀ hb i hi).node11_formula z hz w hw1 hw u hu f hinc b hb1 hb2'

/-- Every node-(11) cell has a fossil arc with its site witness, so `node11_history` applies to it. -/
theorem node11_has_fossil_arc (σ₀ : SymbolField) (i : Nat) (z : Cell) (h : Node11Domain σ₀ i z) :
    ∃ f, AttachedArcs σ₀ (i + 3) ⟨z, f⟩ := by
  obtain ⟨_, _, f, x, u, hx, hc⟩ := node11_extract σ₀ i z h
  exact ⟨f, x, u, hx, hc⟩

/-! ## The blank start -/

theorem node7_history_blank (i : Nat) (hi : i % 2 = 1) (y : Cell) (h : Node7Domain blank i y) (a : Side)
    (ha : OnGamma (lapIter (i + 3) blank) ⟨y, a⟩) (b : Side) (hb1 : b ≠ a)
    (hb2 : b ≠ (tiling (lapIter (i + 3) blank) y).mate a) :
    parity (lapIter (i + 3) blank y) = historyParity blank blank_blockAligned i ⟨y, b⟩ :=
  node7_history blank blank_blockAligned i hi y h a ha b hb1 hb2

theorem node11_history_blank (i : Nat) (hi : i % 2 = 1) (z : Cell) (h : Node11Domain blank i z) (f : Side)
    (hf : AttachedArcs blank (i + 3) ⟨z, f⟩) (b : Side) (hb1 : b ≠ f)
    (hb2 : b ≠ (tiling (lapIter (i + 3) blank) z).mate f) :
    parity (lapIter (i + 2) blank z) = 1 + historyParity blank blank_blockAligned i ⟨z, b⟩ :=
  node11_history blank blank_blockAligned i hi z h f hf b hb1 hb2

end TurmiteLean.Parity
