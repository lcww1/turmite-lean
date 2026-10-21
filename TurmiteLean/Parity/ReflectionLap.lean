import TurmiteLean.Parity.Reflection
import TurmiteLean.Parity.DecisionDomains

/-!
# One-lap preservation of reflection symmetry, its iteration, and symmetry of the actual returns

The reflection correspondence of the lap's ingredients under a reflection-invariant symbol field: visit
counts (`visitCount_reflect` — the raw reflection maps the arcs of a cell onto the arcs of the image cell
and the origin curve is invariant), the exchange set (`exchanged_reflect`), the Γ-indicator on half-edges
(`gammaIndicator_reflect`). Hence the exact lap update preserves symbol-field symmetry
(`lapSymbols_reflect`), visited-set symmetry (`lapVisited_reflect`) and counter symmetry
(`lapCounters_reflect`), and so do the iterates (`lapIter_reflect`, `visitedIter_reflect`,
`countersIter_reflect`). No finiteness or H1 enters these abstract statements; they enter the transfer to
the ACTUAL execution, which is the completed chain `W_returnTime` (block alignment ⇒ finite rotor support
and H1 at every stage ⇒ the exact one-lap realisation): at every return `T_i` of a block-aligned,
reflection-invariant start, the actual symbol field (`return_symbols_reflect`), the actual visited set
(`return_visited_reflect`) and the actual natural-number crossing counters (`return_counters_reflect`,
`counters_mirror`) are reflection-symmetric — stated field by field. The marked head is governed by its
return convention: it is the incoming axis edge (`return_head`), whose raw reflection is the other
representative of the same physical edge, so the whole `WalkerState` is NOT claimed fixed by the raw
reflection; and nothing asserts one-step equivariance of the genuine walker — the target is completed laps
and returns.

**Mirrored history.** The counts are the counters of the actual moves already formalised
(`W_counters_eq_moves`), transferred by `W_returnTime_counters`; no replacement counter is introduced and
nothing is inferred from the final tiling alone. Crossing parities agree on reflected physical edges
(`historyParity_reflect`, `historyParity_reflectEntry`), and labels agree on mirror-image curve components
at EVERY return, even returns included (`mirror_label_eq`, through `history_constant_on_curve`, which
needs no oddness). The blank-start corollaries instantiate σ₀ = 0.
-/

namespace TurmiteLean.Parity
open Classical

section LapEquivariance
variable {σ : SymbolField}

/-- **Visit multiplicities are mirrored.** -/
theorem visitCount_reflect (hρ : ReflInvariant σ) (x : Cell) : visitCount σ (reflectCell x) = visitCount σ x := by
  rcases visitCount_cases σ x with h0 | h1 | h2
  · rw [h0]
    apply (visitCount_zero_iff σ _).mpr
    intro s
    rw [onGamma_reflect_side hρ]
    exact (visitCount_zero_iff σ x).mp h0 _
  · rw [h1]
    rcases visitCount_cases σ (reflectCell x) with g0 | g1 | g2
    · exfalso
      have hall := (visitCount_zero_iff σ _).mp g0
      have hx0 : visitCount σ x = 0 := by
        apply (visitCount_zero_iff σ x).mpr
        intro s hs
        apply hall (reflectSide s)
        rw [onGamma_reflect_side hρ, reflectSide_involutive]
        exact hs
      omega
    · exact g1
    · exfalso
      have hall := (visitCount_two_iff σ _).mp g2
      have hx2 : visitCount σ x = 2 := by
        apply (visitCount_two_iff σ x).mpr
        intro s
        have h := hall (reflectSide s)
        rw [onGamma_reflect_side hρ, reflectSide_involutive] at h
        exact h
      omega
  · rw [h2]
    apply (visitCount_two_iff σ _).mpr
    intro s
    rw [onGamma_reflect_side hρ]
    exact (visitCount_two_iff σ x).mp h2 _

/-- **The exact lap update preserves symbol-field symmetry.** -/
theorem lapSymbols_reflect (hρ : ReflInvariant σ) : ReflInvariant (lapSymbols σ) := by
  intro c
  unfold lapSymbols
  rw [hρ c, visitCount_reflect hρ c]

/-- The exchange set is mirrored. -/
theorem exchanged_reflect (hρ : ReflInvariant σ) (x : Cell) : Exchanged σ (reflectCell x) ↔ Exchanged σ x := by
  unfold Exchanged
  rw [lapSymbols_reflect hρ x, hρ x]

theorem gammaIndicator_reflect (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    gammaIndicator σ (reflectHalfEdge p) = gammaIndicator σ p := by
  unfold gammaIndicator
  by_cases h : OnGamma σ p
  · have h1 : OnGamma σ (reflectHalfEdge p) = True := eq_true ((onGamma_reflect hρ p).mpr h)
    have h2 : OnGamma σ p = True := eq_true h
    simp only [h1, h2, ↓reduceIte]
  · have h1 : OnGamma σ (reflectHalfEdge p) = False := eq_false (fun h' => h ((onGamma_reflect hρ p).mp h'))
    have h2 : OnGamma σ p = False := eq_false h
    simp only [h1, h2, ↓reduceIte]

theorem gammaParity_reflect (hρ : ReflInvariant σ) (p : LatticeHalfEdge) :
    gammaParity σ (reflectHalfEdge p) = gammaParity σ p := by
  unfold gammaParity
  by_cases h : OnGamma σ p
  · have h1 : OnGamma σ (reflectHalfEdge p) = True := eq_true ((onGamma_reflect hρ p).mpr h)
    have h2 : OnGamma σ p = True := eq_true h
    simp only [h1, h2, ↓reduceIte]
  · have h1 : OnGamma σ (reflectHalfEdge p) = False := eq_false (fun h' => h ((onGamma_reflect hρ p).mp h'))
    have h2 : OnGamma σ p = False := eq_false h
    simp only [h1, h2, ↓reduceIte]

/-- A reflection-symmetric visited set. -/
def VisitedReflInvariant (V : Cell → Bool) : Prop := ∀ c, V (reflectCell c) = V c

/-- Reflection-symmetric counters: equal counts on reflected half-edges. -/
def CountersReflInvariant (t : Counters) : Prop := ∀ p, t (reflectHalfEdge p) = t p

theorem lapVisited_reflect (hρ : ReflInvariant σ) {V : Cell → Bool} (hV : VisitedReflInvariant V) :
    VisitedReflInvariant (lapVisited σ V) := by
  intro c
  unfold lapVisited
  rw [hV c, visitCount_reflect hρ c]

theorem lapCounters_reflect (hρ : ReflInvariant σ) {t : Counters} (ht : CountersReflInvariant t) :
    CountersReflInvariant (lapCounters σ t) := by
  intro p
  unfold lapCounters
  rw [ht p, gammaIndicator_reflect hρ p]

end LapEquivariance

/-! ## Iteration -/

theorem lapIter_reflect : ∀ (k : Nat) (σ : SymbolField), ReflInvariant σ → ReflInvariant (lapIter k σ)
  | 0, _, h => h
  | k + 1, σ, h => lapIter_reflect k (lapSymbols σ) (lapSymbols_reflect h)

theorem visitedIter_reflect : ∀ (k : Nat) (σ : SymbolField) (V : Cell → Bool), ReflInvariant σ →
    VisitedReflInvariant V → VisitedReflInvariant (visitedIter k σ V)
  | 0, _, _, _, hV => hV
  | k + 1, σ, V, h, hV => visitedIter_reflect k (lapSymbols σ) (lapVisited σ V) (lapSymbols_reflect h) (lapVisited_reflect h hV)

theorem countersIter_reflect : ∀ (k : Nat) (σ : SymbolField) (t : Counters), ReflInvariant σ →
    CountersReflInvariant t → CountersReflInvariant (countersIter k σ t)
  | 0, _, _, _, ht => ht
  | k + 1, σ, t, h, ht => countersIter_reflect k (lapSymbols σ) (lapCounters σ t) (lapSymbols_reflect h) (lapCounters_reflect h ht)

theorem emptyVisited_reflInvariant : VisitedReflInvariant emptyVisited := fun _ => rfl
theorem zeroCounters_reflInvariant : CountersReflInvariant zeroCounters := fun _ => rfl

/-! ## The actual returns -/

section Returns
variable (σ₀ : SymbolField) (hb : BlockAligned σ₀)

/-- The stage field is symmetric at every stage. -/
theorem stage_reflect (hρ : ReflInvariant σ₀) (i : Nat) : ReflInvariant (lapIter i σ₀) := lapIter_reflect i σ₀ hρ

/-- **The actual symbol field at every return is reflection-symmetric** (through `W_returnTime`). -/
theorem return_symbols_reflect (hρ : ReflInvariant σ₀) (i : Nat) :
    ReflInvariant (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols := by
  rw [W_returnTime_symbols σ₀ hb i]
  exact lapIter_reflect i σ₀ hρ

/-- **The actual visited set at every return is reflection-symmetric.** -/
theorem return_visited_reflect (hρ : ReflInvariant σ₀) (i : Nat) :
    VisitedReflInvariant (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited := by
  rw [W_returnTime_visited σ₀ hb i]
  exact visitedIter_reflect i σ₀ emptyVisited hρ emptyVisited_reflInvariant

/-- **The actual crossing counters at every return are reflection-symmetric.** -/
theorem return_counters_reflect (hρ : ReflInvariant σ₀) (i : Nat) :
    CountersReflInvariant (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters := by
  rw [W_returnTime_counters σ₀ hb i]
  exact countersIter_reflect i σ₀ zeroCounters hρ zeroCounters_reflInvariant

/-- The actual counters are cross-consistent at every time. -/
theorem W_crossConsistent (n : Nat) : CrossConsistent (W σ₀ n).counters :=
  run_crossConsistent n _ (fun _ => rfl)

/-- The head at a return is the incoming axis edge — governed by the return convention, not by the raw
reflection (which sends the axis edge to its other representative). -/
theorem return_head (i : Nat) : incoming (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)) = axisEdge :=
  (atOrigin_iff _).mp (atOrigin_W_returnTime σ₀ hb i)

/-- The frozen tiling at a return is reflection-equivariant. -/
theorem return_tiling_reflect (hρ : ReflInvariant σ₀) (i : Nat) (c : Cell) :
    tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols (reflectCell c) =
      (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols c).switch :=
  tiling_reflect (return_symbols_reflect σ₀ hb hρ i) c

theorem return_connected_reflect (hρ : ReflInvariant σ₀) (i : Nat) {p q : LatticeHalfEdge}
    (h : (tiling (lapIter i σ₀)).CurveConnected p q) :
    (tiling (lapIter i σ₀)).CurveConnected (reflectHalfEdge p) (reflectHalfEdge q) :=
  connected_reflect (lapIter_reflect i σ₀ hρ) h

theorem return_onGamma_reflect (hρ : ReflInvariant σ₀) (i : Nat) (p : LatticeHalfEdge) :
    OnGamma (lapIter i σ₀) (reflectHalfEdge p) ↔ OnGamma (lapIter i σ₀) p :=
  onGamma_reflect (lapIter_reflect i σ₀ hρ) p

/-! ### Mirrored history counts and parities -/

/-- **Equal natural-number crossing counts on reflected physical edges at every return** — the counters of
the actual moves, nothing else. -/
theorem counters_mirror (hρ : ReflInvariant σ₀) (i : Nat) (p : LatticeHalfEdge) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters (reflectHalfEdge p) =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters p :=
  return_counters_reflect σ₀ hb hρ i p

/-- The same on the entry-preserving representative (cross-consistency of the actual counters). -/
theorem counters_mirror_entry (hρ : ReflInvariant σ₀) (i : Nat) (p : LatticeHalfEdge) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters (reflectEntry p) =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters p := by
  unfold reflectEntry
  rw [W_crossConsistent σ₀ _ (reflectHalfEdge p), counters_mirror σ₀ hb hρ i p]

/-- Crossing parities agree on reflected physical edges at every return. -/
theorem historyParity_reflect (hρ : ReflInvariant σ₀) (i : Nat) (p : LatticeHalfEdge) :
    historyParity σ₀ hb i (reflectHalfEdge p) = historyParity σ₀ hb i p := by
  apply Fin.ext
  show (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters (reflectHalfEdge p) % 2 =
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters p % 2
  rw [counters_mirror σ₀ hb hρ i p]

theorem historyParity_reflectEntry (hρ : ReflInvariant σ₀) (i : Nat) (p : LatticeHalfEdge) :
    historyParity σ₀ hb i (reflectEntry p) = historyParity σ₀ hb i p := by
  apply Fin.ext
  show (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters (reflectEntry p) % 2 =
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters p % 2
  rw [counters_mirror_entry σ₀ hb hρ i p]

/-- **Mirror-image curve components carry equal labels** at every return (even returns included): a
half-edge on the reflected image of p's component has p's crossing parity. -/
theorem mirror_label_eq (hρ : ReflInvariant σ₀) (i : Nat) {p q : LatticeHalfEdge}
    (h : (tiling (lapIter i σ₀)).CurveConnected (reflectHalfEdge p) q) :
    historyParity σ₀ hb i q = historyParity σ₀ hb i p := by
  have h1 := history_constant_on_curve σ₀ hb i h
  unfold historyParity
  apply Fin.ext
  show (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters q % 2 =
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters p % 2
  rw [← h1, counters_mirror σ₀ hb hρ i p]

/-- The same with the entry-preserving image. -/
theorem mirror_label_eq_entry (hρ : ReflInvariant σ₀) (i : Nat) {p q : LatticeHalfEdge}
    (h : (tiling (lapIter i σ₀)).CurveConnected (reflectEntry p) q) :
    historyParity σ₀ hb i q = historyParity σ₀ hb i p := by
  apply mirror_label_eq σ₀ hb hρ i
  exact (tiling (lapIter i σ₀)).curveGraph.connected_trans
    ((AlternatingGraph.Connected.refl (G := (tiling (lapIter i σ₀)).curveGraph) _).segment) h

/-- Labels of a component and of its mirror image agree, half-edge by half-edge. -/
theorem mirror_component_labels (hρ : ReflInvariant σ₀) (i : Nat) {p q : LatticeHalfEdge}
    (h : (tiling (lapIter i σ₀)).CurveConnected p q) :
    historyParity σ₀ hb i (reflectHalfEdge q) = historyParity σ₀ hb i p := by
  rw [historyParity_reflect σ₀ hb hρ i q]
  have h1 := history_constant_on_curve σ₀ hb i h
  unfold historyParity
  apply Fin.ext
  exact h1.symm

end Returns

/-! ## Blank-start corollaries -/

/-- The blank start is reflection-invariant. -/
theorem blank_reflInvariant : ReflInvariant (blank : SymbolField) := fun _ => rfl

theorem blank_return_symbols_reflect (i : Nat) :
    ReflInvariant (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols :=
  return_symbols_reflect blank blank_blockAligned blank_reflInvariant i

theorem blank_return_visited_reflect (i : Nat) :
    VisitedReflInvariant (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).visited :=
  return_visited_reflect blank blank_blockAligned blank_reflInvariant i

theorem blank_counters_mirror (i : Nat) (p : LatticeHalfEdge) :
    (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).counters (reflectHalfEdge p) =
      (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).counters p :=
  counters_mirror blank blank_blockAligned blank_reflInvariant i p

theorem blank_mirror_label_eq (i : Nat) {p q : LatticeHalfEdge}
    (h : (tiling (lapIter i blank)).CurveConnected (reflectHalfEdge p) q) :
    historyParity blank blank_blockAligned i q = historyParity blank blank_blockAligned i p :=
  mirror_label_eq blank blank_blockAligned blank_reflInvariant i h

end TurmiteLean.Parity
