import TurmiteLean.Parity.ContactIndex
import TurmiteLean.Parity.RequestLocalisation

/-!
# Last contact II: persistence of the fixed current component after its last contact

**Transfer between tilings.** `connected_iff_of_agree`: if two configurations T and T' agree at every cell of the
T-component of p, then a half-edge is T'-connected to p exactly when it is T-connected to p — a two-way connectivity
equivalence with BOTH directions proved by induction on connectivity (the template of the reviewed
`connected_iff_of_untouched`). The agreement is assumed on the cells of the T-component only; nothing assumes that
the T'-component is already the T-component.

**After the last contact.** Let j be the last contact of the fixed T_i component K of p (`LastContact σ₀ i p j`).

* Every cell of K is untouched during laps j+1, …, i−1 (`lastContact_untouched`; packaged as
  `UntouchedDuring (lapIter m σ₀) d` whenever j < m and m + d ≤ i, `lastContact_untouchedDuring`): a lap m with
  j < m < i that touched a cell of K would put that cell on Γ_m (`not_gammaCell_iff`), a later contact.
* K is the component of p at every return from j+1 through i: for j < m ≤ i and every half-edge q,
  `(tiling (lapIter m σ₀)).CurveConnected p q ↔ (tiling (lapIter i σ₀)).CurveConnected p q`
  (`lastContact_component`) — the tiles of T_m and T_i agree on the cells of K (the reviewed `iter_tile` through
  `lapIter_add`), and `connected_iff_of_agree` transfers the T_i component to T_m.
* The actual crossing counters and parities of every cell of K at the absolute return time of m, j < m ≤ i, are
  those at the return time of i (`lastContact_counters`: the reviewed `W_returnTime_counters`, `countersIter_add`
  and `iter_counters`). σ₀ and the absolute return times from the original start are kept; nothing is restarted.

**Through T_{i+3}.** For a component with the reviewed `ComponentCertificate σ₀ i p`, its untouchedness during laps
i, i+1 and i+2 extends these conclusions: untouched during laps j+1, …, i+2
(`ComponentCertificate.lastContact_untouched_later`), the same component at every return j+1, …, i+3
(`ComponentCertificate.lastContact_component_later`, through `ComponentCertificate.same`), and the same actual
counters and parities there (`ComponentCertificate.lastContact_preserved_later`, through
`ComponentCertificate.walker`).

Not claimed: anything beyond T_{i+3}; anything about the values of the preserved counters or parities.
-/

namespace TurmiteLean.Parity

/-! ## Transferring a component between tilings that agree on its cells -/

/-- **A component transfers between two tilings that agree on all of its cells** — a two-way connectivity
equivalence, both directions proved. If T' agrees with T at every cell of the T-component of p, then a half-edge is
T'-connected to p exactly when it is T-connected to p. From T'-connectivity to T-connectivity: induction on the
T'-path; a segment step is tiling-independent, and at a tile-arc step the induction hypothesis places the departure
half-edge in the T-component, where the two tiles agree, so the two in-cell mates agree. From T-connectivity to
T'-connectivity: induction on the T-path; the departure half-edge of a tile-arc step lies in the T-component by
the step's own premise. The agreement is assumed on the T-component only. -/
theorem connected_iff_of_agree (T T' : Configuration) (p : LatticeHalfEdge)
    (h : ∀ q, T.CurveConnected p q → T' q.cell = T q.cell) (q : LatticeHalfEdge) :
    T'.CurveConnected p q ↔ T.CurveConnected p q := by
  have hint : ∀ r : LatticeHalfEdge, T.CurveConnected p r → T'.internal r = T.internal r := by
    intro r hr
    show (⟨r.cell, (T' r.cell).mate r.side⟩ : LatticeHalfEdge) = ⟨r.cell, (T r.cell).mate r.side⟩
    rw [h r hr]
  constructor
  · intro h'
    induction h' with
    | refl => exact .refl _
    | segment _ ih => exact ih.segment
    | @repairing r _ ih =>
      change T.CurveConnected p (T'.internal r)
      rw [hint r ih]
      exact ih.repairing
  · intro h'
    induction h' with
    | refl => exact .refl _
    | segment _ ih => exact ih.segment
    | @repairing r hr ih =>
      change T'.CurveConnected p (T.internal r)
      rw [← hint r hr]
      exact ih.repairing

/-! ## After the last contact -/

section Persistence
variable {σ₀ : SymbolField} {i : Nat} {p : LatticeHalfEdge} {j : Nat}

/-- **Every cell of the fixed component is untouched during laps j+1, …, i−1.** A lap m with j < m < i touching a
cell of the component would put that cell on Γ_m (`not_gammaCell_iff`) — a contact later than the last one. -/
theorem lastContact_untouched (hj : LastContact σ₀ i p j) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) : ∀ m, j < m → m < i → Untouched (lapIter m σ₀) w := by
  intro m hm1 hm2
  have hng : ¬ GammaCells σ₀ m w := fun hg => hj.2.2 m hm1 hm2 ⟨w, s, hw, hg⟩
  exact (not_gammaCell_iff (lapIter m σ₀) w).mp hng

/-- The same, packaged for the reviewed transport lemmas: untouched during the d laps from the stage field of m,
whenever j < m and m + d ≤ i. -/
theorem lastContact_untouchedDuring (hj : LastContact σ₀ i p j) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (m d : Nat) (hm : j < m) (hmd : m + d ≤ i) :
    UntouchedDuring (lapIter m σ₀) d w := by
  intro k hk
  rw [← lapIter_add m k σ₀]
  exact lastContact_untouched hj w s hw (m + k) (by omega) (by omega)

/-- **The same component at every return from j+1 through i.** For j < m ≤ i and every half-edge q, q is
T_m-connected to p exactly when it is T_i-connected to p — a two-way equivalence. The tiles of T_m and T_i agree on
every cell of the T_i component (`iter_tile` through `lapIter_add`, from `lastContact_untouchedDuring`), and
`connected_iff_of_agree` transfers the T_i component to T_m. -/
theorem lastContact_component (hj : LastContact σ₀ i p j) (m : Nat) (hm1 : j < m) (hm2 : m ≤ i) :
    ∀ q, (tiling (lapIter m σ₀)).CurveConnected p q ↔ (tiling (lapIter i σ₀)).CurveConnected p q := by
  obtain ⟨d, rfl⟩ : ∃ d, i = m + d := ⟨i - m, by omega⟩
  intro q
  have hagree : ∀ r, (tiling (lapIter (m + d) σ₀)).CurveConnected p r →
      tiling (lapIter m σ₀) r.cell = tiling (lapIter (m + d) σ₀) r.cell := by
    intro r hr
    have hU : UntouchedDuring (lapIter m σ₀) d r.cell :=
      lastContact_untouchedDuring hj r.cell r.side hr m d hm1 (Nat.le_refl _)
    rw [lapIter_add m d σ₀]
    exact (iter_tile d r.cell hU).symm
  exact connected_iff_of_agree (tiling (lapIter (m + d) σ₀)) (tiling (lapIter m σ₀)) p hagree q

/-- **Actual crossing counters and parities are preserved after the last contact**: at every cell of the fixed
component and every side, the actual counter and the actual crossing parity at the absolute return time of i equal
those at the return time of m, j < m ≤ i, on the trajectory from the original block-aligned start σ₀
(`W_returnTime_counters`, `countersIter_add`, `iter_counters`). -/
theorem lastContact_counters (hb : BlockAligned σ₀) (hj : LastContact σ₀ i p j) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) (m : Nat) (hm1 : j < m) (hm2 : m ≤ i) :
    ∀ s' : Side,
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters ⟨w, s'⟩ =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport m)).counters ⟨w, s'⟩ ∧
      historyParity σ₀ hb i ⟨w, s'⟩ = historyParity σ₀ hb m ⟨w, s'⟩ := by
  obtain ⟨d, rfl⟩ : ∃ d, i = m + d := ⟨i - m, by omega⟩
  have hU : UntouchedDuring (lapIter m σ₀) d w := lastContact_untouchedDuring hj w s hw m d hm1 (Nat.le_refl _)
  intro s'
  have hc : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (m + d))).counters ⟨w, s'⟩ =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport m)).counters ⟨w, s'⟩ := by
    rw [W_returnTime_counters σ₀ hb (m + d), W_returnTime_counters σ₀ hb m, countersIter_add m d σ₀ zeroCounters]
    exact iter_counters d w hU _ s'
  refine ⟨hc, ?_⟩
  apply Fin.ext
  show (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (m + d))).counters ⟨w, s'⟩ % 2 =
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport m)).counters ⟨w, s'⟩ % 2
  rw [hc]

/-! ## Through T_{i+3} for a certified component -/

/-- **Untouched during laps j+1, …, i+2** for a component with the reviewed certificate at i: laps below i by
`lastContact_untouched`, laps i, i+1, i+2 by the certificate's `untouched` field. -/
theorem ComponentCertificate.lastContact_untouched_later (hC : ComponentCertificate σ₀ i p)
    (hj : LastContact σ₀ i p j) (w : Cell) (s : Side) (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) :
    ∀ m, j < m → m < i + 3 → Untouched (lapIter m σ₀) w := by
  intro m hm1 hm2
  rcases Nat.lt_or_ge m i with h | h
  · exact lastContact_untouched hj w s hw m hm1 h
  · obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    rw [lapIter_add i k σ₀]
    exact hC.untouched w s hw k (by omega)

/-- **The same component at every return from j+1 through i+3** for a component with the reviewed certificate at
i: up to i by `lastContact_component`, from i+1 to i+3 by `ComponentCertificate.same`. -/
theorem ComponentCertificate.lastContact_component_later (hC : ComponentCertificate σ₀ i p)
    (hj : LastContact σ₀ i p j) (m : Nat) (hm1 : j < m) (hm2 : m ≤ i + 3) :
    ∀ q, (tiling (lapIter m σ₀)).CurveConnected p q ↔ (tiling (lapIter i σ₀)).CurveConnected p q := by
  rcases Nat.lt_or_ge i m with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    exact hC.same k (by omega)
  · exact lastContact_component hj m hm1 h

/-- **The same actual counters and parities at every return from j+1 through i+3** for a component with the
reviewed certificate at i: up to i by `lastContact_counters`, from i+1 to i+3 by `ComponentCertificate.walker`;
absolute return times of the trajectory from σ₀. -/
theorem ComponentCertificate.lastContact_preserved_later (hC : ComponentCertificate σ₀ i p) (hb : BlockAligned σ₀)
    (hj : LastContact σ₀ i p j) (w : Cell) (s : Side) (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩)
    (m : Nat) (hm1 : j < m) (hm2 : m ≤ i + 3) : ∀ s' : Side,
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport m)).counters ⟨w, s'⟩ =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters ⟨w, s'⟩ ∧
      historyParity σ₀ hb m ⟨w, s'⟩ = historyParity σ₀ hb i ⟨w, s'⟩ := by
  intro s'
  rcases Nat.lt_or_ge i m with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    have hwk := hC.walker hb w s hw k (by omega)
    exact ⟨hwk.2.2.1 s', hwk.2.2.2.1 s'⟩
  · have hc := lastContact_counters hb hj w s hw m hm1 h s'
    exact ⟨hc.1.symm, hc.2.symm⟩

end Persistence

end TurmiteLean.Parity
