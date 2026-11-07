import TurmiteLean.Parity.ExplorationCorrectness
import TurmiteLean.Parity.BoundedLabels

/-!
# Lawful visited-set exploration: the input to L9

Item 6 of the lawful-exploration commission. For a completed authentic blank-return execution the actual
duplicate-free output E presents the T_i lookup, `∀ x, visitedLookup R.erase ov x = true ↔ x ∈ E`
(`exploration_presents_lookup`, `explored_presentation`), and instantiates the UNCHANGED reviewed
`blankLabelSet_iff_bounded` (`explored_labels_iff`, its literal form `explored_labels_iff_literal`, and the
sufficient-fuel form `explored_labels_iff_of_fuel`). The bound is computed from the length of the returned list.
The explorer inspects neither the actual index nor a semantic visited-set list: the index, the authenticity
hypotheses and (in the sufficient-fuel form) a presenting list appear only as hypotheses of the theorems.

This is the only module of the exploration that imports `BoundedLabels`; the operational model, the invariants,
the determinism, the correctness and the frontier theorem do not depend on it.

**Limitation.** This supplies L9's visited-set presentation from lawful observations: the stored N of R and the
external questions of the transcript. L9's candidate-compatibility conditions `RealisesArcs`, `RotorOracleCorrect`
and `VisOracleCorrect` remain semantic. Nothing here implements candidate enumeration, finite record comparison,
Theorem F or parity recovery, and nothing is claimed about determination or non-determination on R.
-/

namespace TurmiteLean.Parity

/-- **The presentation L9 needs**, from a completed authentic blank-return execution. -/
theorem exploration_presents_lookup (j : Nat) (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (hR : RealisesArcs R blank j) (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov)
    (hc : (exploration R ov fuel).queue = []) :
    ∀ x : Cell, visitedLookup R.erase ov x = true ↔ x ∈ (exploration R ov fuel).positives :=
  exploration_presents_lookup_of blank blank_blockAligned j R ov hR hov fuel hc

/-- The actual output E is duplicate-free and presents the lookup. -/
theorem explored_presentation (j : Nat) (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (hR : RealisesArcs R blank j) (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov)
    (hc : (exploration R ov fuel).queue = []) :
    (exploration R ov fuel).positives.Nodup ∧
      ∀ x : Cell, visitedLookup R.erase ov x = true ↔ x ∈ (exploration R ov fuel).positives :=
  ⟨exploration_positives_nodup R ov fuel, exploration_presents_lookup j R ov fuel hR hov hc⟩

/-- **The input to L9.** The unchanged `blankLabelSet_iff_bounded`, instantiated with the actual output E of a
completed authentic blank-return execution: Λ equals its restriction to the returns below the bound computed from
the length of the returned list. The right-hand side keeps the semantic compatibility conditions. -/
theorem explored_labels_iff (j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hR : RealisesArcs R blank j)
    (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (v : Parity) :
    blankLabelSet R o ov e v ↔
      ∃ j' : Nat, returnTime blank blank_blockAligned.finiteRotorSupport j' <
          projectedStateBound (exploration R ov fuel).positives.length + 1 ∧
        j' % 2 = 1 ∧ RealisesArcs R blank j' ∧ RotorOracleCorrect blank blank_blockAligned j' R o ∧
        VisOracleCorrect blank blank_blockAligned j' R.erase ov ∧ historyParity blank blank_blockAligned j' e = v :=
  blankLabelSet_iff_bounded R o ov e (exploration R ov fuel).positives
    (exploration_presents_lookup j R ov fuel hR hov hc) v

/-- The input to L9 with the bound written out: |E| · 2 ^ (7 · |E| + 2) + 1. -/
theorem explored_labels_iff_literal (j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hR : RealisesArcs R blank j)
    (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (v : Parity) :
    blankLabelSet R o ov e v ↔
      ∃ j' : Nat, returnTime blank blank_blockAligned.finiteRotorSupport j' <
          (exploration R ov fuel).positives.length * 2 ^ (7 * (exploration R ov fuel).positives.length + 2) + 1 ∧
        j' % 2 = 1 ∧ RealisesArcs R blank j' ∧ RotorOracleCorrect blank blank_blockAligned j' R o ∧
        VisOracleCorrect blank blank_blockAligned j' R.erase ov ∧ historyParity blank blank_blockAligned j' e = v := by
  rw [← projectedStateBound_eq]
  exact explored_labels_iff j R o ov e fuel hR hov hc v

/-- The input to L9 from sufficient fuel: any list L presenting the visited set (a hypothesis of the theorem, never
an input of the explorer) guarantees completion with 1 + 4 · |L| units, and the bound is still computed from the
explorer's own output. -/
theorem explored_labels_iff_of_fuel (j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (L : List Cell)
    (hR : RealisesArcs R blank j) (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov)
    (hL : ∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔ x ∈ L)
    (fuel : Nat) (hfuel : 1 + 4 * L.length ≤ fuel) (v : Parity) :
    blankLabelSet R o ov e v ↔
      ∃ j' : Nat, returnTime blank blank_blockAligned.finiteRotorSupport j' <
          projectedStateBound (exploration R ov fuel).positives.length + 1 ∧
        j' % 2 = 1 ∧ RealisesArcs R blank j' ∧ RotorOracleCorrect blank blank_blockAligned j' R o ∧
        VisOracleCorrect blank blank_blockAligned j' R.erase ov ∧ historyParity blank blank_blockAligned j' e = v :=
  explored_labels_iff j R o ov e fuel hR hov
    (exploration_complete_of_fuel blank blank_blockAligned j R ov hR hov L hL fuel hfuel) v

end TurmiteLean.Parity
