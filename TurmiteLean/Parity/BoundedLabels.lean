import TurmiteLean.Parity.BoundedReturns
import TurmiteLean.Parity.StageRecord
import TurmiteLean.Parity.SemanticState

/-!
# The bounded semantic characterisation of Λ

`blankLabelSet R o ov e` is Λ of the finite-reduction audit (its §1.2): the set of crossing-parity labels at e over
ALL odd blank returns with the same complete permitted data, namely the stored record R and the restricted rotor and
visitedness oracle functions o and ov; the indices may differ. Both oracle domains, `{c // ¬ R.Material c}` and
`{u // ¬ R.erase.NDom u}`, depend on R only, so the same o and ov are compared at every return.

* `blankLabelSet_nonempty` (L0 of Appendix C of the audit): for an authentic input (a realising odd return i with
  correct oracles) Λ is nonempty; `blankLabelSet_own` puts the input's own label in Λ.
* `observeArcs_eq_of_returns`: two returns with equal full symbol fields and equal visited sets have equal stored
  records, through the reviewed `observeArcs_eq_stageRecord`: all ten fields, both timestamps (the T_{i+1} fields
  of a stage record are those of `lapSymbols` of its T_i field) and N, π on their dependent domains.
  `observeArcs_transport_fields` spells out the two stage fields, the visited set and the dependent N and π.
* `realisesArcs_transport`, `rotorOracleCorrect_transport`, `visOracleCorrect_transport`: realisation and oracle
  correctness move along these equalities (`realisesArcs_iff_eq`), on R's own oracle domains.
* `bounded_labels_iff` (L9) and `blankLabelSet_iff_bounded`: for every list L whose members are exactly the cells
  on which the lookup answers true, Λ equals its restriction to the returns with T_j < S(|L|) + 1. There is no
  authenticity hypothesis: a compatible return, when one exists, supplies the semantic facts (the lookup is its
  actual visited set by `visitedLookup_correct_arcs`, so `bounded_representative` applies).

L9 still contains the semantic compatibility conditions `RealisesArcs`, `RotorOracleCorrect` and `VisOracleCorrect`.
It is not an implemented finite test of them, not a finite-query recovery theorem, and not the audit's Theorem F:
the exploration, the finite record comparison and the operational transcript are not formalised here.
-/

namespace TurmiteLean.Parity

/-- **Λ, the audit's target.** The set of crossing-parity labels at e over ALL odd blank returns with the same
complete permitted data: the stored record R and the restricted rotor and visitedness oracle functions o and ov. The
indices may differ. Both oracle domains depend on R only, so equality of oracle functions is literal equality on the
same subtypes. -/
def blankLabelSet (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (v : Parity) : Prop :=
  ∃ j : Nat, j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
    VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v

/-- The definition of Λ, unfolded. -/
theorem blankLabelSet_iff (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (v : Parity) :
    blankLabelSet R o ov e v ↔
      ∃ j : Nat, j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
        VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v :=
  Iff.rfl

/-- **L0 (Appendix C).** Nonemptiness from authenticity: the input's own return witnesses its own label. -/
theorem blankLabelSet_nonempty :
    ∀ (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
      (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge),
      i % 2 = 1 → RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o →
      VisOracleCorrect blank blank_blockAligned i R.erase ov →
      ∃ v : Parity, ∃ j : Nat, j % 2 = 1 ∧ RealisesArcs R blank j ∧
        RotorOracleCorrect blank blank_blockAligned j R o ∧ VisOracleCorrect blank blank_blockAligned j R.erase ov ∧
        historyParity blank blank_blockAligned j e = v :=
  fun i _ _ _ e hi hR ho hov => ⟨historyParity blank blank_blockAligned i e, i, hi, hR, ho, hov, rfl⟩

/-- L0 in the definition form: the input's own label lies in Λ. -/
theorem blankLabelSet_own (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (hi : i % 2 = 1)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) :
    blankLabelSet R o ov e (historyParity blank blank_blockAligned i e) :=
  ⟨i, hi, hR, ho, hov, rfl⟩

/-- **Record transport.** Two returns with equal full symbol fields and equal full visited sets have equal stored
records, through `observeArcs_eq_stageRecord`: all ten fields, both timestamps, N and π on their dependent
domains. -/
theorem observeArcs_eq_of_returns (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i i' : Nat)
    (hsym : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i')).symbols =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols)
    (hvis : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i')).visited =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited) :
    observeArcs σ₀ i' = observeArcs σ₀ i := by
  have h1 : lapIter i' σ₀ = lapIter i σ₀ := by
    rw [← W_returnTime_symbols σ₀ hb i', ← W_returnTime_symbols σ₀ hb i]
    exact hsym
  have h2 : visitedIter i' σ₀ emptyVisited = visitedIter i σ₀ emptyVisited := by
    rw [← W_returnTime_visited σ₀ hb i', ← W_returnTime_visited σ₀ hb i]
    exact hvis
  rw [observeArcs_eq_stageRecord σ₀ i', observeArcs_eq_stageRecord σ₀ i, h1, h2]

/-- The record transport, field by field: the T_i stage field, the T_{i+1} stage field (the second timestamp),
the visited set, and N and π at every cell of their dependent domains (each membership proof in its own record). -/
theorem observeArcs_transport_fields (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i i' : Nat)
    (hsym : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i')).symbols =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols)
    (hvis : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i')).visited =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited) :
    lapIter i' σ₀ = lapIter i σ₀ ∧ lapIter (i' + 1) σ₀ = lapIter (i + 1) σ₀ ∧
      visitedIter i' σ₀ emptyVisited = visitedIter i σ₀ emptyVisited ∧
      (∀ (x : Cell) (hx : (observeArcs σ₀ i').erase.NDom x) (hx' : (observeArcs σ₀ i).erase.NDom x),
        (observeArcs σ₀ i').N ⟨x, hx⟩ = (observeArcs σ₀ i).N ⟨x, hx'⟩) ∧
      (∀ (x : Cell) (hx : (observeArcs σ₀ i').erase.PiDom x) (hx' : (observeArcs σ₀ i).erase.PiDom x),
        (observeArcs σ₀ i').π ⟨x, hx⟩ = (observeArcs σ₀ i).π ⟨x, hx'⟩) := by
  have h1 : lapIter i' σ₀ = lapIter i σ₀ := by
    rw [← W_returnTime_symbols σ₀ hb i', ← W_returnTime_symbols σ₀ hb i]
    exact hsym
  have h2 : visitedIter i' σ₀ emptyVisited = visitedIter i σ₀ emptyVisited := by
    rw [← W_returnTime_visited σ₀ hb i', ← W_returnTime_visited σ₀ hb i]
    exact hvis
  refine ⟨h1, by rw [lapIter_succ', lapIter_succ', h1], h2, ?_, ?_⟩
  · intro x _ _
    show visitedIter i' σ₀ emptyVisited x = visitedIter i σ₀ emptyVisited x
    rw [h2]
  · intro x _ _
    show parity (lapIter i' σ₀ x) = parity (lapIter i σ₀ x)
    rw [h1]

/-- Realisation transports along equal fields and visited sets. -/
theorem realisesArcs_transport (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i i' : Nat) (R : StoredArcState)
    (hsym : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i')).symbols =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols)
    (hvis : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i')).visited =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited)
    (hR : RealisesArcs R σ₀ i) : RealisesArcs R σ₀ i' :=
  (realisesArcs_iff_eq R σ₀ i').mpr
    (((realisesArcs_iff_eq R σ₀ i).mp hR).trans (observeArcs_eq_of_returns σ₀ hb i i' hsym hvis).symm)

/-- The restricted rotor oracle, a function on R's own domain `{c // ¬ R.Material c}`, stays correct along equal
symbol fields. -/
theorem rotorOracleCorrect_transport (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i i' : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hsym : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i')).symbols =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols)
    (ho : RotorOracleCorrect σ₀ hb i R o) : RotorOracleCorrect σ₀ hb i' R o :=
  fun c => (ho c).trans (by rw [hsym])

/-- The restricted visitedness oracle, a function on R's own domain `{u // ¬ R.erase.NDom u}`, stays correct along
equal visited sets. -/
theorem visOracleCorrect_transport (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i i' : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hvis : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i')).visited =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) : VisOracleCorrect σ₀ hb i' R.erase ov :=
  fun u => (hov u).trans (by rw [hvis])

/-- **L9 (Appendix C).** Λ equals its restriction to the returns below the bound computed from any list L whose
members are exactly the cells on which the lookup answers true. No authenticity hypothesis: when no compatible return
exists both sides are false. The right-hand side still contains the semantic compatibility conditions. -/
theorem bounded_labels_iff :
    ∀ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
      (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (L : List Cell),
      (∀ x : Cell, visitedLookup R.erase ov x = true ↔ x ∈ L) → ∀ v : Parity,
        (∃ j : Nat, j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
          VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v) ↔
        (∃ j : Nat, returnTime blank blank_blockAligned.finiteRotorSupport j < L.length * 2 ^ (7 * L.length + 2) + 1 ∧
          j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
          VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v) := by
  intro R o ov e L hL v
  constructor
  · rintro ⟨j, hj, hR, ho, hov, he⟩
    have hpres : ∀ x : Cell,
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔ x ∈ L := by
      intro x
      rw [← visitedLookup_correct_arcs blank blank_blockAligned j R hR ov hov x]
      exact hL x
    obtain ⟨j', hbound, hpar, hsym, hvis, hlab⟩ := bounded_representative j L hpres
    exact ⟨j', hbound, hpar.trans hj, realisesArcs_transport blank blank_blockAligned j j' R hsym hvis hR,
      rotorOracleCorrect_transport blank blank_blockAligned j j' R o hsym ho,
      visOracleCorrect_transport blank blank_blockAligned j j' R ov hvis hov, (hlab e).trans he⟩
  · rintro ⟨j, _, hj, hR, ho, hov, he⟩
    exact ⟨j, hj, hR, ho, hov, he⟩

/-- L9 in the definition form. -/
theorem blankLabelSet_iff_bounded (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (L : List Cell)
    (hL : ∀ x : Cell, visitedLookup R.erase ov x = true ↔ x ∈ L) (v : Parity) :
    blankLabelSet R o ov e v ↔
      ∃ j : Nat, returnTime blank blank_blockAligned.finiteRotorSupport j < projectedStateBound L.length + 1 ∧
        j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
        VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v :=
  bounded_labels_iff R o ov e L hL v

end TurmiteLean.Parity
