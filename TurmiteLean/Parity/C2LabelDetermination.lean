import TurmiteLean.Parity.C2LabelCorrespondence
import TurmiteLean.Parity.DeterminationEquivalence

/-!
# C2 labels, part 4: conditional determination consequences

Item 6 of the m6-c2-labels commission. Every theorem here takes the OCCURRENCE of a labelled result,
`(c2LabelSurvey R o ov e fuel).labels = some [v]` or `= some [0, 1]`, as its hypothesis and derives readiness from it
(`c2LabelReadout_ready_of_labels`); no redundant readiness premise is carried.

* `c2LabelSurvey_singleton`: a completed singleton result {v} at an authentic input gives the label v at e to EVERY
  compatible odd blank return (the same R, o and ov); `c2LabelSurvey_singleton_own`: for an authentic odd input this
  includes the input's own actual label.
* `c2LabelSurvey_two_labels`: a completed two-label result at an authentic input gives two ACTUAL odd blank returns
  j₀ and j₁, with the same R and the same restricted oracle functions o and ov, whose crossing labels at e are 0 and 1;
  their labels differ. No reachability is assumed and no synthetic twin is exhibited.
* `c2LabelSurvey_two_labels_not_determined`: such a result contradicts `DeterminedByData`; the hypothesis that the
  two-label result occurred is retained.
* `determinedByData_eventually_singleton`: IF `DeterminedByData` holds, then at every authentic odd input the public
  readout eventually stabilises to the singleton containing the input's actual label. The determination hypothesis
  occurs in this theorem only, never in an operational definition.

`DeterminedByData` itself is neither proved nor refuted here. No concrete input is examined, so neither a singleton
nor a two-label occurrence on R is established by this module. No full formal achievement-(c) equivalence is
introduced or claimed.

Scope. The adopted M2 construction and the M1 reading (individual pointwise stored-field or domain reads, all inside
the reviewed boundary `c2ReadsOf`, reused unchanged) are continued within their recorded scope. U1 remains
unresolved: this is a mathematical operational model, not a claim of executable stored-record access. Everything is
symbolic: no concrete trajectory or candidate is evaluated, and no synthetic witness, Golly run, extraction,
empirical validation, push, amendment of earlier commits or Addendum 4 work is involved. The correctness theorems are
conditional on input authenticity: neither readiness nor a labelled result is an authenticity test, and a
completed-empty result is not one either. The public fuel is the observer's and the geometry's budget parameter of a
mathematical operational model, not elementary execution time: no practical running-time bound and no executable
implementation is claimed. `DeterminedByData` is neither proved nor refuted, and neither a singleton nor a two-label
occurrence on R is established. No achievement-(c) equivalence is claimed. Stop line: no execution of the procedure,
no universal determination or non-determination on R, no elimination of the transducer's residual inputs, no recovery
rule integrated into M6/M7, no resolution of U1, no empirical execution and no Addendum 4.
-/

namespace TurmiteLean.Parity

/-! ## A completed singleton result -/

/-- **Singleton ⇒ every compatible odd return has the label**: if the public readout at an authentic input is the
completed singleton {v}, then every odd blank return compatible with the same R, o and ov has crossing label v at e.
Readiness is derived from the occurrence of the result. -/
theorem c2LabelSurvey_singleton (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (v : Parity)
    (hls : (c2LabelSurvey R o ov e fuel).labels = some [v]) :
    ∀ j : Nat, j % 2 = 1 → RealisesArcs R blank j → RotorOracleCorrect blank blank_blockAligned j R o →
      VisOracleCorrect blank blank_blockAligned j R.erase ov → historyParity blank blank_blockAligned j e = v := by
  intro j hj hRj hoj hovj
  have hready : (c2Survey R o ov fuel).ready = true :=
    c2LabelReadout_ready_of_labels (c2Survey R o ov fuel) e [v] hls
  have hhas : (c2LabelSurvey R o ov e fuel).HasLabel (historyParity blank blank_blockAligned j e) :=
    (c2LabelSurvey_hasLabel_iff i R o ov e fuel hR ho hov hready _).mpr ⟨j, hj, hRj, hoj, hovj, rfl⟩
  obtain ⟨ls, hls', hmem⟩ := (c2LabelReadout_hasLabel_iff _ _).mp hhas
  rw [hls] at hls'
  have e1 : ls = [v] := (Option.some.inj hls').symm
  rw [e1] at hmem
  exact List.mem_singleton.mp hmem

/-- **For an authentic odd input, the singleton is its own actual label.** -/
theorem c2LabelSurvey_singleton_own (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hi : i % 2 = 1)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (v : Parity)
    (hls : (c2LabelSurvey R o ov e fuel).labels = some [v]) : historyParity blank blank_blockAligned i e = v :=
  c2LabelSurvey_singleton i R o ov e fuel hR ho hov v hls i hi hR ho hov

/-! ## A completed two-label result -/

/-- **Two labels ⇒ two actual odd blank returns with the same data and different labels**: if the public readout at
an authentic input is the completed two-label result [0, 1], there are odd blank returns j₀ and j₁, both compatible
with the SAME R and the SAME restricted oracle functions o and ov, with crossing labels 0 and 1 at e. The witnesses
are actual returns (through the Λ correspondence); no reachability is assumed and no synthetic twin is exhibited. -/
theorem c2LabelSurvey_two_labels (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (hls : (c2LabelSurvey R o ov e fuel).labels = some [0, 1]) :
    ∃ j₀ j₁ : Nat, j₀ % 2 = 1 ∧ j₁ % 2 = 1 ∧
      RealisesArcs R blank j₀ ∧ RotorOracleCorrect blank blank_blockAligned j₀ R o ∧
      VisOracleCorrect blank blank_blockAligned j₀ R.erase ov ∧
      RealisesArcs R blank j₁ ∧ RotorOracleCorrect blank blank_blockAligned j₁ R o ∧
      VisOracleCorrect blank blank_blockAligned j₁ R.erase ov ∧
      historyParity blank blank_blockAligned j₀ e = 0 ∧ historyParity blank blank_blockAligned j₁ e = 1 ∧
      historyParity blank blank_blockAligned j₀ e ≠ historyParity blank blank_blockAligned j₁ e := by
  have hready : (c2Survey R o ov fuel).ready = true :=
    c2LabelReadout_ready_of_labels (c2Survey R o ov fuel) e [0, 1] hls
  have h0 : (c2LabelSurvey R o ov e fuel).HasLabel 0 :=
    (c2LabelReadout_hasLabel_iff _ 0).mpr ⟨[0, 1], hls, List.mem_cons_self⟩
  have h1 : (c2LabelSurvey R o ov e fuel).HasLabel 1 :=
    (c2LabelReadout_hasLabel_iff _ 1).mpr ⟨[0, 1], hls, List.mem_cons_of_mem _ List.mem_cons_self⟩
  obtain ⟨j₀, hj₀, hR₀, ho₀, hov₀, hv₀⟩ := (c2LabelSurvey_hasLabel_iff i R o ov e fuel hR ho hov hready 0).mp h0
  obtain ⟨j₁, hj₁, hR₁, ho₁, hov₁, hv₁⟩ := (c2LabelSurvey_hasLabel_iff i R o ov e fuel hR ho hov hready 1).mp h1
  exact ⟨j₀, j₁, hj₀, hj₁, hR₀, ho₀, hov₀, hR₁, ho₁, hov₁, hv₀, hv₁,
    fun h => (by decide : (0 : Parity) ≠ 1) (hv₀.symm.trans (h.trans hv₁))⟩

/-- **A completed two-label result contradicts `DeterminedByData`** (conditional: the hypothesis that the two-label
result occurred is retained; nothing here asserts that it occurs on R). -/
theorem c2LabelSurvey_two_labels_not_determined (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge)
    (fuel : Nat) (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (hls : (c2LabelSurvey R o ov e fuel).labels = some [0, 1]) : ¬ DeterminedByData := by
  intro hD
  obtain ⟨j₀, j₁, hj₀, hj₁, hR₀, ho₀, hov₀, hR₁, ho₁, hov₁, _, _, hne⟩ :=
    c2LabelSurvey_two_labels i R o ov e fuel hR ho hov hls
  exact hne (hD j₀ j₁ R o o ov ov e hj₀ hj₁ hR₀ ho₀ hov₀ hR₁ ho₁ hov₁ (fun _ => rfl) (fun _ => rfl))

/-! ## Determination gives an eventual singleton -/

/-- **`DeterminedByData` ⇒ eventual singleton with the actual label**: IF `DeterminedByData` holds, then at every
authentic ODD input there is a public fuel N (an existential witness of the proof) beyond which the public readout is
the completed singleton containing the input's actual crossing label at e, and equal to its value at N. The
determination hypothesis belongs to this theorem only. -/
theorem determinedByData_eventually_singleton (hD : DeterminedByData) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge)
    (hi : i % 2 = 1) (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) :
    ∃ N, ∀ fuel, N ≤ fuel →
      (c2LabelSurvey R o ov e fuel).labels = some [historyParity blank blank_blockAligned i e] ∧
      c2LabelSurvey R o ov e fuel = c2LabelSurvey R o ov e N := by
  obtain ⟨N, hN⟩ := c2LabelSurvey_eventually i R o ov e hR ho hov
  refine ⟨N, fun fuel hf => ⟨?_, (hN fuel hf).2.1⟩⟩
  have hready : (c2Survey R o ov fuel).ready = true :=
    (c2LabelReadout_isComplete_iff (c2Survey R o ov fuel) e).mp (hN fuel hf).1
  have hex : ∃ n, (n, historyParity blank blank_blockAligned i e) ∈ c2Contributions (c2Survey R o ov fuel) e := by
    have hown := c2LabelSurvey_own i R o ov e fuel hi hR ho hov hready
    rw [c2LabelSurvey_complete_of_ready R o ov e fuel hready] at hown
    exact (mem_c2LabelSet (c2Contributions (c2Survey R o ov fuel) e) (historyParity blank blank_blockAligned i e)).mp
      hown
  have huniq : ∀ n w, (n, w) ∈ c2Contributions (c2Survey R o ov fuel) e →
      w = historyParity blank blank_blockAligned i e := by
    intro n w hw
    obtain ⟨j, hj, hRj, hoj, hovj, hjw⟩ := c2Survey_contribution_history i R o ov e fuel hR ho hov hready n w hw
    exact hjw.symm.trans (hD j i R o o ov ov e hj hi hRj hoj hovj hR ho hov (fun _ => rfl) (fun _ => rfl))
  have hset := (c2LabelSet_eq_singleton_iff (c2Contributions (c2Survey R o ov fuel) e) _).mpr ⟨hex, huniq⟩
  rw [c2LabelSurvey_complete_of_ready R o ov e fuel hready]
  exact congrArg some hset

end TurmiteLean.Parity
