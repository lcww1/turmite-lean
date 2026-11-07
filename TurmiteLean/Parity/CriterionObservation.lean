import TurmiteLean.Parity.CriterionFinite
import TurmiteLean.Parity.ObservationCorrectness
import TurmiteLean.Parity.BoundedLabels

/-!
# C2 against a completed reviewed observation

Item 5 of the c2-criterion commission. The input is authentic at the blank return i (`RealisesArcs R blank i`, with
correct restricted oracles `o` and `ov` at i), and the reviewed observer `observation R o ov fuel` has completed
(`(exploration R ov fuel).queue = []`); E := `(exploration R ov fuel).positives` is its ACTUAL positive list.

* `observation_positives_eq_visited`: E is exactly the input's visited set (the reviewed `exploration_complete_of`
  with `W_returnTime_visited`).
* `visitedIter_eq_of_positives`: a candidate j whose visited set is exactly E has the input's visited set — the
  hypothesis of L7″.
* `visOracleCorrect_of_visited_eq`: the SAME visitedness oracle `ov`, on the same R-defined domain
  `{u // ¬ R.erase.NDom u}`, is then correct at j as well (both read the actual visited flag, through
  `W_returnTime_visited`).
* `rotors_comparison_iff`, `rotors_comparison_iff_visited`: C2's rotor comparison is a comparison of the
  observation's CAPTURED rotor values `(observation R o ov fuel).rotors` — the T_i rotor lookup at each cell of E, the
  values inside `R.Material` recovered from the record, the others the oracle's answers
  (`observation_rotors_eq_of_complete`) — with the candidate's rotors at T_j.
* `candidateCriterion_of_observation`: hence, for a candidate whose visited set is E, the full semantic
  compatibility package of `blankLabelSet` at j — `RealisesArcs R blank j`, `RotorOracleCorrect … j R o` and
  `VisOracleCorrect … j R.erase ov` — holds exactly when the captured rotor values agree with T_j and the stored F0,
  F1 and π comparisons hold (L7″, `candidateCriterion`).
* `blankLabelSet_iff_criterion`: Λ restated over these comparisons, the odd index j remaining a semantic parameter
  (oddness appears only because Λ carries it).

This is a comparison theorem over CAPTURED data: no new external query and no new executed-transcript claim. The
rotor comparison reads the captured values; the F0, F1 and π comparisons are reads of the stored record, separate
from every external oracle question. Nothing here enumerates candidates, replays the blank walk or evaluates a
trajectory; i and j are semantic theorem parameters.
-/

namespace TurmiteLean.Parity

/-- **E is exactly the input's visited set**: on completion at an authentic blank return i, the positives of the
exploration are the visited set at T_i (`exploration_complete_of`, `W_returnTime_visited`). -/
theorem observation_positives_eq_visited (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = []) :
    ∀ x : Cell, visitedIter i blank emptyVisited x = true ↔ x ∈ (exploration R ov fuel).positives := by
  intro x
  rw [← W_returnTime_visited blank blank_blockAligned i]
  exact exploration_complete_of blank blank_blockAligned i R ov hR hov fuel hc x

/-- **A candidate whose visited set is E has the input's visited set.** -/
theorem visitedIter_eq_of_positives (i j : Nat) (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (hR : RealisesArcs R blank i) (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (hc : (exploration R ov fuel).queue = [])
    (hE : ∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ (exploration R ov fuel).positives) :
    visitedIter j blank emptyVisited = visitedIter i blank emptyVisited := by
  funext x
  exact Bool.eq_iff_iff.mpr ((hE x).trans (observation_positives_eq_visited i R ov fuel hR hov hc x).symm)

/-- **Visitedness-oracle correctness at the candidate**, from the common visited set: the same oracle on the same
R-defined domain `{u // ¬ R.erase.NDom u}` reports the visited flag at T_i, which is the visited flag at T_j. -/
theorem visOracleCorrect_of_visited_eq (i j : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited) :
    VisOracleCorrect blank blank_blockAligned j R.erase ov := by
  intro u
  rw [hov u, W_returnTime_visited blank blank_blockAligned i, W_returnTime_visited blank blank_blockAligned j, hV]

/-- **The rotor comparison over the captured rotor values.** On completion the observation's rotor values are the
T_i rotor lookup at each cell of E, in E's order (`observation_rotors_eq_of_complete`) — inside `R.Material` the
values recovered from the record, outside it the oracle's answers — so comparing them with the candidate's rotors at
T_j is comparing the lookup on E. -/
theorem rotors_comparison_iff (j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    (∀ p ∈ (observation R o ov fuel).rotors, p.2 = rotorOf (lapIter j blank p.1)) ↔
      ∀ x ∈ (exploration R ov fuel).positives, R.rotorLookup o x = rotorOf (lapIter j blank x) := by
  rw [observation_rotors_eq_of_complete R o ov fuel hc]
  constructor
  · intro h x hx
    exact h (x, R.rotorLookup o x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact h x hx

/-- **The rotor comparison of L7″ over the captured rotor values**: with E the input's visited set
(`observation_positives_eq_visited`), comparing the captured values with T_j is C2's rotor comparison on the common
visited set. -/
theorem rotors_comparison_iff_visited (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = []) :
    (∀ p ∈ (observation R o ov fuel).rotors, p.2 = rotorOf (lapIter j blank p.1)) ↔
      ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x) :=
  (rotors_comparison_iff j R o ov fuel hc).trans
    ⟨fun h x hx => h x ((observation_positives_eq_visited i R ov fuel hR hov hc x).mp hx),
      fun h x hx => h x ((observation_positives_eq_visited i R ov fuel hR hov hc x).mpr hx)⟩

/-- **C2 against a completed observation: the full compatibility package of `blankLabelSet` at j.** For an authentic
input at the blank return i, a completed observation, and a candidate j whose visited set is exactly the observation's
positives E: candidate realisation, rotor-oracle correctness and visitedness-oracle correctness at j hold exactly when
the captured rotor values agree with the candidate's rotors at T_j and the stored F0 (stage j), F1 (stage j + 1) and
π (T_j) comparisons hold. The rotor values are the captured ones, the F0, F1 and π comparisons are reads of the stored
record: no new external query, no executed-transcript claim. -/
theorem candidateCriterion_of_observation (i j : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (hE : ∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ (exploration R ov fuel).positives) :
    (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
        VisOracleCorrect blank blank_blockAligned j R.erase ov) ↔
      ((∀ p ∈ (observation R o ov fuel).rotors, p.2 = rotorOf (lapIter j blank p.1)) ∧
        (∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) ∧
        (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) ∧
        (∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
          R.π ⟨x, hx⟩ = parity (lapIter j blank x))) := by
  have hV := visitedIter_eq_of_positives i j R ov fuel hR hov hc hE
  have hrot := rotors_comparison_iff_visited i j R o ov fuel hR hov hc
  constructor
  · intro h
    have hc2 := (candidateCriterion i j R o hR ho hV).mp ⟨h.1, h.2.1⟩
    exact ⟨hrot.mpr hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2⟩
  · intro h
    have hj := (candidateCriterion i j R o hR ho hV).mpr ⟨hrot.mp h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    exact ⟨hj.1, hj.2, visOracleCorrect_of_visited_eq i j R ov hov hV⟩

/-- **Λ over the captured comparisons.** For an authentic input at the blank return i and a completed observation:
v ∈ Λ(R, o, ov, e) exactly when some odd j has the visited set E, passes the four comparisons of
`candidateCriterion_of_observation` and has label v. Forward: a label of Λ comes with realisation and visitedness
correctness at j, so the visited set at j is E (`observation_positives_eq_visited` at j); backward: the corollary.
The odd index j is a semantic parameter, not an enumeration; oddness enters only because Λ carries it. -/
theorem blankLabelSet_iff_criterion (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = [])
    (e : LatticeHalfEdge) (v : Parity) :
    blankLabelSet R o ov e v ↔
      ∃ j : Nat, j % 2 = 1 ∧
        (∀ x : Cell, visitedIter j blank emptyVisited x = true ↔ x ∈ (exploration R ov fuel).positives) ∧
        ((∀ p ∈ (observation R o ov fuel).rotors, p.2 = rotorOf (lapIter j blank p.1)) ∧
          (∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) ∧
          (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
            (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) ∧
          (∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
            R.π ⟨x, hx⟩ = parity (lapIter j blank x))) ∧
        historyParity blank blank_blockAligned j e = v := by
  constructor
  · intro h
    obtain ⟨j, hj, hRj, hoj, hovj, hlab⟩ := h
    have hEj := observation_positives_eq_visited j R ov fuel hRj hovj hc
    exact ⟨j, hj, hEj, (candidateCriterion_of_observation i j R o ov fuel hR ho hov hc hEj).mp ⟨hRj, hoj, hovj⟩,
      hlab⟩
  · intro h
    obtain ⟨j, hj, hEj, hcmp, hlab⟩ := h
    have hpk := (candidateCriterion_of_observation i j R o ov fuel hR ho hov hc hEj).mpr hcmp
    exact ⟨j, hj, hpk.1, hpk.2.1, hpk.2.2, hlab⟩

end TurmiteLean.Parity
