import TurmiteLean.Parity.BlankReplayCoverage
import TurmiteLean.Parity.BoundedLabels
import TurmiteLean.Parity.ExplorationCorrectness
import TurmiteLean.Parity.Observation

/-!
# Finite-state blank replay, item 5: the connection to completed observations

Item 5 of the m6-blank-replay commission. The input is an authentic blank return i with a stored record R and
correct restricted oracles o and ov (`RealisesArcs R blank i`, `RotorOracleCorrect …`, `VisOracleCorrect …`), and the
reviewed observer `observation R o ov fuel` has completed (`(exploration R ov fuel).queue = []`, equivalently
`(observation R o ov fuel).IsComplete` by `observation_isComplete_iff`). Its ACTUAL positive list
E := `(exploration R ov fuel).positives` = `(observation R o ov fuel).state.positives` (`observation_positives_state`)
is the replay's domain.

* `observation_presents_visited`: E presents the full visited set at T_i (the reviewed exploration theorem
  `exploration_complete_of`). Duplicate removal preserves E: E is duplicate-free (`exploration_positives_nodup`), so
  `dedupCells E = E` and the cap is `projectedStateBound |E|`.
* `blankReplay_covers_compatible`: EVERY odd return j compatible with the input data (the same R, o and ov) has a
  generated representative candidate T_{j'} with the same full symbol field, visited set and crossing labels; record
  realisation and both oracle-correctness properties are transported to j' by the reviewed `realisesArcs_transport`,
  `rotorOracleCorrect_transport` and `visOracleCorrect_transport`. The completed exploration does not depend on j, so
  the same E presents the visited set of every compatible return. The representative's index stays inside the
  existential of the statement. `blankReplay_covers_input`: the input's own return is covered.
* `blankReplay_candidate_sound`: each generated snapshot is an actual odd blank return with visited set E (no
  authenticity hypothesis is needed); `blankReplay_candidate_sound_input`: on an authentic input its visited set is
  the input's own. Compatibility with R — record realisation and the two oracle-correctness properties — is an
  ADDITIONAL condition that the replay does not test: no criterion is applied here.
* `blankReplay_positives_congr`: any other presentation of E's cells (another order, repeated entries) gives the same
  candidate times and the same decoded candidate contents.

The replay asks no external oracle question and reads no stored-record field: its only input is the list E
(`blankReplay : List Cell → …`). No new query, transcript or oracle type is introduced. The indices i, j and j' are
semantic parameters of the statements, never inputs of the replay.
-/

namespace TurmiteLean.Parity

/-- The observation's captured positive list is the exploration's. -/
theorem observation_positives_state (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    (observation R o ov fuel).state.positives = (exploration R ov fuel).positives :=
  congrArg ExploreState.positives (observation_state R o ov fuel)

/-- **The presentation of the full visited set** by the completed exploration (the reviewed
`exploration_complete_of`). -/
theorem observation_presents_visited (i : Nat) (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (hR : RealisesArcs R blank i) (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (hc : (exploration R ov fuel).queue = []) :
    ∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).visited x = true ↔
      x ∈ (exploration R ov fuel).positives :=
  exploration_complete_of blank blank_blockAligned i R ov hR hov fuel hc

/-- **Duplicate removal preserves the domain** E. -/
theorem dedupCells_positives_mem (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (x : Cell) : x ∈ dedupCells (exploration R ov fuel).positives ↔ x ∈ (exploration R ov fuel).positives :=
  mem_dedupCells _ x

/-- E is duplicate-free, so duplicate removal leaves it unchanged. -/
theorem dedupCells_positives_eq (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    dedupCells (exploration R ov fuel).positives = (exploration R ov fuel).positives :=
  dedupCells_eq_self_of_nodup _ (exploration_positives_nodup R ov fuel)

theorem dedupCells_positives_length (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) : (dedupCells (exploration R ov fuel).positives).length = (exploration R ov fuel).positives.length :=
  dedupCells_length_eq_of_nodup _ (exploration_positives_nodup R ov fuel)

/-- The cap of the replay over E is the reviewed bound of |E|. -/
theorem blankReplay_positives_bound (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) :
    (blankReplay (exploration R ov fuel).positives).bound = projectedStateBound (exploration R ov fuel).positives.length := by
  rw [blankReplay_bound, dedupCells_positives_length]

/-- **Every compatible return has a generated representative.** For a completed exploration and every odd return j
compatible with the data (R, o, ov), the replay over E holds a raw candidate at a representative odd return T_{j'}:
record realisation and both oracle-correctness properties hold at j' (transported by the reviewed results), the
crossing labels at every half-edge are those of j, and the candidate's captured state decodes to j's full symbol
field and visited set. The index j' stays inside the statement's existential. -/
theorem blankReplay_covers_compatible (j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = [])
    (hj : j % 2 = 1) (hRj : RealisesArcs R blank j) (hoj : RotorOracleCorrect blank blank_blockAligned j R o)
    (hovj : VisOracleCorrect blank blank_blockAligned j R.erase ov) :
    ∃ c ∈ (blankReplay (exploration R ov fuel).positives).candidates, ∃ j' : Nat, j' % 2 = 1 ∧
      c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j' ∧
      RealisesArcs R blank j' ∧ RotorOracleCorrect blank blank_blockAligned j' R o ∧
      VisOracleCorrect blank blank_blockAligned j' R.erase ov ∧
      (∀ p : LatticeHalfEdge, historyParity blank blank_blockAligned j' p = historyParity blank blank_blockAligned j p) ∧
      blankReplaySymbols c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols ∧
      blankReplayVisited c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited ∧
      ∀ p : LatticeHalfEdge, (blankReplayParity c.2 p).toNat = (historyParity blank blank_blockAligned j p).val := by
  have hD := exploration_complete_of blank blank_blockAligned j R ov hRj hovj fuel hc
  obtain ⟨c, hcm, j', hj', ht, hsym, hvis, hlab, hs, hv, hp⟩ := blankReplay_covers _ j hj hD
  exact ⟨c, hcm, j', hj', ht, realisesArcs_transport blank blank_blockAligned j j' R hsym hvis hRj,
    rotorOracleCorrect_transport blank blank_blockAligned j j' R o hsym hoj,
    visOracleCorrect_transport blank blank_blockAligned j j' R ov hvis hovj, hlab, hs, hv, hp⟩

/-- **The input's own return is covered** (it is compatible with itself). -/
theorem blankReplay_covers_input (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hi : i % 2 = 1) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = []) :
    ∃ c ∈ (blankReplay (exploration R ov fuel).positives).candidates, ∃ j' : Nat, j' % 2 = 1 ∧
      c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j' ∧
      RealisesArcs R blank j' ∧ RotorOracleCorrect blank blank_blockAligned j' R o ∧
      VisOracleCorrect blank blank_blockAligned j' R.erase ov ∧
      (∀ p : LatticeHalfEdge, historyParity blank blank_blockAligned j' p = historyParity blank blank_blockAligned i p) ∧
      blankReplaySymbols c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols ∧
      blankReplayVisited c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).visited ∧
      ∀ p : LatticeHalfEdge, (blankReplayParity c.2 p).toNat = (historyParity blank blank_blockAligned i p).val :=
  blankReplay_covers_compatible i R o ov fuel hc hi hR ho hov

/-- **Soundness.** Each generated snapshot over E is an actual odd blank return with visited set E, decoding to its
full symbol field, visited set and crossing labels. Compatibility with R is an additional condition, not claimed. -/
theorem blankReplay_candidate_sound (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) :
    ∀ c ∈ (blankReplay (exploration R ov fuel).positives).candidates, ∃ j : Nat, j % 2 = 1 ∧
      c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔
        x ∈ (exploration R ov fuel).positives) ∧
      blankReplaySymbols c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols ∧
      blankReplayVisited c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited ∧
      ∀ p : LatticeHalfEdge, (blankReplayParity c.2 p).toNat = (historyParity blank blank_blockAligned j p).val :=
  blankReplay_candidate_sound_general _

/-- **Soundness at an authentic input**: each generated snapshot is an actual odd blank return whose full visited set
is the input's own. -/
theorem blankReplay_candidate_sound_input (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hR : RealisesArcs R blank i)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (hc : (exploration R ov fuel).queue = []) :
    ∀ c ∈ (blankReplay (exploration R ov fuel).positives).candidates, ∃ j : Nat, j % 2 = 1 ∧
      c.1 = returnTime blank blank_blockAligned.finiteRotorSupport j ∧
      (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited =
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).visited ∧
      blankReplaySymbols c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).symbols ∧
      blankReplayVisited c.2 = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited ∧
      ∀ p : LatticeHalfEdge, (blankReplayParity c.2 p).toNat = (historyParity blank blank_blockAligned j p).val := by
  intro c hcm
  obtain ⟨j, hj, ht, hvis, hs, hv, hp⟩ := blankReplay_candidate_sound R ov fuel c hcm
  have hvi := observation_presents_visited i R ov fuel hR hov hc
  refine ⟨j, hj, ht, ?_, hs, hv, hp⟩
  funext x
  exact Bool.eq_iff_iff.mpr ((hvis x).trans (hvi x).symm)

/-- **Order invariance over E**: another presentation of E's cells gives the same candidate times and, candidate by
candidate, the same decoded contents. -/
theorem blankReplay_positives_congr (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (L : List Cell) (hL : ∀ x : Cell, x ∈ L ↔ x ∈ (exploration R ov fuel).positives) :
    (blankReplay L).candidates.map Prod.fst =
        (blankReplay (exploration R ov fuel).positives).candidates.map Prod.fst ∧
      ∀ c ∈ (blankReplay L).candidates, ∃ c' ∈ (blankReplay (exploration R ov fuel).positives).candidates,
        c'.1 = c.1 ∧ blankReplaySymbols c'.2 = blankReplaySymbols c.2 ∧
        blankReplayVisited c'.2 = blankReplayVisited c.2 ∧
        ∀ p : LatticeHalfEdge, blankReplayParity c'.2 p = blankReplayParity c.2 p :=
  ⟨(blankReplay_congr L _ hL).2.2.2.2.1, blankReplay_candidates_congr L _ hL⟩

end TurmiteLean.Parity
