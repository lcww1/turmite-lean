import TurmiteLean.Parity.StageCongruence
import TurmiteLean.Parity.SemanticState
import TurmiteLean.Parity.VisitedSet
import TurmiteLean.Parity.Lookups
import TurmiteLean.Parity.Returns

/-!
# The factorised finite candidate-comparison criterion C2 (L7″ of Appendix C)

An authentic input at the blank return i — `RealisesArcs R blank i` and `RotorOracleCorrect blank blank_blockAligned
i R o` — and a candidate index j whose visited set is the input's
(`visitedIter j blank emptyVisited = visitedIter i blank emptyVisited`). `candidateCriterion` proves the Appendix C
statement L7″ verbatim: R is realised at j with the same rotor oracle correct at j exactly when four comparisons hold
— the rotor lookup on the common visited set against the candidate's rotors at T_j; F0 at the cells passed exactly
once at stage j; F1 at the cells passed exactly once at stage j + 1; the stored π on the candidate's Π-domain against
the candidate's parities at T_j.

**Forward** (`criterion_forward`): the `RealisesArcs` fields at j and `RealisesArcs.rotorLookup_correct` at j; none of
the input hypotheses is used.

**Reverse** (`candidateCriterion_reverse`), from the input hypotheses and the four comparisons only, in the
commission's order, one named theorem per step:
1. `criterion_rotor_eq` — the FULL rotor fields at T_j and T_i agree: on a visited cell by the rotor comparison and
   `RealisesArcs.rotorLookup_correct` at i; on an unvisited cell both returns carry the blank start symbol
   (`unvisited_symbols_start` with `W_returnTime_visited` and the common visited set). Blankness enters here only.
2. `criterion_tiling_eq`, `criterion_visitCount_eq`, `criterion_onGamma_eq` — the current tilings, visit counts and
   origin curves (`tiling_eq_of_rotor`, `visitCount_eq_of_tiling`, `onGamma_eq_of_tiling`).
3. `criterion_exchanged_eq` — the current exchange sets. The exchange rule `exchanged_iff` settles the cells passed
   twice, and `not_exchanged_of_zero` the cells passed zero times; at a cell passed once the F0 comparison and the
   input's `R.F0 = Exchanged (lapIter i blank)` decide.
4. `criterion_tiling_lap_eq`, `criterion_tiling_succ_eq`, `criterion_visitCount_lap_eq`,
   `criterion_visitCount_succ_eq` — the next tilings and counts (`tiling_lap_eq_of`; the j + 1 timestamp through
   `lapIter_succ'`).
5. `criterion_exchanged_succ_eq`, `criterion_exchanged_lap_eq` — the next exchange sets, by the same case analysis at
   stage j + 1 with the F1 comparison and the input's `R.F1 = Exchanged (lapIter (i + 1) blank)`.
6. `criterion_arcs_eq`, `criterion_piDom_iff`, `criterion_piDom_iff_record` — the four arc fields of
   `observeArcs blank j` and `observeArcs blank i` agree, hence their Π-domains (derived from arcs0, arcs1 and arcsFos)
   agree, and both are R's (`RealisesArcs.piDom_iff`). This precedes every use of the π comparison, so that
   comparison cannot hold vacuously: the candidate-domain membership it needs is DERIVED from the input's.
7. `criterion_parity_eq` — the parities at T_j and T_i agree on the input's Π-domain: membership is carried to the
   candidate's domain and to R's by step 6, then the π comparison and the input's `RealisesArcs.π` give both values.
8. `criterion_stageRecord_eq` (L7′, `stageRecord_congr`, from steps 2, 3, 5 and 7), `criterion_observeArcs_eq` (the
   actual-stage bridge `observeArcs_eq_stageRecord` on both sides and the common visited set), `criterion_realises`
   (the unchanged characterisation `realisesArcs_iff_eq` with `RealisesArcs.eq_observeArcs`) and
   `criterion_rotorOracleCorrect` (step 1 at the oracle's cells, through `W_returnTime_symbols`).

Not assumed in the reverse direction: candidate realisation, candidate oracle correctness, equality of the full rotor
fields or of the records. Timestamps: the rotor and π comparisons read T_j (`lapIter j blank`), F0 the stage j, and F1
and the fossil geometry the stage j + 1 (`lapIter (j + 1) blank`). No oddness hypothesis; j = i is not assumed.
-/

namespace TurmiteLean.Parity

/-! ## The reverse chain, in the commission's order -/

/-- **Step 1 — the full rotor fields.** At a visited cell the rotor comparison gives the candidate's rotor as the
lookup, which is the input's T_i rotor (`RealisesArcs.rotorLookup_correct`); at an unvisited cell — unvisited at T_i,
hence at T_j by the common visited set — both actual returns still carry the blank start symbol
(`unvisited_symbols_start`, the only use of blankness). -/
theorem criterion_rotor_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x)) :
    ∀ x : Cell, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x) := by
  intro x
  cases hx : visitedIter i blank emptyVisited x with
  | true =>
    have hi := hR.rotorLookup_correct blank_blockAligned o ho x
    rw [W_returnTime_symbols blank blank_blockAligned i] at hi
    exact (h1 x hx).symm.trans hi
  | false =>
    have hvi : (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).visited x = false := by
      rw [W_returnTime_visited blank blank_blockAligned i]
      exact hx
    have hvj : (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = false := by
      rw [W_returnTime_visited blank blank_blockAligned j, hV]
      exact hx
    have si := unvisited_symbols_start blank _ x hvi
    have sj := unvisited_symbols_start blank _ x hvj
    rw [W_returnTime_symbols blank blank_blockAligned i] at si
    rw [W_returnTime_symbols blank blank_blockAligned j] at sj
    rw [si, sj]

/-- **Step 2 — the current tilings** (`tiling_eq_of_rotor`). -/
theorem criterion_tiling_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x)) :
    tiling (lapIter j blank) = tiling (lapIter i blank) :=
  tiling_eq_of_rotor (criterion_rotor_eq i j R o hR ho hV h1)

/-- **Step 2 — the current visit counts** (`visitCount_eq_of_tiling`). -/
theorem criterion_visitCount_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x)) :
    visitCount (lapIter j blank) = visitCount (lapIter i blank) :=
  visitCount_eq_of_tiling (criterion_tiling_eq i j R o hR ho hV h1)

/-- **Step 2 — the current origin curves** (`onGamma_eq_of_tiling`). -/
theorem criterion_onGamma_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x)) :
    OnGamma (lapIter j blank) = OnGamma (lapIter i blank) :=
  onGamma_eq_of_tiling (criterion_tiling_eq i j R o hR ho hV h1)

/-- **Step 3 — the current exchange sets.** By the visit count (equal at T_j and T_i by step 2): zero passes, neither
is exchanged (`not_exchanged_of_zero`); two passes, both are (`exchanged_iff`, the exchange rule); one pass, the F0
comparison gives the candidate's exchange as `R.F0`, which is the input's (`RealisesArcs.F0`). -/
theorem criterion_exchanged_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) :
    Exchanged (lapIter j blank) = Exchanged (lapIter i blank) := by
  have hc := criterion_visitCount_eq i j R o hR ho hV h1
  funext x
  apply propext
  rcases visitCount_cases (lapIter j blank) x with hz | hone | htwo
  · have hzi : visitCount (lapIter i blank) x = 0 := (congrFun hc x).symm.trans hz
    exact ⟨fun h => absurd h (not_exchanged_of_zero _ x hz), fun h => absurd h (not_exchanged_of_zero _ x hzi)⟩
  · exact (h2 x hone).symm.trans (Iff.of_eq (congrFun hR.F0 x))
  · have htwoi : visitCount (lapIter i blank) x = 2 := (congrFun hc x).symm.trans htwo
    exact ⟨fun _ => (exchanged_iff _ x).mpr (Or.inr htwoi), fun _ => (exchanged_iff _ x).mpr (Or.inr htwo)⟩

/-- **Step 4 — the next tilings** (`tiling_lap_eq_of`, from steps 2 and 3), in the `lapSymbols` form. -/
theorem criterion_tiling_lap_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) :
    tiling (lapSymbols (lapIter j blank)) = tiling (lapSymbols (lapIter i blank)) :=
  tiling_lap_eq_of (criterion_tiling_eq i j R o hR ho hV h1) (criterion_exchanged_eq i j R o hR ho hV h1 h2)

/-- **Step 4 — the next tilings at the stage j + 1** (the timestamp through `lapIter_succ'`). -/
theorem criterion_tiling_succ_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) :
    tiling (lapIter (j + 1) blank) = tiling (lapIter (i + 1) blank) := by
  rw [lapIter_succ' j blank, lapIter_succ' i blank]
  exact criterion_tiling_lap_eq i j R o hR ho hV h1 h2

/-- **Step 4 — the next visit counts**, in the `lapSymbols` form. -/
theorem criterion_visitCount_lap_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) :
    visitCount (lapSymbols (lapIter j blank)) = visitCount (lapSymbols (lapIter i blank)) :=
  visitCount_eq_of_tiling (criterion_tiling_lap_eq i j R o hR ho hV h1 h2)

/-- **Step 4 — the next visit counts at the stage j + 1.** -/
theorem criterion_visitCount_succ_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) :
    visitCount (lapIter (j + 1) blank) = visitCount (lapIter (i + 1) blank) :=
  visitCount_eq_of_tiling (criterion_tiling_succ_eq i j R o hR ho hV h1 h2)

/-- **Step 5 — the next exchange sets, at the stage j + 1.** The case analysis of step 3 at T_{j+1}, with the counts
of step 4: zero and two passes by the exchange rule; one pass by the F1 comparison and the input's
`R.F1 = Exchanged (lapIter (i + 1) blank)` (`RealisesArcs.F1`). -/
theorem criterion_exchanged_succ_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))
    (h3 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
      (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) :
    Exchanged (lapIter (j + 1) blank) = Exchanged (lapIter (i + 1) blank) := by
  have hc := criterion_visitCount_succ_eq i j R o hR ho hV h1 h2
  funext x
  apply propext
  rcases visitCount_cases (lapIter (j + 1) blank) x with hz | hone | htwo
  · have hzi : visitCount (lapIter (i + 1) blank) x = 0 := (congrFun hc x).symm.trans hz
    exact ⟨fun h => absurd h (not_exchanged_of_zero _ x hz), fun h => absurd h (not_exchanged_of_zero _ x hzi)⟩
  · exact (h3 x hone).symm.trans (Iff.of_eq (congrFun hR.F1 x))
  · have htwoi : visitCount (lapIter (i + 1) blank) x = 2 := (congrFun hc x).symm.trans htwo
    exact ⟨fun _ => (exchanged_iff _ x).mpr (Or.inr htwoi), fun _ => (exchanged_iff _ x).mpr (Or.inr htwo)⟩

/-- **Step 5 — the next exchange sets**, in the `lapSymbols` form (through `lapIter_succ'`). -/
theorem criterion_exchanged_lap_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))
    (h3 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
      (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) :
    Exchanged (lapSymbols (lapIter j blank)) = Exchanged (lapSymbols (lapIter i blank)) := by
  rw [← lapIter_succ' j blank, ← lapIter_succ' i blank]
  exact criterion_exchanged_succ_eq i j R o hR ho hV h1 h2 h3

/-- **Step 6 — the four arc fields** of the candidate's and the input's actual records: arcs0 and arcsAtt in the
current tiling (steps 2 and 3), arcs1 and arcsFos — the fossil geometry — in the tiling of the stage j + 1 (steps 4
and 5), through `onGamma_eq_of_tiling` and `onCompanion_eq_of`. -/
theorem criterion_arcs_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))
    (h3 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
      (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) :
    (observeArcs blank j).arcs0 = (observeArcs blank i).arcs0 ∧
      (observeArcs blank j).arcsAtt = (observeArcs blank i).arcsAtt ∧
      (observeArcs blank j).arcs1 = (observeArcs blank i).arcs1 ∧
      (observeArcs blank j).arcsFos = (observeArcs blank i).arcsFos := by
  have ht := criterion_tiling_eq i j R o hR ho hV h1
  have hE := criterion_exchanged_eq i j R o hR ho hV h1 h2
  have ht1 := criterion_tiling_succ_eq i j R o hR ho hV h1 h2
  have hE1 := criterion_exchanged_succ_eq i j R o hR ho hV h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · show arcsOf (tiling (lapIter j blank)) (OnGamma (lapIter j blank)) =
      arcsOf (tiling (lapIter i blank)) (OnGamma (lapIter i blank))
    rw [ht, criterion_onGamma_eq i j R o hR ho hV h1]
  · show arcsOf (tiling (lapIter j blank)) (OnCompanion (lapIter j blank)) =
      arcsOf (tiling (lapIter i blank)) (OnCompanion (lapIter i blank))
    rw [onCompanion_eq_of ht hE, ht]
  · show arcsOf (tiling (lapIter (j + 1) blank)) (OnGamma (lapIter (j + 1) blank)) =
      arcsOf (tiling (lapIter (i + 1) blank)) (OnGamma (lapIter (i + 1) blank))
    rw [ht1, onGamma_eq_of_tiling ht1]
  · show arcsOf (tiling (lapIter (j + 1) blank)) (OnCompanion (lapIter (j + 1) blank)) =
      arcsOf (tiling (lapIter (i + 1) blank)) (OnCompanion (lapIter (i + 1) blank))
    rw [onCompanion_eq_of ht1 hE1, ht1]

/-- **Step 6 — the Π-domains.** The Π-domain of a record is derived from its arc fields arcs0, arcs1 and arcsFos,
equal by `criterion_arcs_eq`. -/
theorem criterion_piDom_iff (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))
    (h3 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
      (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) (x : Cell) :
    (observeArcs blank j).erase.PiDom x ↔ (observeArcs blank i).erase.PiDom x := by
  obtain ⟨e0, _, e1, eF⟩ := criterion_arcs_eq i j R o hR ho hV h1 h2 h3
  show ObsPi (arcHalfEdges (observeArcs blank j).arcs0) (arcHalfEdges (observeArcs blank j).arcs1)
      (arcHalfEdges (observeArcs blank j).arcsFos) x ↔
    ObsPi (arcHalfEdges (observeArcs blank i).arcs0) (arcHalfEdges (observeArcs blank i).arcs1)
      (arcHalfEdges (observeArcs blank i).arcsFos) x
  rw [e0, e1, eF]

/-- **Step 6 — the candidate's Π-domain is R's** (with the input's `RealisesArcs.piDom_iff`). -/
theorem criterion_piDom_iff_record (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))
    (h3 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
      (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) (x : Cell) :
    (observeArcs blank j).erase.PiDom x ↔ R.erase.PiDom x :=
  (criterion_piDom_iff i j R o hR ho hV h1 h2 h3 x).trans (hR.piDom_iff x).symm

/-- **Step 7 — the parities on the input's Π-domain.** A cell of the Π-domain of the input's stage record is a cell
of `(observeArcs blank i).erase.PiDom` (the bridge `observeArcs_eq_stageRecord`), hence of the candidate's Π-domain
and of R's (step 6 — derived, so the π comparison is used only where its domain hypothesis is proved); there the π
comparison gives `R.π` as the candidate's parity and the input's `RealisesArcs.π` as the input's. -/
theorem criterion_parity_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))
    (h3 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
      (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x))
    (h4 : ∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
      R.π ⟨x, hx⟩ = parity (lapIter j blank x)) :
    ∀ x : Cell, (stageRecord (lapIter i blank) (visitedIter i blank emptyVisited)).erase.PiDom x →
      parity (lapIter j blank x) = parity (lapIter i blank x) := by
  intro x hx
  have hxi : (observeArcs blank i).erase.PiDom x := by
    rw [observeArcs_eq_stageRecord blank i]
    exact hx
  have hxj : (observeArcs blank j).erase.PiDom x := (criterion_piDom_iff i j R o hR ho hV h1 h2 h3 x).mpr hxi
  have hxR : R.erase.PiDom x := (hR.piDom_iff x).mpr hxi
  exact (h4 x hxj hxR).symm.trans (hR.π x hxR)

/-- **Step 8 — L7′ at the actual stages**: the candidate's and the input's stage records with the common visited set
are equal (`stageRecord_congr` with steps 2, 3, 5 and 7). -/
theorem criterion_stageRecord_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))
    (h3 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
      (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x))
    (h4 : ∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
      R.π ⟨x, hx⟩ = parity (lapIter j blank x)) :
    stageRecord (lapIter j blank) (visitedIter i blank emptyVisited) =
      stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) :=
  stageRecord_congr (lapIter i blank) (lapIter j blank) (visitedIter i blank emptyVisited)
    (criterion_tiling_eq i j R o hR ho hV h1) (criterion_exchanged_eq i j R o hR ho hV h1 h2)
    (criterion_exchanged_lap_eq i j R o hR ho hV h1 h2 h3) (criterion_parity_eq i j R o hR ho hV h1 h2 h3 h4)

/-- **Step 8 — the candidate's actual record is the input's**: the actual-stage bridge `observeArcs_eq_stageRecord`
on both sides, the common visited set, and `criterion_stageRecord_eq`. -/
theorem criterion_observeArcs_eq (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))
    (h3 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
      (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x))
    (h4 : ∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
      R.π ⟨x, hx⟩ = parity (lapIter j blank x)) :
    observeArcs blank j = observeArcs blank i := by
  rw [observeArcs_eq_stageRecord blank j, observeArcs_eq_stageRecord blank i, hV]
  exact criterion_stageRecord_eq i j R o hR ho hV h1 h2 h3 h4

/-- **Step 8 — candidate realisation**, through the unchanged characterisation `realisesArcs_iff_eq`:
R = `observeArcs blank i` (`RealisesArcs.eq_observeArcs`) = `observeArcs blank j`. -/
theorem criterion_realises (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))
    (h3 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
      (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x))
    (h4 : ∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
      R.π ⟨x, hx⟩ = parity (lapIter j blank x)) :
    RealisesArcs R blank j :=
  (realisesArcs_iff_eq R blank j).mpr
    (hR.eq_observeArcs.trans (criterion_observeArcs_eq i j R o hR ho hV h1 h2 h3 h4).symm)

/-- **Step 8 — the same rotor oracle is correct at j**: at each of its cells it reports the T_i rotor (`ho`), which
is the T_j rotor by step 1 (both read through `W_returnTime_symbols`). -/
theorem criterion_rotorOracleCorrect (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x)) :
    RotorOracleCorrect blank blank_blockAligned j R o := by
  intro c
  rw [ho c, W_returnTime_symbols blank blank_blockAligned i, W_returnTime_symbols blank blank_blockAligned j]
  exact (criterion_rotor_eq i j R o hR ho hV h1 c.val).symm

/-- **The reverse direction of L7″**: from the input hypotheses (`hR`, `ho`, `hV`) and the four comparisons only,
the candidate realises R and the same rotor oracle is correct at j. -/
theorem candidateCriterion_reverse (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited)
    (h1 : ∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))
    (h2 : ∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))
    (h3 : ∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 →
      (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x))
    (h4 : ∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
      R.π ⟨x, hx⟩ = parity (lapIter j blank x)) :
    RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o :=
  ⟨criterion_realises i j R o hR ho hV h1 h2 h3 h4, criterion_rotorOracleCorrect i j R o hR ho hV h1⟩

/-! ## The forward direction and the package -/

/-- **The forward direction of L7″**, from candidate realisation and oracle correctness at j alone: the rotor lookup is
the T_j rotor everywhere (`RealisesArcs.rotorLookup_correct` at j), and F0, F1 and π are the realisation clauses at j
(the restricting hypotheses of the four comparisons are accepted and not needed). -/
theorem criterion_forward (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hRj : RealisesArcs R blank j) (hoj : RotorOracleCorrect blank blank_blockAligned j R o) :
    (∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x)) ∧
      (∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) ∧
      (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) ∧
      (∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
        R.π ⟨x, hx⟩ = parity (lapIter j blank x)) := by
  refine ⟨fun x _ => ?_, fun x _ => Iff.of_eq (congrFun hRj.F0 x), fun x _ => Iff.of_eq (congrFun hRj.F1 x),
    fun x _ hx => hRj.π x hx⟩
  have hj := hRj.rotorLookup_correct blank_blockAligned o hoj x
  rw [W_returnTime_symbols blank blank_blockAligned j] at hj
  exact hj

/-- **L7″ — the factorised finite criterion C2** (Appendix C, verbatim). For an authentic input at the blank return i
and a candidate index j with the same visited set: candidate realisation of R together with correctness of the same
rotor oracle at j is equivalent to the four comparisons — the rotor lookup on the common visited set at T_j, F0 at
the cells passed exactly once at stage j, F1 at the cells passed exactly once at stage j + 1, and the stored π on the
candidate's Π-domain at T_j. Forward: `criterion_forward`; reverse: `candidateCriterion_reverse`. -/
theorem candidateCriterion (i j : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hV : visitedIter j blank emptyVisited = visitedIter i blank emptyVisited) :
    (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o) ↔
      ((∀ x : Cell, visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x)) ∧
        (∀ x : Cell, visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)) ∧
        (∀ x : Cell, visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)) ∧
        (∀ x : Cell, (observeArcs blank j).erase.PiDom x → ∀ hx : R.erase.PiDom x,
          R.π ⟨x, hx⟩ = parity (lapIter j blank x))) :=
  ⟨fun h => criterion_forward i j R o h.1 h.2,
    fun h => candidateCriterion_reverse i j R o hR ho hV h.1 h.2.1 h.2.2.1 h.2.2.2⟩

end TurmiteLean.Parity
