import TurmiteLean.Parity.C2LabelDetermination

/-!
# C2 recovery, part 1: the singleton selector and the recovery composition

Item 2 of the m6-c2-recovery commission.

**The selector.** `C2LabelReadout.selectSingleton` is a pure function of a captured readout with three cases,
written as four exhaustive and non-overlapping arms: an incomplete readout gives `none`; a completed readout whose
label list is exactly `[v]` gives `some v`; a completed readout with any other label list gives `none` (the empty
list, and any list of two or more labels, in particular `[0, 1]`). It never chooses a value from `[0, 1]`, never reads
an incomplete readout as an empty completed set and supplies no stand-in label (`selectSingleton_eq_some_iff`,
`selectSingleton_eq_none_iff`). Its kernel dependency set is empty.

**The recovery composition.** `c2Recover R o ov e fuel` invokes the reviewed `c2LabelSurvey` ONCE, on the record, the
two original restricted oracles, the half-edge e and one public fuel, and RETAINS its captured readout
(`C2Recovery.readout`). The answer `C2Recovery.answer` is a projection: the selector applied to the captured readout;
so are the transcript, the comparison-read account and the read bound. Operational inputs: R, o, ov, e and the public
fuel, and nothing else (no authenticity proof, determination hypothesis, return index, history, certificate, adequate
budget or supplied answer).

**What is proved.** The branch equations (`selectSingleton_incomplete`, `selectSingleton_singleton`,
`selectSingleton_nil`, `selectSingleton_cons_cons`, `c2Recover_readout`, `c2Recover_answer_eq`,
`c2Recover_answer_of_ready`, `c2Recover_answer_of_not_ready`); the three faces of `none`
(`c2Recover_answer_none_cases`: an incomplete readout, the completed-empty result or the completed two-label result,
so `none` is NOT an authenticity rejection); no additional oracle question or stored-record read
(`c2Recover_transcript`, `c2Recover_reads`, `c2Recover_readBound`); footprint determinism from the captured readout's
own transcript (`c2Recover_det`, `c2Recover_det_answer`); soundness at EVERY fuel for an authentic odd input, WITHOUT
`DeterminedByData` (`c2Recover_sound`, through the reviewed `c2LabelSurvey_singleton_own`, and
`c2Recover_sound_compatible`); persistence at every larger fuel, with readiness derived from the returned value and
the reviewed stability `c2LabelSurvey_stable` (`c2Recover_persist`); and, under `DeterminedByData` only, the
eventual return of the input's actual label (`determinedByData_c2Recover_eventually`). Soundness is unconditional;
guaranteed recovery at every authentic odd input is what determination is needed for.

Scope. The adopted M2 construction and the M1 reading (individual pointwise stored-field or domain reads, all inside
the reviewed boundary `c2ReadsOf`, reused unchanged) are continued within their recorded scope; the established M1/M2
access contract is preserved and no new contract is introduced. U1 remains unresolved: this is a mathematical
operational model, not a claim of executable stored-record access, and resolving U1 is not needed to prove these
results in the existing mathematical access model. Everything is symbolic: no concrete trajectory or candidate is
evaluated, the search is not executed, and no synthetic witness, Golly run, extraction, empirical validation, push,
amendment of earlier commits or Addendum 4 work is involved. The correctness theorems are conditional on input
authenticity: `none` is not an authenticity rejection (it covers incompleteness, the completed-empty result and the
completed two-label result), and neither readiness nor a labelled result is an authenticity test. The trial fuel, the
search limit, the number of attempts and elementary execution time are four different quantities, none equated with
another: no running-time bound and no executable implementation is claimed. None of `DeterminedByData`,
`DeterminedByFiniteObservations` and `C2EventualRecovery` is proved true or false, and neither a singleton nor a
two-label occurrence on R is established; nothing here is an executable or elementary-step reading of achievement
(c). Stop line: no execution of the search, no universal determination or non-determination on R, no resolution of
U1, no selector integrated into M6/M7, no elimination of the transducer's residual inputs, no empirical execution and
no Addendum 4.
-/

namespace TurmiteLean.Parity

/-! ## The singleton selector -/

/-- **The singleton selector** on a captured readout. Three cases, written as four exhaustive and non-overlapping
arms: an incomplete readout gives `none`; a completed readout whose label list is exactly `[v]` gives `some v`; a
completed readout with any other label list gives `none`, the two remaining list shapes being the empty list and a
list of two or more labels (in particular `[0, 1]`). No value is chosen from `[0, 1]`, an incomplete readout is not
read as an empty completed set, and no stand-in label is supplied. (The overlapping form with a final wildcard arm
compiles through a sparse case analysis that depends on `propext`; this form has an empty kernel dependency set.) -/
def C2LabelReadout.selectSingleton : C2LabelReadout → Option Parity
  | .incomplete _ => none
  | .complete _ _ [] => none
  | .complete _ _ [v] => some v
  | .complete _ _ (_ :: _ :: _) => none

/-- The Boolean completion test and the propositional completeness agree (both are the reviewed constructor tests). -/
theorem C2LabelReadout.isComplete_iff (r : C2LabelReadout) : r.isComplete = true ↔ r.IsComplete := by
  cases r with
  | incomplete _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => False.elim h⟩
  | complete _ _ _ => exact ⟨fun _ => trivial, fun _ => rfl⟩

/-- Branch equation: an incomplete readout selects nothing. -/
theorem selectSingleton_incomplete (p : C2Population) : (C2LabelReadout.incomplete p).selectSingleton = none :=
  rfl

/-- Branch equation: a completed singleton `[v]` selects v. -/
theorem selectSingleton_singleton (p : C2Population) (cs : List (Nat × Parity)) (v : Parity) :
    (C2LabelReadout.complete p cs [v]).selectSingleton = some v :=
  rfl

/-- Branch equation: the completed-empty result selects nothing. -/
theorem selectSingleton_nil (p : C2Population) (cs : List (Nat × Parity)) :
    (C2LabelReadout.complete p cs []).selectSingleton = none :=
  rfl

/-- Branch equation: a completed result with two or more labels (in particular `[0, 1]`) selects nothing. -/
theorem selectSingleton_cons_cons (p : C2Population) (cs : List (Nat × Parity)) (a b : Parity) (rest : List Parity) :
    (C2LabelReadout.complete p cs (a :: b :: rest)).selectSingleton = none :=
  rfl

/-- **A value is selected exactly for a completed singleton**: `some v` iff the captured labels are `some [v]`. -/
theorem selectSingleton_eq_some_iff (r : C2LabelReadout) (v : Parity) :
    r.selectSingleton = some v ↔ r.labels = some [v] := by
  cases r with
  | incomplete _ =>
    exact ⟨fun h => absurd h.symm (Option.some_ne_none v), fun h => absurd h.symm (Option.some_ne_none [v])⟩
  | complete _ _ ls =>
    cases ls with
    | nil =>
      exact ⟨fun h => absurd h.symm (Option.some_ne_none v),
        fun h => absurd (Option.some.inj h).symm (List.cons_ne_nil v [])⟩
    | cons x rest =>
      cases rest with
      | nil =>
        constructor
        · intro h
          have hx : x = v := Option.some.inj h
          subst hx
          rfl
        · intro h
          have hx : x = v := (List.cons.inj (Option.some.inj h)).1
          subst hx
          rfl
      | cons y rest' =>
        exact ⟨fun h => absurd h.symm (Option.some_ne_none v),
          fun h => absurd (List.cons.inj (Option.some.inj h)).2 (List.cons_ne_nil y rest')⟩

/-- **Nothing is selected exactly when** the readout is incomplete or its completed label list does not have length
one. -/
theorem selectSingleton_eq_none_iff (r : C2LabelReadout) :
    r.selectSingleton = none ↔ r.labels = none ∨ ∃ ls, r.labels = some ls ∧ ls.length ≠ 1 := by
  cases r with
  | incomplete _ => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | complete _ _ ls =>
    cases ls with
    | nil => exact ⟨fun _ => Or.inr ⟨[], rfl, Nat.zero_ne_one⟩, fun _ => rfl⟩
    | cons x rest =>
      cases rest with
      | nil =>
        constructor
        · intro h
          exact absurd h (Option.some_ne_none x)
        · rintro (h | ⟨ls, h, hl⟩)
          · exact absurd h (Option.some_ne_none [x])
          · have e1 : [x] = ls := Option.some.inj h
            subst e1
            exact absurd List.length_singleton hl
      | cons y rest' =>
        refine ⟨fun _ => Or.inr ⟨x :: y :: rest', rfl, fun hl => ?_⟩, fun _ => rfl⟩
        rw [List.length_cons, List.length_cons] at hl
        omega

/-! ## The recovery composition -/

/-- **The captured result of the recovery composition**: the captured readout, retained whole (hence its transcript,
its comparison-read account and its read bound). The answer is a projection of it. -/
structure C2Recovery where
  readout : C2LabelReadout

/-- **The answer**: the singleton selector applied to the captured readout. -/
def C2Recovery.answer (s : C2Recovery) : Option Parity := s.readout.selectSingleton

/-- The external transcript of the captured readout. -/
def C2Recovery.transcript (s : C2Recovery) : List Query := s.readout.transcript

/-- The comparison-read account of the captured readout. -/
def C2Recovery.reads (s : C2Recovery) : List (Nat × C2Read) := s.readout.reads

/-- The summed read bound of the captured readout. -/
def C2Recovery.readBound (s : C2Recovery) : Nat := s.readout.readBound

/-- **The recovery composition**: the reviewed `c2LabelSurvey` invoked ONCE on the record, the two original restricted
oracles, the half-edge e and one public fuel; its captured readout is retained. Operational inputs: R, o, ov, e and
the public fuel, and nothing else. -/
noncomputable def c2Recover (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) : C2Recovery :=
  ⟨c2LabelSurvey R o ov e fuel⟩

/-! ## Branch equations and projections -/

/-- The captured readout is the reviewed public readout at the same inputs. -/
theorem c2Recover_readout (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) :
    (c2Recover R o ov e fuel).readout = c2LabelSurvey R o ov e fuel :=
  rfl

/-- The answer is the selector applied to the captured readout. -/
theorem c2Recover_answer_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) :
    (c2Recover R o ov e fuel).answer = (c2LabelSurvey R o ov e fuel).selectSingleton :=
  rfl

/-- **A value is returned exactly for a completed singleton** of the captured readout. -/
theorem c2Recover_answer_eq_some_iff (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (v : Parity) :
    (c2Recover R o ov e fuel).answer = some v ↔ (c2LabelSurvey R o ov e fuel).labels = some [v] :=
  selectSingleton_eq_some_iff (c2LabelSurvey R o ov e fuel) v

/-- Branch equation, ready population: the selector of the completed readout of the reviewed gate. -/
theorem c2Recover_answer_of_ready (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat)
    (h : (c2Survey R o ov fuel).ready = true) :
    (c2Recover R o ov e fuel).answer =
      (C2LabelReadout.complete (c2Survey R o ov fuel) (c2Contributions (c2Survey R o ov fuel) e)
        (c2LabelSet (c2Contributions (c2Survey R o ov fuel) e))).selectSingleton :=
  congrArg C2LabelReadout.selectSingleton (c2LabelReadout_of_ready (c2Survey R o ov fuel) e h)

/-- Branch equation, population not ready: no value (incompleteness, not an authenticity rejection). -/
theorem c2Recover_answer_of_not_ready (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat)
    (h : (c2Survey R o ov fuel).ready = false) : (c2Recover R o ov e fuel).answer = none :=
  (congrArg C2LabelReadout.selectSingleton (c2LabelReadout_of_not_ready (c2Survey R o ov fuel) e h)).trans rfl

/-- **The three faces of `none`**: no value is returned exactly when the captured readout is incomplete, or is the
completed-empty result, or is the completed two-label result. `none` is therefore NOT an authenticity rejection; a
completed singleton `[0]` or `[1]` always gives a value. -/
theorem c2Recover_answer_none_cases (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) :
    (c2Recover R o ov e fuel).answer = none ↔
      (c2LabelSurvey R o ov e fuel).labels = none ∨ (c2LabelSurvey R o ov e fuel).labels = some [] ∨
        (c2LabelSurvey R o ov e fuel).labels = some [0, 1] := by
  rw [c2Recover_answer_eq, selectSingleton_eq_none_iff]
  constructor
  · rintro (h | ⟨ls, h, hl⟩)
    · exact Or.inl h
    · have hls := ((c2LabelReadout_labels_some_iff (c2Survey R o ov fuel) e ls).mp h).2
      rcases c2LabelSet_cases (c2Contributions (c2Survey R o ov fuel) e) with h0 | h0 | h0 | h0
      · exact Or.inr (Or.inl (h.trans (congrArg some (hls.trans h0))))
      · exact absurd (show ls.length = 1 by rw [hls, h0, List.length_singleton]) hl
      · exact absurd (show ls.length = 1 by rw [hls, h0, List.length_singleton]) hl
      · exact Or.inr (Or.inr (h.trans (congrArg some (hls.trans h0))))
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨[], h, Nat.zero_ne_one⟩
    · exact Or.inr ⟨[0, 1], h, by decide⟩

/-! ## No additional oracle question or stored-record read -/

/-- **No additional oracle question**: the transcript is exactly the one observer transcript. -/
theorem c2Recover_transcript (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) :
    (c2Recover R o ov e fuel).transcript = (observation R o ov fuel).transcript :=
  c2LabelSurvey_transcript R o ov e fuel

/-- **No additional stored-record read**: the comparison-read account is exactly the captured population's. -/
theorem c2Recover_reads (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) :
    (c2Recover R o ov e fuel).reads = (c2Survey R o ov fuel).reads :=
  c2LabelSurvey_reads R o ov e fuel

/-- The read bound is exactly the captured population's. -/
theorem c2Recover_readBound (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) :
    (c2Recover R o ov e fuel).readBound = (c2Survey R o ov fuel).readBound :=
  c2LabelSurvey_readBound R o ov e fuel

/-! ## Footprint determinism -/

/-- **Footprint determinism from the captured readout's transcript**: for fixed R and e, a second oracle pair that
agrees with every question of the captured readout's own transcript gives the same captured result (readout and
answer), through the reviewed `c2LabelSurvey_det`; no intermediate equality is assumed. -/
theorem c2Recover_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat)
    (h : ∀ q ∈ (c2Recover R o ov e fuel).transcript, q.AgreesWith R o' ov') :
    c2Recover R o' ov' e fuel = c2Recover R o ov e fuel :=
  congrArg C2Recovery.mk (c2LabelSurvey_det R o o' ov ov' e fuel
    (fun q hq => h q (by rw [c2Recover_transcript]; exact hq)))

/-- The answer is the same under footprint agreement. -/
theorem c2Recover_det_answer (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat)
    (h : ∀ q ∈ (c2Recover R o ov e fuel).transcript, q.AgreesWith R o' ov') :
    (c2Recover R o' ov' e fuel).answer = (c2Recover R o ov e fuel).answer :=
  congrArg C2Recovery.answer (c2Recover_det R o o' ov ov' e fuel h)

/-! ## Soundness without determination -/

/-- **Soundness at every fuel, without `DeterminedByData`**: at an authentic ODD input, whenever the answer is
`some v`, v is the input's actual crossing label at e (the reviewed `c2LabelSurvey_singleton_own`). -/
theorem c2Recover_sound (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hi : i % 2 = 1)
    (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (v : Parity)
    (h : (c2Recover R o ov e fuel).answer = some v) : v = historyParity blank blank_blockAligned i e :=
  (c2LabelSurvey_singleton_own i R o ov e fuel hi hR ho hov v ((c2Recover_answer_eq_some_iff R o ov e fuel v).mp h)).symm

/-- **Every compatible odd return has the returned label**: at an authentic input, a returned value v is the crossing
label at e of every odd blank return compatible with the same R, o and ov (the reviewed `c2LabelSurvey_singleton`). -/
theorem c2Recover_sound_compatible (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) (hR : RealisesArcs R blank i)
    (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) (v : Parity)
    (h : (c2Recover R o ov e fuel).answer = some v) :
    ∀ j : Nat, j % 2 = 1 → RealisesArcs R blank j → RotorOracleCorrect blank blank_blockAligned j R o →
      VisOracleCorrect blank blank_blockAligned j R.erase ov → historyParity blank blank_blockAligned j e = v :=
  c2LabelSurvey_singleton i R o ov e fuel hR ho hov v ((c2Recover_answer_eq_some_iff R o ov e fuel v).mp h)

/-! ## Persistence -/

/-- **Persistence**: a value returned at some fuel is returned at every larger fuel. Readiness is derived from the
returned value (`c2LabelReadout_ready_of_labels`) and the reviewed stability `c2LabelSurvey_stable` is used; no
authenticity hypothesis is needed. -/
theorem c2Recover_persist (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel fuel' : Nat) (v : Parity)
    (h : (c2Recover R o ov e fuel).answer = some v) (hle : fuel ≤ fuel') :
    (c2Recover R o ov e fuel').answer = some v := by
  have hls := (c2Recover_answer_eq_some_iff R o ov e fuel v).mp h
  have hready : (c2Survey R o ov fuel).ready = true :=
    c2LabelReadout_ready_of_labels (c2Survey R o ov fuel) e [v] hls
  rw [c2Recover_answer_eq, c2LabelSurvey_stable R o ov e fuel fuel' hready hle]
  exact h

/-! ## Under determination: eventual return of the actual label -/

/-- **Under `DeterminedByData`, the actual label is eventually returned**: at every authentic ODD input there is a
public fuel N (an existential witness of the proof, from the reviewed `determinedByData_eventually_singleton`) such
that every fuel at least N returns `some` of the input's actual crossing label at e. The determination hypothesis
belongs to this theorem only. -/
theorem determinedByData_c2Recover_eventually (hD : DeterminedByData) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge)
    (hi : i % 2 = 1) (hR : RealisesArcs R blank i) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov) :
    ∃ N, ∀ fuel, N ≤ fuel → (c2Recover R o ov e fuel).answer = some (historyParity blank blank_blockAligned i e) := by
  obtain ⟨N, hN⟩ := determinedByData_eventually_singleton hD i R o ov e hi hR ho hov
  exact ⟨N, fun fuel hf => (c2Recover_answer_eq_some_iff R o ov e fuel _).mpr (hN fuel hf).1⟩

end TurmiteLean.Parity
