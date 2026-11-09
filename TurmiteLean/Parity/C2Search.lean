import TurmiteLean.Parity.C2Selector

/-!
# C2 recovery, part 2: the bounded stopping search over trial fuels

Item 3 of the m6-c2-recovery commission.

**The inclusive convention.** `c2LabelSearch R o ov e limit` examines the trial fuels `0, 1, …, limit` IN ORDER,
both endpoints included, so at most `limit + 1` trials are attempted. It is ordinary structural recursion on the
search limit; each trial is one call of the reviewed `c2LabelSurvey` at that trial fuel, and the stopping test is the
captured readout's Boolean completion test `C2LabelReadout.isComplete`, nothing else.

**Stopping.** The search stops at the FIRST completed readout, whatever its completed label set is (empty,
singleton or two-label): ambiguity is a completed result, not a reason to search further. The result retains every
attempted trial fuel with its actual captured readout, the stopping attempt included (`C2SearchAttempt`); exhaustion
(`C2SearchResult.exhausted`: every trial in the range attempted, none completed) and completion
(`C2SearchResult.found`: the attempts up to and including the stopping one, the discovered trial fuel and the
captured completed readout) are distinct constructors. Once found, a larger limit returns the SAME result: the found
arm returns its arguments, and no trial after the stop is evaluated or accounted for. No classical choice operator,
no least-number search over a semantic existence theorem, no supplied threshold and no compatibility or history
predicate occurs in the definition: every stopping decision is derived from an actual captured result.

**What is proved.** The branch equations (`c2LabelSearch_zero_of_complete`, `c2LabelSearch_zero_of_incomplete`,
`c2LabelSearch_succ_of_found`, `c2LabelSearch_succ_of_exhausted_complete`,
`c2LabelSearch_succ_of_exhausted_incomplete`); the closed form `c2LabelSearch_closed_form`; positional provenance
(`c2LabelSearch_attempts_provenance`: every recorded attempt is the reviewed readout at its recorded trial fuel;
`c2LabelSearch_attempts_fuel`: the k-th attempt is at trial fuel k; `c2LabelSearch_attempts_eq`); the zero-limit case
(`c2LabelSearch_zero_attempts`); at most `limit + 1` attempts (`c2LabelSearch_attempts_length_le`); completion at the
least completed trial within the searched range (`c2LabelSearch_found_le`, `c2LabelSearch_found_complete`,
`c2LabelSearch_found_readout`, `c2LabelSearch_found_least`, `c2LabelSearch_found_attempts`,
`c2LabelSearch_found_iff`); exhaustion means that no trial in the range completed
(`c2LabelSearch_exhausted_iff`, `c2LabelSearch_exhausted_attempts`); a completed trial within the range makes the
search complete (`c2LabelSearch_found_of_complete`, `c2LabelSearch_isFound_iff`); and a larger limit after
completion preserves the stopping fuel, the captured result and the entire executed attempt list
(`c2LabelSearch_found_mono`; `c2LabelSearch_attempts_succ` is the prefix fact).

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

/-! ## Attempts and results -/

/-- **One attempted trial**: the trial fuel and the actual captured readout of the reviewed `c2LabelSurvey` at that
trial fuel. -/
structure C2SearchAttempt where
  fuel : Nat
  readout : C2LabelReadout

/-- **The result of a bounded search.** `exhausted attempts`: every trial in the searched range was attempted, in
order, and none completed (all attempts retained). `found attempts fuel readout`: the attempts up to and INCLUDING the
stopping attempt, in order, the discovered trial fuel and the captured completed readout. -/
inductive C2SearchResult where
  | exhausted (attempts : List C2SearchAttempt)
  | found (attempts : List C2SearchAttempt) (fuel : Nat) (readout : C2LabelReadout)

/-- The attempted trials, in order (the stopping attempt included when found). -/
def C2SearchResult.attempts : C2SearchResult → List C2SearchAttempt
  | .exhausted atts => atts
  | .found atts _ _ => atts

/-- Projection equation: the attempts of an exhausted result. -/
theorem C2SearchResult.attempts_exhausted (atts : List C2SearchAttempt) :
    (C2SearchResult.exhausted atts).attempts = atts :=
  rfl

/-- Projection equation: the attempts of a completed result. -/
theorem C2SearchResult.attempts_found (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout) :
    (C2SearchResult.found atts f r).attempts = atts :=
  rfl

/-- Completion of the search, as a constructor test. -/
def C2SearchResult.isFound : C2SearchResult → Bool
  | .exhausted _ => false
  | .found _ _ _ => true

/-- Completion of the search, as a proposition. -/
def C2SearchResult.IsFound : C2SearchResult → Prop
  | .exhausted _ => False
  | .found _ _ _ => True

/-- The discovered trial fuel of a completed search (none for an exhausted one). -/
def C2SearchResult.stopFuel : C2SearchResult → Option Nat
  | .exhausted _ => none
  | .found _ f _ => some f

/-- The captured completed readout of a completed search (none for an exhausted one). -/
def C2SearchResult.result : C2SearchResult → Option C2LabelReadout
  | .exhausted _ => none
  | .found _ _ r => some r

/-! ## The bounded stopping search -/

/-- **The bounded stopping search** over the trial fuels `0, 1, …, limit` (inclusive at both ends: at most
`limit + 1` trials), by structural recursion on the search limit. At limit 0 the trial at fuel 0 is attempted. At a
larger limit, a completed search below is returned unchanged (its arguments; no further trial is evaluated), and an
exhausted one attempts the next trial fuel. The only stopping test is the captured readout's Boolean completion test:
any completed readout stops the search, whatever its label set. -/
noncomputable def c2LabelSearch (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) : Nat → C2SearchResult
  | 0 =>
    let r := c2LabelSurvey R o ov e 0
    if r.isComplete = true then .found [⟨0, r⟩] 0 r else .exhausted [⟨0, r⟩]
  | limit + 1 =>
    match c2LabelSearch R o ov e limit with
    | .found atts f r => .found atts f r
    | .exhausted atts =>
      let r := c2LabelSurvey R o ov e (limit + 1)
      if r.isComplete = true then .found (atts ++ [⟨limit + 1, r⟩]) (limit + 1) r
      else .exhausted (atts ++ [⟨limit + 1, r⟩])

/-! ## Branch equations -/

/-- Branch equation, limit 0, completed trial: the search stops at trial fuel 0. -/
theorem c2LabelSearch_zero_of_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge)
    (h : (c2LabelSurvey R o ov e 0).isComplete = true) :
    c2LabelSearch R o ov e 0 = .found [⟨0, c2LabelSurvey R o ov e 0⟩] 0 (c2LabelSurvey R o ov e 0) := by
  show (if (c2LabelSurvey R o ov e 0).isComplete = true then
      C2SearchResult.found [⟨0, c2LabelSurvey R o ov e 0⟩] 0 (c2LabelSurvey R o ov e 0)
    else C2SearchResult.exhausted [⟨0, c2LabelSurvey R o ov e 0⟩]) = _
  exact ite_eq_left h

/-- Branch equation, limit 0, incomplete trial: the search is exhausted after its one attempt. -/
theorem c2LabelSearch_zero_of_incomplete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge)
    (h : (c2LabelSurvey R o ov e 0).isComplete = false) :
    c2LabelSearch R o ov e 0 = .exhausted [⟨0, c2LabelSurvey R o ov e 0⟩] := by
  show (if (c2LabelSurvey R o ov e 0).isComplete = true then
      C2SearchResult.found [⟨0, c2LabelSurvey R o ov e 0⟩] 0 (c2LabelSurvey R o ov e 0)
    else C2SearchResult.exhausted [⟨0, c2LabelSurvey R o ov e 0⟩]) = _
  exact ite_eq_right (fun h' => Bool.false_ne_true (h.symm.trans h'))

/-- **Branch equation, after completion**: a completed search is returned unchanged by the next limit (no further
trial is evaluated). -/
theorem c2LabelSearch_succ_of_found (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) :
    c2LabelSearch R o ov e (limit + 1) = .found atts f r := by
  show (match c2LabelSearch R o ov e limit with
    | .found atts f r => C2SearchResult.found atts f r
    | .exhausted atts =>
      let r := c2LabelSurvey R o ov e (limit + 1)
      if r.isComplete = true then C2SearchResult.found (atts ++ [(⟨limit + 1, r⟩ : C2SearchAttempt)]) (limit + 1) r
      else C2SearchResult.exhausted (atts ++ [(⟨limit + 1, r⟩ : C2SearchAttempt)])) = _
  rw [h]

/-- Branch equation, after exhaustion, completed next trial: the search stops at trial fuel `limit + 1`, with the
stopping attempt appended. -/
theorem c2LabelSearch_succ_of_exhausted_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (h : c2LabelSearch R o ov e limit = .exhausted atts)
    (hc : (c2LabelSurvey R o ov e (limit + 1)).isComplete = true) :
    c2LabelSearch R o ov e (limit + 1) =
      .found (atts ++ [⟨limit + 1, c2LabelSurvey R o ov e (limit + 1)⟩]) (limit + 1)
        (c2LabelSurvey R o ov e (limit + 1)) := by
  show (match c2LabelSearch R o ov e limit with
    | .found atts f r => C2SearchResult.found atts f r
    | .exhausted atts =>
      let r := c2LabelSurvey R o ov e (limit + 1)
      if r.isComplete = true then C2SearchResult.found (atts ++ [(⟨limit + 1, r⟩ : C2SearchAttempt)]) (limit + 1) r
      else C2SearchResult.exhausted (atts ++ [(⟨limit + 1, r⟩ : C2SearchAttempt)])) = _
  rw [h]
  exact ite_eq_left hc

/-- Branch equation, after exhaustion, incomplete next trial: the search stays exhausted, with the attempt
appended. -/
theorem c2LabelSearch_succ_of_exhausted_incomplete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (h : c2LabelSearch R o ov e limit = .exhausted atts)
    (hc : (c2LabelSurvey R o ov e (limit + 1)).isComplete = false) :
    c2LabelSearch R o ov e (limit + 1) = .exhausted (atts ++ [⟨limit + 1, c2LabelSurvey R o ov e (limit + 1)⟩]) := by
  show (match c2LabelSearch R o ov e limit with
    | .found atts f r => C2SearchResult.found atts f r
    | .exhausted atts =>
      let r := c2LabelSurvey R o ov e (limit + 1)
      if r.isComplete = true then C2SearchResult.found (atts ++ [(⟨limit + 1, r⟩ : C2SearchAttempt)]) (limit + 1) r
      else C2SearchResult.exhausted (atts ++ [(⟨limit + 1, r⟩ : C2SearchAttempt)])) = _
  rw [h]
  exact ite_eq_right (fun h' => Bool.false_ne_true (hc.symm.trans h'))

/-! ## The closed form -/

/-- **The closed form of the search**: either no trial in `0, 1, …, limit` completed and the search is exhausted
with the attempts at the trial fuels `0, 1, …, limit`, or the search is found at the least completed trial fuel
`f ≤ limit` with the attempts at the trial fuels `0, 1, …, f` and the captured readout at f. -/
theorem c2LabelSearch_closed_form (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    ((∀ k, k ≤ limit → (c2LabelSurvey R o ov e k).isComplete = false) ∧
      c2LabelSearch R o ov e limit =
        .exhausted ((List.range (limit + 1)).map (fun k => ⟨k, c2LabelSurvey R o ov e k⟩))) ∨
    (∃ f, f ≤ limit ∧ (c2LabelSurvey R o ov e f).isComplete = true ∧
      (∀ k, k < f → (c2LabelSurvey R o ov e k).isComplete = false) ∧
      c2LabelSearch R o ov e limit =
        .found ((List.range (f + 1)).map (fun k => ⟨k, c2LabelSurvey R o ov e k⟩)) f (c2LabelSurvey R o ov e f)) := by
  induction limit with
  | zero =>
    cases hc : (c2LabelSurvey R o ov e 0).isComplete with
    | true =>
      exact Or.inr ⟨0, Nat.le_refl 0, hc, fun k hk => absurd hk (Nat.not_lt_zero k),
        c2LabelSearch_zero_of_complete R o ov e hc⟩
    | false =>
      refine Or.inl ⟨fun k hk => ?_, c2LabelSearch_zero_of_incomplete R o ov e hc⟩
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      exact hc
  | succ limit ih =>
    rcases ih with ⟨hall, hex⟩ | ⟨f, hf, hc, hleast, hfound⟩
    · cases hc : (c2LabelSurvey R o ov e (limit + 1)).isComplete with
      | true =>
        refine Or.inr ⟨limit + 1, Nat.le_refl _, hc, fun k hk => hall k (Nat.le_of_lt_succ hk), ?_⟩
        rw [c2LabelSearch_succ_of_exhausted_complete R o ov e limit _ hex hc, List.range_succ (n := limit + 1),
          List.map_append]
        rfl
      | false =>
        refine Or.inl ⟨fun k hk => ?_, ?_⟩
        · rcases Nat.lt_or_eq_of_le hk with hlt | heq
          · exact hall k (Nat.le_of_lt_succ hlt)
          · rw [heq]
            exact hc
        · rw [c2LabelSearch_succ_of_exhausted_incomplete R o ov e limit _ hex hc,
            List.range_succ (n := limit + 1), List.map_append]
          rfl
    · exact Or.inr ⟨f, Nat.le_succ_of_le hf, hc, hleast, c2LabelSearch_succ_of_found R o ov e limit _ f _ hfound⟩

/-! ## Positional provenance and the inclusive bound -/

/-- **The zero-limit case**: exactly one attempt, at trial fuel 0. -/
theorem c2LabelSearch_zero_attempts (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) :
    (c2LabelSearch R o ov e 0).attempts = [⟨0, c2LabelSurvey R o ov e 0⟩] := by
  cases hc : (c2LabelSurvey R o ov e 0).isComplete with
  | true => exact congrArg C2SearchResult.attempts (c2LabelSearch_zero_of_complete R o ov e hc)
  | false => exact congrArg C2SearchResult.attempts (c2LabelSearch_zero_of_incomplete R o ov e hc)

/-- **Positions are trial fuels**: the attempts are the reviewed readouts at the trial fuels `0, 1, …`, in order. -/
theorem c2LabelSearch_attempts_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e limit).attempts =
      (List.range (c2LabelSearch R o ov e limit).attempts.length).map (fun k => ⟨k, c2LabelSurvey R o ov e k⟩) := by
  rcases c2LabelSearch_closed_form R o ov e limit with ⟨_, hex⟩ | ⟨f, _, _, _, hfd⟩
  · rw [hex, C2SearchResult.attempts_exhausted, List.length_map, List.length_range]
  · rw [hfd, C2SearchResult.attempts_found, List.length_map, List.length_range]

/-- **Every recorded attempt is the reviewed readout at its recorded trial fuel.** -/
theorem c2LabelSearch_attempts_provenance (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    ∀ a ∈ (c2LabelSearch R o ov e limit).attempts, a.readout = c2LabelSurvey R o ov e a.fuel := by
  intro a ha
  rw [c2LabelSearch_attempts_eq R o ov e limit] at ha
  obtain ⟨k, _, hk⟩ := List.mem_map.mp ha
  subst hk
  rfl

/-- **The k-th attempt is at trial fuel k.** -/
theorem c2LabelSearch_attempts_fuel (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit k : Nat)
    (h : k < (c2LabelSearch R o ov e limit).attempts.length) :
    ((c2LabelSearch R o ov e limit).attempts[k]'h).fuel = k := by
  rw [List.getElem_of_eq (c2LabelSearch_attempts_eq R o ov e limit) h, List.getElem_map, List.getElem_range]

/-- **At most `limit + 1` attempts** (the inclusive convention). -/
theorem c2LabelSearch_attempts_length_le (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e limit).attempts.length ≤ limit + 1 := by
  rcases c2LabelSearch_closed_form R o ov e limit with ⟨_, hex⟩ | ⟨f, hf, _, _, hfd⟩
  · have hlen : (c2LabelSearch R o ov e limit).attempts.length = limit + 1 := by
      rw [hex, C2SearchResult.attempts_exhausted, List.length_map, List.length_range]
    omega
  · have hlen : (c2LabelSearch R o ov e limit).attempts.length = f + 1 := by
      rw [hfd, C2SearchResult.attempts_found, List.length_map, List.length_range]
    omega

/-- **The executed attempts at the next limit extend the attempts at this limit**: unchanged after completion, or with
the next trial appended after exhaustion. -/
theorem c2LabelSearch_attempts_succ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e (limit + 1)).attempts = (c2LabelSearch R o ov e limit).attempts ∨
      (c2LabelSearch R o ov e (limit + 1)).attempts =
        (c2LabelSearch R o ov e limit).attempts ++ [⟨limit + 1, c2LabelSurvey R o ov e (limit + 1)⟩] := by
  cases hs : c2LabelSearch R o ov e limit with
  | found atts f r =>
    exact Or.inl (congrArg C2SearchResult.attempts (c2LabelSearch_succ_of_found R o ov e limit atts f r hs))
  | exhausted atts =>
    refine Or.inr ?_
    cases hc : (c2LabelSurvey R o ov e (limit + 1)).isComplete with
    | true =>
      exact congrArg C2SearchResult.attempts (c2LabelSearch_succ_of_exhausted_complete R o ov e limit atts hs hc)
    | false =>
      exact congrArg C2SearchResult.attempts (c2LabelSearch_succ_of_exhausted_incomplete R o ov e limit atts hs hc)

/-! ## First-completion stopping, exhaustion, existence, monotonicity -/

/-- **The found characterisation**: the search is found with attempts `atts`, trial fuel f and readout r exactly when
f lies in the searched range, the trial at f is complete, no earlier trial is complete (f is the LEAST completed
trial fuel), r is the reviewed readout at f, and `atts` are the attempts at the trial fuels `0, 1, …, f`. -/
theorem c2LabelSearch_found_iff (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout) :
    c2LabelSearch R o ov e limit = .found atts f r ↔
      f ≤ limit ∧ (c2LabelSurvey R o ov e f).isComplete = true ∧
        (∀ k, k < f → (c2LabelSurvey R o ov e k).isComplete = false) ∧ r = c2LabelSurvey R o ov e f ∧
        atts = (List.range (f + 1)).map (fun k => ⟨k, c2LabelSurvey R o ov e k⟩) := by
  constructor
  · intro h
    rcases c2LabelSearch_closed_form R o ov e limit with ⟨_, hex⟩ | ⟨f', hf', hc', hl', hfd⟩
    · rw [hex] at h
      exact C2SearchResult.noConfusion h
    · rw [hfd] at h
      injection h with h1 h2 h3
      subst h2
      exact ⟨hf', hc', hl', h3.symm, h1.symm⟩
  · rintro ⟨hf, hc, hl, rfl, rfl⟩
    rcases c2LabelSearch_closed_form R o ov e limit with ⟨hall, _⟩ | ⟨f', _, hc', hl', hfd⟩
    · exact absurd ((hall f hf).symm.trans hc) Bool.false_ne_true
    · have hff : f' = f := by
        rcases Nat.lt_trichotomy f' f with hlt | heq | hgt
        · exact absurd ((hl f' hlt).symm.trans hc') Bool.false_ne_true
        · exact heq
        · exact absurd ((hl' f hgt).symm.trans hc) Bool.false_ne_true
      subst hff
      exact hfd

/-- The discovered trial fuel lies in the searched range. -/
theorem c2LabelSearch_found_le (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) : f ≤ limit :=
  ((c2LabelSearch_found_iff R o ov e limit atts f r).mp h).1

/-- The trial at the discovered fuel is complete (by the Boolean completion test). -/
theorem c2LabelSearch_found_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) : (c2LabelSurvey R o ov e f).isComplete = true :=
  ((c2LabelSearch_found_iff R o ov e limit atts f r).mp h).2.1

/-- The captured result is the reviewed readout at the discovered trial fuel. -/
theorem c2LabelSearch_found_readout (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) : r = c2LabelSurvey R o ov e f :=
  ((c2LabelSearch_found_iff R o ov e limit atts f r).mp h).2.2.2.1

/-- **Completion occurs at the least completed trial within the searched range.** -/
theorem c2LabelSearch_found_least (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) :
    ∀ k, k < f → (c2LabelSurvey R o ov e k).isComplete = false :=
  ((c2LabelSearch_found_iff R o ov e limit atts f r).mp h).2.2.1

/-- The attempts of a completed search are those at the trial fuels `0, 1, …, f`, the stopping attempt included. -/
theorem c2LabelSearch_found_attempts (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) :
    atts.length = f + 1 ∧ atts = (List.range (f + 1)).map (fun k => ⟨k, c2LabelSurvey R o ov e k⟩) := by
  have hatts := ((c2LabelSearch_found_iff R o ov e limit atts f r).mp h).2.2.2.2
  refine ⟨?_, hatts⟩
  rw [hatts, List.length_map, List.length_range]

/-- **Exhaustion means that no trial in the searched range completed.** -/
theorem c2LabelSearch_exhausted_iff (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (∃ atts, c2LabelSearch R o ov e limit = .exhausted atts) ↔
      ∀ k, k ≤ limit → (c2LabelSurvey R o ov e k).isComplete = false := by
  constructor
  · rintro ⟨atts, h⟩
    rcases c2LabelSearch_closed_form R o ov e limit with ⟨hall, _⟩ | ⟨f, _, _, _, hfd⟩
    · exact hall
    · rw [hfd] at h
      exact C2SearchResult.noConfusion h
  · intro hall
    rcases c2LabelSearch_closed_form R o ov e limit with ⟨_, hex⟩ | ⟨f, hf, hc, _, _⟩
    · exact ⟨_, hex⟩
    · exact absurd ((hall f hf).symm.trans hc) Bool.false_ne_true

/-- The attempts of an exhausted search are those at every trial fuel `0, 1, …, limit`. -/
theorem c2LabelSearch_exhausted_attempts (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (h : c2LabelSearch R o ov e limit = .exhausted atts) :
    atts.length = limit + 1 ∧ atts = (List.range (limit + 1)).map (fun k => ⟨k, c2LabelSurvey R o ov e k⟩) := by
  rcases c2LabelSearch_closed_form R o ov e limit with ⟨_, hex⟩ | ⟨f, _, _, _, hfd⟩
  · rw [hex] at h
    injection h with h1
    subst h1
    refine ⟨?_, rfl⟩
    rw [List.length_map, List.length_range]
  · rw [hfd] at h
    exact C2SearchResult.noConfusion h

/-- **If a completed trial exists within the range, the search completes**, at a trial fuel no larger. -/
theorem c2LabelSearch_found_of_complete (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit k : Nat) (hk : k ≤ limit)
    (hc : (c2LabelSurvey R o ov e k).isComplete = true) :
    ∃ atts f r, c2LabelSearch R o ov e limit = .found atts f r ∧ f ≤ k := by
  rcases c2LabelSearch_closed_form R o ov e limit with ⟨hall, _⟩ | ⟨f, _, _, hl, hfd⟩
  · exact absurd ((hall k hk).symm.trans hc) Bool.false_ne_true
  · refine ⟨_, f, _, hfd, ?_⟩
    rcases Nat.lt_or_ge k f with hlt | hge
    · exact absurd ((hl k hlt).symm.trans hc) Bool.false_ne_true
    · exact hge

/-- Completion of the search, as the existence of a completed trial within the range. -/
theorem c2LabelSearch_isFound_iff (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat) :
    (c2LabelSearch R o ov e limit).isFound = true ↔ ∃ k, k ≤ limit ∧ (c2LabelSurvey R o ov e k).isComplete = true := by
  rcases c2LabelSearch_closed_form R o ov e limit with ⟨hall, hex⟩ | ⟨f, hf, hc, _, hfd⟩
  · rw [hex]
    constructor
    · intro h
      exact absurd h Bool.false_ne_true
    · rintro ⟨k, hk, hck⟩
      exact absurd ((hall k hk).symm.trans hck) Bool.false_ne_true
  · rw [hfd]
    exact ⟨fun _ => ⟨f, hf, hc⟩, fun _ => rfl⟩

/-- The Boolean completion test of a search result and its propositional form agree. -/
theorem C2SearchResult.isFound_iff (s : C2SearchResult) : s.isFound = true ↔ s.IsFound := by
  cases s with
  | exhausted _ => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => False.elim h⟩
  | found _ _ _ => exact ⟨fun _ => trivial, fun _ => rfl⟩

/-- **A larger limit after completion preserves the stopping fuel, the captured result and the entire executed
attempt list** (each further limit returns the completed result unchanged, `c2LabelSearch_succ_of_found`). -/
theorem c2LabelSearch_found_mono (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (limit : Nat)
    (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout)
    (h : c2LabelSearch R o ov e limit = .found atts f r) (limit' : Nat) (hle : limit ≤ limit') :
    c2LabelSearch R o ov e limit' = .found atts f r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact h
  | succ d ih =>
    exact c2LabelSearch_succ_of_found R o ov e (limit + d) atts f r (ih (Nat.le_add_right limit d))

end TurmiteLean.Parity
