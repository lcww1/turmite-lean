import TurmiteLean.Parity.C2Coverage

/-!
# C2 labels, part 1: the finite label readout of a captured population

Item 2 and the accounting and determinism half of item 5 of the m6-c2-labels commission.

**The raw bit (item 2).** `parityOfBit` converts a decoded crossing bit to `Parity` explicitly: `false` to 0 and
`true` to 1. No complement, no node-(7) or node-(11) decision formula and no origin-label adjustment is applied.

**The receipt label.** `C2Receipt.label r e` reads the ORIGINAL candidate snapshot retained in the receipt (its finite
replay state `r.candidate.2`) through the reviewed decoder `blankReplayParity` at the half-edge e, and converts the
bit with `parityOfBit`. It reads nothing else: neither the captured time nor the comparison evidence, neither the
record nor an oracle; it replays nothing and rebuilds no geometry.

**Positional provenance.** `c2AcceptedLabels e i rs` lists one (position, label) pair per ACCEPTED receipt, in the
receipt order, counting positions from i; a receipt that is not accepted contributes nothing and its position is
consumed. No index is looked up, so no default is ever supplied for an invalid index: the bound of every position is
derived from the receipt list (`mem_c2AcceptedLabels`). Receipts are never deduplicated, filtered or reordered. The
positions of the contributions are exactly the reviewed accepted positions (`c2Contributions_positions`).

**The canonical label set.** `c2LabelSet cs` is the fixed-order list of the label values present among the
contributions, drawn from `[0, 1]`: labels are deduplicated, receipts are not. Its only possible values are `[]`,
`[0]`, `[1]` and `[0, 1]` (`c2LabelSet_cases`); it has no duplicate and at most two entries. No definition selects
one label from `[0, 1]`.

**The readout and its gate.** `C2LabelReadout` has two constructors. `incomplete p` retains the whole captured
population (its transcript and its read account are projections of it) and carries NO label list, so an incomplete
population is never presented as an empty or a complete label set. `complete p cs ls` retains the population, the
tagged contributions and the canonical labels. `c2LabelReadout p e` is complete exactly when the reviewed readiness
`p.ready` holds (a completed observation and every comparison definitive). Completed-empty, completed-singleton and
completed-two-label results are distinct values (`c2LabelSet_cases`).

**The public composition (M1-dependent).** `c2LabelSurvey R o ov e fuel` invokes the reviewed `c2Survey` ONCE, on the
record, the two original restricted oracles and one public fuel, and reads its captured result at e. The readout adds
no external question and no stored-record read: its transcript and its comparison-read account are exactly those of
its captured population (`c2LabelReadout_transcript`, `c2LabelReadout_reads`, `c2LabelSurvey_transcript`,
`c2LabelSurvey_reads`). For fixed R and e, agreement on the first execution's external transcript gives the same
complete readout, through the reviewed whole-population theorem `c2Survey_det` and with no intermediate equality
assumed (`c2LabelSurvey_det`, `c2LabelSurvey_det_chain`).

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

/-! ## The raw bit conversion -/

/-- **The explicit raw bit conversion**: a decoded crossing bit as a `Parity`, `false` to the value 0 and `true` to
the value 1 (no complement, no decision formula, no origin-label adjustment). The two values are written as explicit
`Fin 2` elements: the numerals `(0 : Fin 2)` and `(1 : Fin 2)` would add `propext` through their instance proof, and
`parityOfBit_false`, `parityOfBit_true` state the equalities with the numerals. -/
def parityOfBit : Bool → Parity
  | false => ⟨0, Nat.zero_lt_succ 1⟩
  | true => ⟨1, Nat.lt_succ_self 1⟩

theorem parityOfBit_false : parityOfBit false = 0 :=
  rfl

theorem parityOfBit_true : parityOfBit true = 1 :=
  rfl

/-- The value of the converted bit is the bit's own `toNat`. -/
theorem parityOfBit_val (b : Bool) : (parityOfBit b).val = b.toNat := by
  cases b <;> rfl

/-- **The bridge** from the reviewed `toNat`/`val` correspondence to an equality of parities. -/
theorem parityOfBit_eq_of_val (b : Bool) (v : Parity) (h : b.toNat = v.val) : parityOfBit b = v :=
  Fin.ext ((parityOfBit_val b).trans h)

/-- A parity is 0 or 1. -/
theorem parity_eq_zero_or_one (v : Parity) : v = 0 ∨ v = 1 := by
  rcases v with ⟨_ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h (by omega)

/-! ## The receipt label -/

/-- **The label of a receipt at a half-edge**: the crossing bit of the ORIGINAL candidate snapshot retained in the
receipt (its finite replay state), read through the reviewed decoder `blankReplayParity` and converted by
`parityOfBit`. Nothing else is read. -/
def C2Receipt.label {D : List Cell} (r : C2Receipt D) (e : LatticeHalfEdge) : Parity :=
  parityOfBit (blankReplayParity r.candidate.2 e)

theorem C2Receipt.label_eq {D : List Cell} (r : C2Receipt D) (e : LatticeHalfEdge) :
    r.label e = parityOfBit (blankReplayParity r.candidate.2 e) :=
  rfl

/-! ## The tagged contributions (positional provenance) -/

/-- **The tagged contributions**: one (position, label) pair per ACCEPTED receipt, in the receipt order, positions
counted from `i`; a receipt that is not accepted contributes nothing and its position is consumed. No index is
looked up and nothing is deduplicated. -/
def c2AcceptedLabels {D : List Cell} (e : LatticeHalfEdge) : Nat → List (C2Receipt D) → List (Nat × Parity)
  | _, [] => []
  | i, r :: rest => (if r.outcome.isAcceptedB then [(i, r.label e)] else []) ++ c2AcceptedLabels e (i + 1) rest

theorem c2AcceptedLabels_nil {D : List Cell} (e : LatticeHalfEdge) (i : Nat) :
    c2AcceptedLabels (D := D) e i [] = [] :=
  rfl

theorem c2AcceptedLabels_cons {D : List Cell} (e : LatticeHalfEdge) (i : Nat) (r : C2Receipt D)
    (rest : List (C2Receipt D)) :
    c2AcceptedLabels e i (r :: rest) =
      (if r.outcome.isAcceptedB then [(i, r.label e)] else []) ++ c2AcceptedLabels e (i + 1) rest :=
  rfl

/-- **Provenance, exactly**: a pair (n, v) is a contribution iff n is the position (offset by `i`) of an accepted
receipt whose label at e is v; the bound of the position is derived from the receipt list. -/
theorem mem_c2AcceptedLabels {D : List Cell} (e : LatticeHalfEdge) (i : Nat) (rs : List (C2Receipt D)) (n : Nat)
    (v : Parity) :
    (n, v) ∈ c2AcceptedLabels e i rs ↔
      ∃ m, ∃ h : m < rs.length, n = i + m ∧ (rs[m]'h).outcome.IsAccepted ∧ v = (rs[m]'h).label e := by
  induction rs generalizing i with
  | nil =>
    constructor
    · intro h
      exact absurd h List.not_mem_nil
    · rintro ⟨_, h, _⟩
      exact absurd h (Nat.not_lt_zero _)
  | cons r rest ih =>
    rw [c2AcceptedLabels_cons, List.mem_append, ih (i + 1)]
    have hhead : (n, v) ∈ (if r.outcome.isAcceptedB = true then [(i, r.label e)] else []) ↔
        n = i ∧ r.outcome.IsAccepted ∧ v = r.label e := by
      by_cases ha : r.outcome.isAcceptedB = true
      · rw [ite_eq_left ha, List.mem_singleton]
        constructor
        · intro hp
          exact ⟨congrArg Prod.fst hp, (C2Outcome.isAcceptedB_iff r.outcome).mp ha, congrArg Prod.snd hp⟩
        · rintro ⟨h1, _, h3⟩
          rw [h1, h3]
      · rw [ite_eq_right ha]
        exact ⟨fun h => absurd h List.not_mem_nil,
          fun h => absurd ((C2Outcome.isAcceptedB_iff r.outcome).mpr h.2.1) ha⟩
    rw [hhead]
    constructor
    · rintro (⟨e1, ha, hv⟩ | ⟨m, hm, e1, ha, hv⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by omega, ha, hv⟩
      · exact ⟨m + 1, Nat.succ_lt_succ hm, by omega, ha, hv⟩
    · rintro ⟨m, hm, e1, ha, hv⟩
      cases m with
      | zero => exact Or.inl ⟨by omega, ha, hv⟩
      | succ m => exact Or.inr ⟨m, Nat.lt_of_succ_lt_succ hm, by omega, ha, hv⟩

/-- **The provenance positions are the reviewed accepted positions** of the receipts' outcomes. -/
theorem c2AcceptedLabels_map_fst {D : List Cell} (e : LatticeHalfEdge) (i : Nat) (rs : List (C2Receipt D)) :
    (c2AcceptedLabels e i rs).map Prod.fst = c2AcceptedPositions i (rs.map C2Receipt.outcome) := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rest ih =>
    rw [c2AcceptedLabels_cons, List.map_append, ih (i + 1), List.map_cons, c2AcceptedPositions_cons]
    cases r.outcome.isAcceptedB <;> rfl

/-- At most one contribution per receipt. -/
theorem c2AcceptedLabels_length_le {D : List Cell} (e : LatticeHalfEdge) (i : Nat) (rs : List (C2Receipt D)) :
    (c2AcceptedLabels e i rs).length ≤ rs.length := by
  induction rs generalizing i with
  | nil => exact Nat.le_refl 0
  | cons r rest ih =>
    rw [c2AcceptedLabels_cons, List.length_append, List.length_cons]
    have h1 : (if r.outcome.isAcceptedB = true then [(i, r.label e)] else []).length ≤ 1 := by
      cases r.outcome.isAcceptedB
      · exact Nat.zero_le 1
      · exact Nat.le_refl 1
    have h2 := ih (i + 1)
    omega

/-! ## The canonical label set -/

/-- **The canonical label set**: the label values present among the contributions, in the fixed order of `[0, 1]`
(labels deduplicated, receipts not). The two tests are the decidable equality of `Fin 2`; the two values are the
explicit `Fin 2` elements 0 and 1 (`c2LabelSet_spec` states the set with the numerals). -/
def c2LabelSet (cs : List (Nat × Parity)) : List Parity :=
  (if cs.any (fun q => decide (q.2 = ⟨0, Nat.zero_lt_succ 1⟩)) then [(⟨0, Nat.zero_lt_succ 1⟩ : Parity)] else []) ++
    (if cs.any (fun q => decide (q.2 = ⟨1, Nat.lt_succ_self 1⟩)) then [(⟨1, Nat.lt_succ_self 1⟩ : Parity)] else [])

/-- The definition of the canonical label set, as an equation with the numerals 0 and 1 (definitionally equal). -/
theorem c2LabelSet_spec (cs : List (Nat × Parity)) :
    c2LabelSet cs = (if cs.any (fun q => decide (q.2 = 0)) = true then [(0 : Parity)] else []) ++
      (if cs.any (fun q => decide (q.2 = 1)) = true then [(1 : Parity)] else []) :=
  rfl

/-- Membership in a one-element conditional list. -/
theorem c2LabelSet_mem_ite (c : Bool) (x y : Parity) :
    x ∈ (if c = true then [y] else []) ↔ c = true ∧ x = y := by
  by_cases h : c = true
  · rw [ite_eq_left h, List.mem_singleton]
    exact ⟨fun hx => ⟨h, hx⟩, fun hx => hx.2⟩
  · rw [ite_eq_right h]
    exact ⟨fun hx => absurd hx List.not_mem_nil, fun hx => absurd hx.1 h⟩

/-- The presence test of a label value among the contributions. -/
theorem c2LabelSet_any_iff (cs : List (Nat × Parity)) (v : Parity) :
    cs.any (fun q => decide (q.2 = v)) = true ↔ ∃ n, (n, v) ∈ cs := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨n, w⟩, hmem, hd⟩
    have hw : w = v := of_decide_eq_true hd
    rw [hw] at hmem
    exact ⟨n, hmem⟩
  · rintro ⟨n, hmem⟩
    exact ⟨(n, v), hmem, decide_eq_true rfl⟩

/-- **Membership in the canonical label set**: v is present iff some contribution carries the label v. -/
theorem mem_c2LabelSet (cs : List (Nat × Parity)) (v : Parity) : v ∈ c2LabelSet cs ↔ ∃ n, (n, v) ∈ cs := by
  rw [c2LabelSet_spec, List.mem_append, c2LabelSet_mem_ite, c2LabelSet_mem_ite]
  rcases parity_eq_zero_or_one v with rfl | rfl
  · constructor
    · rintro (⟨h, _⟩ | ⟨_, h10⟩)
      · exact (c2LabelSet_any_iff cs 0).mp h
      · exact absurd h10 (by decide)
    · intro hex
      exact Or.inl ⟨(c2LabelSet_any_iff cs 0).mpr hex, rfl⟩
  · constructor
    · rintro (⟨_, h01⟩ | ⟨h, _⟩)
      · exact absurd h01 (by decide)
      · exact (c2LabelSet_any_iff cs 1).mp h
    · intro hex
      exact Or.inr ⟨(c2LabelSet_any_iff cs 1).mpr hex, rfl⟩

/-- **The four possible values**: completed-empty, the two singletons and the two-label result. -/
theorem c2LabelSet_cases (cs : List (Nat × Parity)) :
    c2LabelSet cs = [] ∨ c2LabelSet cs = [0] ∨ c2LabelSet cs = [1] ∨ c2LabelSet cs = [0, 1] := by
  rw [c2LabelSet_spec]
  by_cases h0 : cs.any (fun q => decide (q.2 = 0)) = true
  · by_cases h1 : cs.any (fun q => decide (q.2 = 1)) = true
    · rw [ite_eq_left h0, ite_eq_left h1]
      exact Or.inr (Or.inr (Or.inr rfl))
    · rw [ite_eq_left h0, ite_eq_right h1]
      exact Or.inr (Or.inl rfl)
  · by_cases h1 : cs.any (fun q => decide (q.2 = 1)) = true
    · rw [ite_eq_right h0, ite_eq_left h1]
      exact Or.inr (Or.inr (Or.inl rfl))
    · rw [ite_eq_right h0, ite_eq_right h1]
      exact Or.inl rfl

/-- At most two labels. -/
theorem c2LabelSet_length_le (cs : List (Nat × Parity)) : (c2LabelSet cs).length ≤ 2 := by
  rcases c2LabelSet_cases cs with h | h | h | h <;> rw [h] <;> decide

/-- No duplicate label. -/
theorem c2LabelSet_nodup (cs : List (Nat × Parity)) : (c2LabelSet cs).Nodup := by
  rcases c2LabelSet_cases cs with h | h | h | h <;> rw [h]
  · exact List.nodup_nil
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · exact List.nodup_cons.mpr ⟨fun hm => absurd (List.mem_singleton.mp hm) (by decide),
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩

/-- The completed-empty result: no contribution at all. -/
theorem c2LabelSet_eq_nil_iff (cs : List (Nat × Parity)) : c2LabelSet cs = [] ↔ ∀ n v, (n, v) ∉ cs := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h n v hmem
    exact h v ((mem_c2LabelSet cs v).mpr ⟨n, hmem⟩)
  · intro h v hv
    obtain ⟨n, hn⟩ := (mem_c2LabelSet cs v).mp hv
    exact h n v hn

/-- **The completed singleton**: some contribution carries v and every contribution carries v. -/
theorem c2LabelSet_eq_singleton_iff (cs : List (Nat × Parity)) (v : Parity) :
    c2LabelSet cs = [v] ↔ (∃ n, (n, v) ∈ cs) ∧ ∀ n w, (n, w) ∈ cs → w = v := by
  constructor
  · intro h
    refine ⟨(mem_c2LabelSet cs v).mp (by rw [h]; exact List.mem_singleton_self v), fun n w hw => ?_⟩
    have hw' : w ∈ c2LabelSet cs := (mem_c2LabelSet cs w).mpr ⟨n, hw⟩
    rw [h] at hw'
    exact List.mem_singleton.mp hw'
  · rintro ⟨hex, huniq⟩
    have hv : v ∈ c2LabelSet cs := (mem_c2LabelSet cs v).mpr hex
    rcases c2LabelSet_cases cs with h | h | h | h
    · rw [h] at hv
      exact absurd hv List.not_mem_nil
    · rw [h] at hv ⊢
      rw [List.mem_singleton.mp hv]
    · rw [h] at hv ⊢
      rw [List.mem_singleton.mp hv]
    · have h0 : (0 : Parity) ∈ c2LabelSet cs := by
        rw [h]
        exact List.mem_cons_self
      have h1 : (1 : Parity) ∈ c2LabelSet cs := by
        rw [h]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨n0, hn0⟩ := (mem_c2LabelSet cs 0).mp h0
      obtain ⟨n1, hn1⟩ := (mem_c2LabelSet cs 1).mp h1
      exact absurd ((huniq n0 0 hn0).trans (huniq n1 1 hn1).symm) (by decide)

/-- **The completed two-label result**: both labels are carried by contributions. -/
theorem c2LabelSet_eq_pair_iff (cs : List (Nat × Parity)) :
    c2LabelSet cs = [0, 1] ↔ (∃ n, (n, 0) ∈ cs) ∧ ∃ n, (n, 1) ∈ cs := by
  constructor
  · intro h
    refine ⟨(mem_c2LabelSet cs 0).mp ?_, (mem_c2LabelSet cs 1).mp ?_⟩
    · rw [h]
      exact List.mem_cons_self
    · rw [h]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  · rintro ⟨h0, h1⟩
    rw [c2LabelSet_spec, ite_eq_left ((c2LabelSet_any_iff cs 0).mpr h0), ite_eq_left ((c2LabelSet_any_iff cs 1).mpr h1)]
    rfl

/-! ## The readout -/

/-- **The label readout of a captured population.** `incomplete p`: the population is not ready; the whole captured
population is retained (hence its transcript and its read account) and NO label list is carried, so the result is
never an empty or a complete label set. `complete p cs ls`: the population is ready; it is retained with the tagged
contributions `cs` (provenance) and the canonical labels `ls`. -/
inductive C2LabelReadout where
  | incomplete (p : C2Population)
  | complete (p : C2Population) (cs : List (Nat × Parity)) (ls : List Parity)

/-- The captured population, retained in both cases. -/
def C2LabelReadout.population : C2LabelReadout → C2Population
  | .incomplete p => p
  | .complete p _ _ => p

/-- The external transcript: the captured population's own, projected. -/
def C2LabelReadout.transcript (r : C2LabelReadout) : List Query := r.population.transcript

/-- The comparison-read account: the captured population's own, projected. -/
def C2LabelReadout.reads (r : C2LabelReadout) : List (Nat × C2Read) := r.population.reads

/-- The summed read bound: the captured population's own, projected. -/
def C2LabelReadout.readBound (r : C2LabelReadout) : Nat := r.population.readBound

/-- Completeness, as a constructor test. -/
def C2LabelReadout.isComplete : C2LabelReadout → Bool
  | .incomplete _ => false
  | .complete _ _ _ => true

/-- Completeness, as a proposition. -/
def C2LabelReadout.IsComplete : C2LabelReadout → Prop
  | .incomplete _ => False
  | .complete _ _ _ => True

/-- The tagged contributions of a completed readout (none for an incomplete one). -/
def C2LabelReadout.contributions : C2LabelReadout → Option (List (Nat × Parity))
  | .incomplete _ => none
  | .complete _ cs _ => some cs

/-- **The labels of a completed readout**: `none` for an incomplete readout (never `some []`). -/
def C2LabelReadout.labels : C2LabelReadout → Option (List Parity)
  | .incomplete _ => none
  | .complete _ _ ls => some ls

/-- A label of a completed readout (an incomplete readout has none, and is not an empty label set). -/
def C2LabelReadout.HasLabel (r : C2LabelReadout) (v : Parity) : Prop :=
  match r with
  | .incomplete _ => False
  | .complete _ _ ls => v ∈ ls

/-- **The inner contributions of a population at e**: the tagged contributions of its receipt list (the
`observationIncomplete` arm is never reached through the readiness gate below). -/
def c2Contributions (p : C2Population) (e : LatticeHalfEdge) : List (Nat × Parity) :=
  match p with
  | .observationIncomplete _ => []
  | .assembled _ rs => c2AcceptedLabels e 0 rs

/-- **The inner readout**, gated on the reviewed readiness: complete exactly when the population is ready (a
completed observation and every comparison definitive), and otherwise the explicit incomplete result retaining the
captured population. -/
def c2LabelReadout (p : C2Population) (e : LatticeHalfEdge) : C2LabelReadout :=
  if p.ready = true then C2LabelReadout.complete p (c2Contributions p e) (c2LabelSet (c2Contributions p e))
  else C2LabelReadout.incomplete p

/-! ## The readout's equations and projections -/

theorem c2Contributions_of_exhausted (s : ExploreState) (e : LatticeHalfEdge) :
    c2Contributions (.observationIncomplete s) e = [] :=
  rfl

theorem c2Contributions_of_assembled (obs : Observation) (rs : List (C2Receipt obs.state.positives))
    (e : LatticeHalfEdge) : c2Contributions (.assembled obs rs) e = c2AcceptedLabels e 0 rs :=
  rfl

/-- The contributions of an assembled population, positionally. -/
theorem mem_c2Contributions (obs : Observation) (rs : List (C2Receipt obs.state.positives)) (e : LatticeHalfEdge)
    (n : Nat) (v : Parity) :
    (n, v) ∈ c2Contributions (.assembled obs rs) e ↔
      ∃ m, ∃ h : m < rs.length, n = m ∧ (rs[m]'h).outcome.IsAccepted ∧ v = (rs[m]'h).label e := by
  rw [c2Contributions_of_assembled, mem_c2AcceptedLabels]
  constructor
  · rintro ⟨m, h, hn, ha, hv⟩
    exact ⟨m, h, by omega, ha, hv⟩
  · rintro ⟨m, h, hn, ha, hv⟩
    exact ⟨m, h, by omega, ha, hv⟩

/-- **The provenance positions are the reviewed accepted positions.** -/
theorem c2Contributions_positions (p : C2Population) (e : LatticeHalfEdge) :
    (c2Contributions p e).map Prod.fst = p.acceptedPositions := by
  cases p with
  | observationIncomplete s => rfl
  | assembled obs rs => exact c2AcceptedLabels_map_fst e 0 rs

/-- A ready population gives the completed readout. -/
theorem c2LabelReadout_of_ready (p : C2Population) (e : LatticeHalfEdge) (h : p.ready = true) :
    c2LabelReadout p e = .complete p (c2Contributions p e) (c2LabelSet (c2Contributions p e)) :=
  ite_eq_left h

/-- **A population that is not ready gives the explicit incomplete readout**, retaining the population. -/
theorem c2LabelReadout_of_not_ready (p : C2Population) (e : LatticeHalfEdge) (h : p.ready = false) :
    c2LabelReadout p e = .incomplete p :=
  ite_eq_right (fun h' => Bool.false_ne_true (h.symm.trans h'))

/-- An exhausted observation gives the incomplete readout of its incomplete population. -/
theorem c2LabelReadout_of_exhausted (s : ExploreState) (e : LatticeHalfEdge) :
    c2LabelReadout (.observationIncomplete s) e = .incomplete (.observationIncomplete s) :=
  c2LabelReadout_of_not_ready _ e rfl

/-- **The captured population is retained** in both cases. -/
theorem c2LabelReadout_population (p : C2Population) (e : LatticeHalfEdge) : (c2LabelReadout p e).population = p := by
  cases h : p.ready with
  | true => exact (congrArg C2LabelReadout.population (c2LabelReadout_of_ready p e h)).trans rfl
  | false => exact (congrArg C2LabelReadout.population (c2LabelReadout_of_not_ready p e h)).trans rfl

/-- **No external question is added**: the readout's transcript is its population's. -/
theorem c2LabelReadout_transcript (p : C2Population) (e : LatticeHalfEdge) :
    (c2LabelReadout p e).transcript = p.transcript :=
  congrArg C2Population.transcript (c2LabelReadout_population p e)

/-- **No stored-record read is added**: the readout's comparison-read account is its population's. -/
theorem c2LabelReadout_reads (p : C2Population) (e : LatticeHalfEdge) : (c2LabelReadout p e).reads = p.reads :=
  congrArg C2Population.reads (c2LabelReadout_population p e)

theorem c2LabelReadout_readBound (p : C2Population) (e : LatticeHalfEdge) :
    (c2LabelReadout p e).readBound = p.readBound :=
  congrArg C2Population.readBound (c2LabelReadout_population p e)

/-- **The gate**: the readout is complete exactly when the population is ready. -/
theorem c2LabelReadout_isComplete_iff (p : C2Population) (e : LatticeHalfEdge) :
    (c2LabelReadout p e).IsComplete ↔ p.ready = true := by
  cases h : p.ready with
  | true =>
    rw [c2LabelReadout_of_ready p e h]
    exact ⟨fun _ => rfl, fun _ => trivial⟩
  | false =>
    rw [c2LabelReadout_of_not_ready p e h]
    exact ⟨fun hc => False.elim hc, fun hc => absurd hc Bool.false_ne_true⟩

theorem c2LabelReadout_labels_of_ready (p : C2Population) (e : LatticeHalfEdge) (h : p.ready = true) :
    (c2LabelReadout p e).labels = some (c2LabelSet (c2Contributions p e)) :=
  (congrArg C2LabelReadout.labels (c2LabelReadout_of_ready p e h)).trans rfl

/-- **Incomplete is not empty**: a population that is not ready gives NO label list (`none`, never `some []`). -/
theorem c2LabelReadout_labels_of_not_ready (p : C2Population) (e : LatticeHalfEdge) (h : p.ready = false) :
    (c2LabelReadout p e).labels = none :=
  (congrArg C2LabelReadout.labels (c2LabelReadout_of_not_ready p e h)).trans rfl

theorem c2LabelReadout_contributions_of_ready (p : C2Population) (e : LatticeHalfEdge) (h : p.ready = true) :
    (c2LabelReadout p e).contributions = some (c2Contributions p e) :=
  (congrArg C2LabelReadout.contributions (c2LabelReadout_of_ready p e h)).trans rfl

theorem c2LabelReadout_contributions_of_not_ready (p : C2Population) (e : LatticeHalfEdge) (h : p.ready = false) :
    (c2LabelReadout p e).contributions = none :=
  (congrArg C2LabelReadout.contributions (c2LabelReadout_of_not_ready p e h)).trans rfl

/-- **Readiness from a labelled result**: a label list is produced only by a ready population. -/
theorem c2LabelReadout_ready_of_labels (p : C2Population) (e : LatticeHalfEdge) (ls : List Parity)
    (h : (c2LabelReadout p e).labels = some ls) : p.ready = true := by
  cases hr : p.ready with
  | true => rfl
  | false =>
    rw [c2LabelReadout_labels_of_not_ready p e hr] at h
    exact absurd h.symm (Option.some_ne_none ls)

theorem c2LabelReadout_labels_some_iff (p : C2Population) (e : LatticeHalfEdge) (ls : List Parity) :
    (c2LabelReadout p e).labels = some ls ↔ p.ready = true ∧ ls = c2LabelSet (c2Contributions p e) := by
  constructor
  · intro h
    have hr := c2LabelReadout_ready_of_labels p e ls h
    rw [c2LabelReadout_labels_of_ready p e hr] at h
    exact ⟨hr, (Option.some.inj h).symm⟩
  · rintro ⟨hr, rfl⟩
    exact c2LabelReadout_labels_of_ready p e hr

/-- A label of a readout is a member of its (completed) label list. -/
theorem c2LabelReadout_hasLabel_iff (r : C2LabelReadout) (v : Parity) :
    r.HasLabel v ↔ ∃ ls, r.labels = some ls ∧ v ∈ ls := by
  cases r with
  | incomplete p =>
    constructor
    · intro h
      exact False.elim h
    · rintro ⟨ls, h, _⟩
      exact absurd h.symm (Option.some_ne_none ls)
  | complete p cs ls =>
    constructor
    · intro h
      exact ⟨ls, rfl, h⟩
    · rintro ⟨ls', h, hv⟩
      have e1 : ls = ls' := Option.some.inj h
      rw [e1]
      exact hv

/-! ## The public composition -/

/-- **The public composition**: the reviewed `c2Survey` is invoked ONCE, on the record, the two original restricted
oracles and one public fuel, and its captured result is read at the half-edge e. Operational inputs: the record, the
two oracles, e and one public fuel, and nothing else. -/
noncomputable def c2LabelSurvey (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) : C2LabelReadout :=
  c2LabelReadout (c2Survey R o ov fuel) e

theorem c2LabelSurvey_population (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) :
    (c2LabelSurvey R o ov e fuel).population = c2Survey R o ov fuel :=
  c2LabelReadout_population (c2Survey R o ov fuel) e

/-- **The public external transcript is exactly the one observer transcript.** -/
theorem c2LabelSurvey_transcript (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) :
    (c2LabelSurvey R o ov e fuel).transcript = (observation R o ov fuel).transcript :=
  (c2LabelReadout_transcript (c2Survey R o ov fuel) e).trans (c2Survey_transcript R o ov fuel)

/-- **The public comparison-read account is exactly the captured population's.** -/
theorem c2LabelSurvey_reads (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) :
    (c2LabelSurvey R o ov e fuel).reads = (c2Survey R o ov fuel).reads :=
  c2LabelReadout_reads (c2Survey R o ov fuel) e

theorem c2LabelSurvey_readBound (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat) :
    (c2LabelSurvey R o ov e fuel).readBound = (c2Survey R o ov fuel).readBound :=
  c2LabelReadout_readBound (c2Survey R o ov fuel) e

/-- A pending exploration gives the explicit incomplete readout, retaining the incomplete population. -/
theorem c2LabelSurvey_of_pending (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat)
    (hc : (exploration R ov fuel).queue ≠ []) :
    c2LabelSurvey R o ov e fuel = .incomplete (C2Population.observationIncomplete (exploration R ov fuel)) := by
  show c2LabelReadout (c2Survey R o ov fuel) e = _
  rw [c2Survey_of_pending R o ov fuel hc]
  exact c2LabelReadout_of_exhausted (exploration R ov fuel) e

/-- **Footprint determinism of the whole readout**, for fixed R and e, from agreement on the first execution's
external transcript alone, through the reviewed whole-population theorem `c2Survey_det` (no equality of labels or of
intermediate populations is assumed). -/
theorem c2LabelSurvey_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    c2LabelSurvey R o' ov' e fuel = c2LabelSurvey R o ov e fuel :=
  congrArg (fun p => c2LabelReadout p e) (c2Survey_det R o o' ov ov' fuel h)

/-- **The complete readout is the same**: the captured population, its readiness, the readout's completeness (the
readiness gate), the tagged contributions (provenance), the canonical labels, the transcript, the read account and
its bound, each from the one readout equality `c2LabelSurvey_det`. -/
theorem c2LabelSurvey_det_chain (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge) (fuel : Nat)
    (h : ∀ q ∈ (observation R o ov fuel).transcript, q.AgreesWith R o' ov') :
    (c2LabelSurvey R o' ov' e fuel).population = (c2LabelSurvey R o ov e fuel).population ∧
      (c2LabelSurvey R o' ov' e fuel).population.ready = (c2LabelSurvey R o ov e fuel).population.ready ∧
      (c2LabelSurvey R o' ov' e fuel).isComplete = (c2LabelSurvey R o ov e fuel).isComplete ∧
      (c2LabelSurvey R o' ov' e fuel).contributions = (c2LabelSurvey R o ov e fuel).contributions ∧
      (c2LabelSurvey R o' ov' e fuel).labels = (c2LabelSurvey R o ov e fuel).labels ∧
      (c2LabelSurvey R o' ov' e fuel).transcript = (c2LabelSurvey R o ov e fuel).transcript ∧
      (c2LabelSurvey R o' ov' e fuel).reads = (c2LabelSurvey R o ov e fuel).reads ∧
      (c2LabelSurvey R o' ov' e fuel).readBound = (c2LabelSurvey R o ov e fuel).readBound := by
  have hd := c2LabelSurvey_det R o o' ov ov' e fuel h
  exact ⟨congrArg C2LabelReadout.population hd, congrArg (fun r => r.population.ready) hd,
    congrArg C2LabelReadout.isComplete hd,
    congrArg C2LabelReadout.contributions hd, congrArg C2LabelReadout.labels hd,
    congrArg C2LabelReadout.transcript hd, congrArg C2LabelReadout.reads hd, congrArg C2LabelReadout.readBound hd⟩

end TurmiteLean.Parity
