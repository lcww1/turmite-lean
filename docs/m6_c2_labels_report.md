# Finite label readout from the accepted C2 population, exact correspondence with Λ, and conditional singleton/two-label consequences, preceded by the procedural correction (correspondence report)

Status: **COMPLETE within its bounded scope** (written 2026-11-09 from about 21:36 GMT). The procedural correction was
appended first (20:51:28 GMT), before any label code; then four modules. Four new modules, **88 named declarations (71
theorems, 16 definitions, 1 inductive type)**, kernel-checked by the verifier's only run (`verify_parity: PASS`).
**Every commissioned target closed as stated**; nothing was weakened and no hypothesis the commission forbids was
added. One deviation from the brief's literal source shape, made to meet the brief's own axiom-free requirement: the
two values of `parityOfBit` and of `c2LabelSet` are explicit `Fin 2` elements (`⟨0, Nat.zero_lt_succ 1⟩`,
`⟨1, Nat.lt_succ_self 1⟩`) instead of the numerals 0 and 1, whose instance proof adds `propext` (§A). Every new
finite-layer definition depends on no axioms; exactly the boundary user `c2LabelSurvey` depends on
`[propext, Classical.choice, Quot.sound]`, through the reviewed `c2Survey` (§B).

Provenance. The commission arrived after the orchestrating session's 00:11:19 GMT clock entry that preceded its relay
of the previous milestone and before its 20:22:36 GMT save; the dedicated branch `lean/m6-c2-labels-2026-11-09` was
created by the orchestrating session at 20:32:03 GMT from `b7a29a9e4c7a2a661d5334dae63dfee8ad456c6d` (this agent ran
no branch command). This agent's preflight, 2026-11-09 20:47:43 GMT: toplevel `/Users/liamwelsh/Claude/turmite-lean`,
HEAD `b7a29a9e4c7a2a661d5334dae63dfee8ad456c6d` on the branch, the unfiltered porcelain exactly 17 lines, all `??`
(`backups/` and sixteen `docs/postrelease_*`; 1,514 with `--untracked-files=all`; 4,636 tracked files; 61 local
branches), `lean --version` 4.34.1 inside the repository, the three destinations absent, the commission file 69 lines
with its sha256, the previous report 27,131 bytes with its sha256. The verbatim record
`docs/m6_c2_labels_instruction_verbatim.md` was written at 20:49:10 and placed with one `cp` at 20:49:30 GMT (its
69-line tail is byte-identical to the commission file, sha256 c59d5c7e…). The commit that adds this report is the one
commit on `lean/m6-c2-labels-2026-11-09` whose parent is `b7a29a9e4c7a2a661d5334dae63dfee8ad456c6d` (a file cannot
carry the hash of the commit that contains it). Protected trees: this agent never read, listed, wrote or ran anything
in `/Users/liamwelsh/Claude/vant-hunts` or `/Users/liamwelsh/Claude/Turmites`. Toolchain: every `lake`/`lean` ran
from inside the repository, or inside a scratch replica carrying the repository's `lean-toolchain` (where
`lean --version` printed 4.34.1 before the run); no `lake -d`, no `elan`, `~/.elan` untouched (its pinned Init sources
were only grepped, read-only, for lemma names). Anchoring, to this agent's knowledge (the orchestrating session's
transcript audit supersedes this statement): every assistant message of this agent that carried a Bash call carried
exactly one; every command began with `cd` into the repository or into this agent's scratch directory (the root
`scripts/verify.sh` replica was driven from a `cd` into the replica inside that scratch directory, as the brief prescribes);
every git command was `git -C /Users/liamwelsh/Claude/turmite-lean …`, with `rev-parse --show-toplevel` checked in
the same command before `git add` and before `git commit`; every Python invocation of this agent was `python3 -I`.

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

Modules (dependency order): `TurmiteLean/Parity/C2Labels.lean` (item 2 and the accounting/determinism half of item 5;
576 lines, 64 declarations: 16 definitions, 1 inductive, 47 theorems), `C2LabelHistory.lean` (item 3; 227 lines, 11
theorems), `C2LabelCorrespondence.lean` (item 4 and the stability half of item 5; 158 lines, 8 theorems),
`C2LabelDetermination.lean` (item 6; 146 lines, 5 theorems). Imports: `C2Labels` ← `C2Coverage`; `C2LabelHistory` ←
`C2Labels`; `C2LabelCorrespondence` ← `C2LabelHistory`; `C2LabelDetermination` ← `C2LabelCorrespondence`,
`DeterminationEquivalence`; none imports `All` (transitive project-module closures 180, 181, 182, 184).

## §0 The procedural correction (item 1, done first)

`docs/m6_c2_population_report.md` received one `cat … >>` of a 36-line, 3,164-byte scratch text at 20:51:28 GMT:
27,131 → 30,295 bytes, 308 → 344 lines; `head -c 27131 | cmp` against the baseline blob
(`git -C /Users/liamwelsh/Claude/turmite-lean show b7a29a9e4c7a2a661d5334dae63dfee8ad456c6d:docs/m6_c2_population_report.md`) empty, and the appended tail `cmp`-identical to the
scratch text. Heading: "Correction (2026-11-09, appended by the m6-c2-labels milestone): the anchoring claim "one
Bash call per message"". It quotes the sentence of lines 24–27 of that report exactly (checked mechanically), withdraws
its universal clause "one Bash call per message", records the disclosed exceptions (two messages that contained three
and two read-only Bash calls) and states that the other clauses (`cd` anchoring, `git -C`, the toplevel checks) were
not contradicted. It separates the two kinds of evidence: the transcript finding is the orchestrating session's (its
audit of the implementing agent's transcript, re-verification clock entry 2026-11-09 00:11:19 GMT: 173 messages with
Bash calls, 171 with exactly one, 176 calls in all, 0 of 176 anchored outside, 41 `python3` invocations all with
`-I`, every `add`/`commit` preceded by the toplevel check); this milestone did not and cannot reproduce it (the
transcript is outside the repository). What this milestone reproduced is repository-side only, at its own preflight
(20:47:53–20:50:18 GMT): the 441 files of the 55 archives against the orchestrating session's list
(`shasum -a 256 -c`: 441 OK), the 4,636 tracked files of `b7a29a9e…` (4,636 OK), and the report's 27,131 bytes and
sha256 before the append. The correction changes no Lean statement, proof or declaration; `docs/m6_c2_population_evidence/`
is untouched (441 OK before and after the verifier run).

## §A Finite readout (item 2)

**The bit conversion.** `parityOfBit : Bool → Parity` with exactly the two arms `| false => ⟨0, Nat.zero_lt_succ 1⟩`
and `| true => ⟨1, Nat.lt_succ_self 1⟩`: false to the value 0, true to the value 1; no complement, no node-(7) or
node-(11) formula, no origin-label adjustment. `parityOfBit_false : parityOfBit false = 0`,
`parityOfBit_true : parityOfBit true = 1` (rfl), `parityOfBit_val : ↑(parityOfBit b) = b.toNat`, and the bridge
`parityOfBit_eq_of_val : b.toNat = ↑v → parityOfBit b = v` from the reviewed `toNat`/`val` correspondence;
`parity_eq_zero_or_one`. Why the explicit elements: with the brief's literal arms `| false => 0 | true => 1` the purity
probe of 21:13:17 GMT measured `[propext]` for `parityOfBit`, `C2Receipt.label`, `c2AcceptedLabels`,
`c2LabelSet`, `c2Contributions` and `c2LabelReadout`, all through the abstracted `NeZero 2` instance proof of the
`Fin 2` numerals (`def probeZero : Fin 2 := 0` depends on `[propext]`; `⟨0, Nat.zero_lt_succ 1⟩` and the decidable
equality `instDecidableEqFin` on none). The commission's raw-bit orientation is unchanged by this; the two abstracted
bounds `parityOfBit._proof_1 : 0 < Nat.succ 1` and `parityOfBit._proof_2 : 1 < Nat.succ 1` are axiom-free and
`c2LabelSet` reuses them (`operational_purity.txt`, Part 6).

**The receipt label.** `C2Receipt.label r e := parityOfBit (blankReplayParity r.candidate.2 e)`: the ORIGINAL candidate
snapshot retained in the receipt, read through the reviewed decoder at e. It reads nothing else — not the captured
time `r.candidate.1`, not the comparison evidence, not R, not an oracle; no replay and no geometry
(`C2Receipt.label_eq`).

**Positional provenance.** `c2AcceptedLabels e i rs` is structural recursion over the receipt list: one pair
`(i, r.label e)` per ACCEPTED receipt (the reviewed constructor test `C2Outcome.isAcceptedB`), recursing with
`(i + 1)`, so a receipt that is not accepted contributes nothing and its position is consumed. No index is looked up
(no `getElem`, `getD` or default in its block), receipts are never deduplicated, filtered or reordered.
`mem_c2AcceptedLabels`: `(n, v) ∈ c2AcceptedLabels e i rs ↔ ∃ m h, n = i + m ∧ rs[m].outcome.IsAccepted ∧
v = rs[m].label e` — the bound `h : m < rs.length` is derived from the receipt list. `c2AcceptedLabels_map_fst`: the
positions are `c2AcceptedPositions i (List.map C2Receipt.outcome rs)`; `c2AcceptedLabels_length_le`.
`c2Contributions p e` is `c2AcceptedLabels e 0 rs` on `.assembled _ rs` (and `[]` on the exhausted constructor, an arm
the gate never reaches); `mem_c2Contributions`; **`c2Contributions_positions : List.map Prod.fst (c2Contributions p e)
= p.acceptedPositions`** — the provenance positions ARE the reviewed accepted positions.

**The canonical label set.** `c2LabelSet cs` is the fixed-order list of the label values present, drawn from
`[0, 1]`; its two tests are `decide (q.2 = ⟨0, …⟩)` and `decide (q.2 = ⟨1, …⟩)`, the decidable equality of `Fin 2`
(not a record decision). Labels are deduplicated, receipts are not. `c2LabelSet_spec` restates it with the numerals;
`mem_c2LabelSet : v ∈ c2LabelSet cs ↔ ∃ n, (n, v) ∈ cs`; **`c2LabelSet_cases`: the only values are `[]`, `[0]`, `[1]`
and `[0, 1]`**; `c2LabelSet_nodup`, `c2LabelSet_length_le` (at most two); `c2LabelSet_eq_nil_iff`,
`c2LabelSet_eq_singleton_iff`, `c2LabelSet_eq_pair_iff` characterise completed-empty, completed-singleton and
completed-two-label results. No definition selects one label from `[0, 1]`.

**The readout and the gate.** `inductive C2LabelReadout | incomplete (p : C2Population) | complete (p : C2Population)
(cs : List (Nat × Parity)) (ls : List Parity)`: the incomplete constructor has ONE field, the captured population, and
no list; projections `population`, `transcript`, `reads`, `readBound` (all through `.population`), `isComplete`,
`IsComplete`, `contributions` and `labels` (`none` on `incomplete` — never `some []`), and `HasLabel` (False on
`incomplete`). **`c2LabelReadout p e := if p.ready = true then C2LabelReadout.complete p (c2Contributions p e)
(c2LabelSet (c2Contributions p e)) else C2LabelReadout.incomplete p`** — the gate is the reviewed `C2Population.ready`
(a completed observation and every comparison definitive). `c2LabelReadout_of_ready`, `c2LabelReadout_of_not_ready`
(`= C2LabelReadout.incomplete p`), `c2LabelReadout_of_exhausted`, `c2LabelReadout_isComplete_iff` (`↔ p.ready =
true`), `c2LabelReadout_labels_of_not_ready` (`= none`), `c2LabelReadout_labels_of_ready`,
`c2LabelReadout_contributions_of_ready`/`_of_not_ready`, `c2LabelReadout_ready_of_labels` (a labelled result occurs only
for a ready population), `c2LabelReadout_labels_some_iff`, `c2LabelReadout_hasLabel_iff`.

## §B M1-dependent composition

**`noncomputable def c2LabelSurvey R o ov e fuel := c2LabelReadout (c2Survey R o ov fuel) e`**: inputs R, the two
original restricted oracles, e and one public fuel; it invokes the reviewed `c2Survey` ONCE and reads its captured
result. `c2LabelReadout : C2Population → LatticeHalfEdge → C2LabelReadout` has no R, index, oracle or proof in its
type. Axiom footprint (kernel audit and `operational_purity.txt`): `parityOfBit`, `C2Receipt.label`,
`c2AcceptedLabels`, `c2LabelSet`, `C2LabelReadout` with both constructors and every projection, `HasLabel`,
`c2Contributions` and `c2LabelReadout` depend on no axioms; `c2LabelSurvey` on `[propext, Classical.choice,
Quot.sound]`, through `c2Survey` (hence the reviewed `c2Compare`/`c2ReadsOf` and `observation`). No new read interface,
oracle question or record read exists: `c2LabelReadout_population`, **`c2LabelReadout_transcript : (c2LabelReadout p
e).transcript = p.transcript`**, **`c2LabelReadout_reads : (c2LabelReadout p e).reads = p.reads`**,
`c2LabelReadout_readBound`; publicly `c2LabelSurvey_population`, **`c2LabelSurvey_transcript : … = (observation R o
ov fuel).transcript`**, **`c2LabelSurvey_reads : … = (c2Survey R o ov fuel).reads`**, `c2LabelSurvey_readBound`,
`c2LabelSurvey_of_pending`. Footprint determinism: **`c2LabelSurvey_det`** (the single hypothesis `∀ q ∈ (observation
R o ov fuel).transcript, q.AgreesWith R o' ov'`, through the reviewed `c2Survey_det`, no equality of labels or
populations assumed) and `c2LabelSurvey_det_chain` (eight conjuncts: population, its readiness, completeness,
contributions, labels, transcript, reads, read bound). U1 is open: `c2LabelSurvey` is NOT claimed executable.

## §C Conditional exactness (items 3 and 4)

**The snapshot label's actual-history meaning.** **`c2Candidate_label_history`**: for every generated candidate
`c ∈ (blankReplay D₀).candidates` of ANY domain list, one odd j with `c.fst = returnTime blank ⋯ j` and, for EVERY
half-edge `e`, `parityOfBit (blankReplayParity c.snd e) = historyParity blank blank_blockAligned j e`. The only
premise is the candidate membership — no hypothesis places e or its cell in the visited presentation (checked on the
printed statement). The proof is the reviewed replay soundness and parity correspondence
`blankReplay_candidate_sound_general` (whose proof runs through `blankReplay_reconstruct`, the decoder's three-case
analysis) and the bridge `parityOfBit_eq_of_val`. The three cases are stated for the converted label from their
reviewed justification: `c2Label_own_endpoint` (`blankReplayParity_of_mem`), `c2Label_opposite_endpoint`
(`blankReplayParity_of_cross_mem`), `c2Label_neither_endpoint` (`blankReplayParity_of_not_mem`, label 0);
`c2Candidate_label_history_neither`: at an edge with neither endpoint in `dedupCells D₀` the actual crossing label is
0 (the "0 otherwise" of the procedure's label step, made exact).

**Lift to the public population.** `c2Population_contributions_iff` (any completed observation) and
`c2Survey_contributions_iff` (under a completed exploration): `(n, v)` contributes iff n is a candidate position whose
comparison against the captured observation is accepted and v is its decoded label. **`c2Survey_receipt_label`**
(hypotheses `RealisesArcs R blank i`, `RotorOracleCorrect blank blank_blockAligned i R o`,
`VisOracleCorrect blank blank_blockAligned i R.erase ov`, `(exploration R ov fuel).queue = []`, a receipt `r ∈
c2Receipts R (observation R o ov fuel) fuel` with `r.outcome.IsAccepted`): one odd j with `r.candidate.fst =
returnTime blank ⋯ j`, the package at j, and `∀ e, r.label e = historyParity blank blank_blockAligned j e`.
Compatibility is derived from acceptance by the reviewed `c2Survey_receipt_compatibility`; its index j₁ and the index
j₂ of `c2Candidate_label_history` are identified by `returnTime_inj blank blank_blockAligned.finiteRotorSupport
(ht₁.symm.trans ht₂)` and `subst` — never assumed equal. `c2Survey_position_label` is the positional form (through
`c2Survey_position_compatibility`, the same identification). `c2Survey_ready_complete`: readiness gives
`(exploration R ov fuel).queue = []` (reviewed `c2Population_ready_iff`, `observation_isComplete_iff`).
`c2Survey_contribution_history` (hypotheses hR, ho, hov, `(c2Survey R o ov fuel).ready = true`): every contribution
`(n, v)` comes from the contributing accepted RECEIPT at position n (`c2Survey_of_complete`, `mem_c2Contributions`,
`c2Survey_receipt_label`), so v is the actual label of a compatible odd blank return.

**The Λ equivalence, both directions.** **`c2LabelSurvey_hasLabel_iff`**, printed: `∀ (i : Nat) (R : StoredArcState)
(o …) (ov …) (e : LatticeHalfEdge) (fuel : Nat), RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned
i R o → VisOracleCorrect blank blank_blockAligned i R.erase ov → (c2Survey R o ov fuel).ready = true → ∀ (v : Parity),
(c2LabelSurvey R o ov e fuel).HasLabel v ↔ blankLabelSet R o ov e v` — exactly hR, ho, hov, hready, for the UNCHANGED
`blankLabelSet` (printed statement, kernel record and `BoundedLabels.lean` identical to the baseline). (→) from a
contributing accepted receipt (`c2Survey_contribution_history`). (←) from ANY witness j of Λ, however late: the
reviewed `c2Survey_covers_compatible` gives an accepted position n whose representative's decoded parity at every
half-edge is j's actual label (its last conjunct); the position's outcome is accepted (`c2Population_mem_positions`),
so `(n, parityOfBit (blankReplayParity (cands[n]).snd e))` contributes (`c2Survey_contributions_iff`) and that label
is `historyParity blank blank_blockAligned j e = v` (`parityOfBit_eq_of_val`). Λ is not restricted to generated return
indices, no bound on the witness's return time is assumed (no `bounded_labels_iff`, `blankLabelSet_iff_bounded`,
`bounded_representative` or `projectedStateBound` in the code), and no certified alternative replaces an actual
return; the representative's own index stays inside the reviewed theorem. Completion is derived from readiness: there
is no separate completion or geometry premise. Also `c2LabelSurvey_labels_iff` (the same on the completed label list)
and `c2LabelSurvey_complete_of_ready`.

**Own label and nonemptiness, authentic ODD input.** `c2LabelSurvey_own` (with `i % 2 = 1` explicit):
`(c2LabelSurvey R o ov e fuel).HasLabel (historyParity blank blank_blockAligned i e)`; `c2LabelSurvey_labels_ne_nil`:
the completed label list is not empty. Nothing is claimed for an even input or an arbitrary record. These theorems are
conditional on input authenticity: neither readiness nor a labelled result is an authenticity test, and a
completed-empty result is not one either (for an inauthentic record the readout is still produced and nothing is
claimed about it).

## §D Termination (item 5)

**`c2Survey_stable`** (hypotheses `(c2Survey R o ov fuel).ready = true`, `fuel ≤ fuel'` only): readiness gives the
completed exploration; the reviewed `c2Survey_observation_stable` stabilises the captured observation — hence the
candidate list — at the smaller fuel, and the reviewed `c2Population_stable` stabilises its population; the candidate
list is derived, not assumed, to stay fixed. `c2LabelSurvey_stable` lifts it to the readout. **`c2LabelSurvey_eventually`**
(hR, ho, hov): `∃ N, ∀ (fuel : Nat), N ≤ fuel → (c2LabelSurvey R o ov e fuel).IsComplete ∧ c2LabelSurvey R o ov e fuel =
c2LabelSurvey R o ov e N ∧ ∀ (v : Parity), (c2LabelSurvey R o ov e fuel).HasLabel v ↔ blankLabelSet R o ov e v`,
through the reviewed `c2Survey_eventually_ready` (which needs hR and hov only; ho enters the Λ half). The threshold N
is an existential witness inside the proof, not an operational input; nothing is claimed about its size, the input's
return time or its index. Public fuel versus elementary execution time: the public fuel is the observer's and the
geometry's budget parameter of the mathematical operational model; elementary execution time is not modelled at all
(the replay's prefix bound is internal to `blankReplay`); no practical running-time bound and no executable
implementation is claimed while U1 is open.

## §E Determination consequences (item 6) and the Theorem F accounting

Every theorem takes the OCCURRENCE of a labelled result as its hypothesis and derives readiness from it
(`c2LabelReadout_ready_of_labels`). **`c2LabelSurvey_singleton`** (hR, ho, hov, `(c2LabelSurvey R o ov e fuel).labels =
some [v]`): every odd j with `RealisesArcs R blank j`, `RotorOracleCorrect blank blank_blockAligned j R o`,
`VisOracleCorrect blank blank_blockAligned j R.erase ov` has `historyParity blank blank_blockAligned j e = v`;
`c2LabelSurvey_singleton_own` (`i % 2 = 1` explicit): the input's own actual label is v. **`c2LabelSurvey_two_labels`**
(hR, ho, hov, `… = some [0, 1]`): `∃ j₀ j₁` odd, both with the package for the SAME R, o and ov, `historyParity blank
blank_blockAligned j₀ e = 0`, `… j₁ e = 1` and the two different — actual returns obtained through the Λ
correspondence's soundness direction; no reachability is assumed and no synthetic twin is exhibited.
**`c2LabelSurvey_two_labels_not_determined`**: the same hypotheses, the occurrence `= some [0, 1]` RETAINED, conclusion
`¬DeterminedByData` (the unchanged proposition, applied with `o₁ := o₂ := o`, `ov₁ := ov₂ := ov`).
**`determinedByData_eventually_singleton`**: `DeterminedByData → ∀ i R o ov e, i % 2 = 1 → hR → ho → hov → ∃ N, ∀
fuel, N ≤ fuel → (c2LabelSurvey R o ov e fuel).labels = some [historyParity blank blank_blockAligned i e] ∧
c2LabelSurvey R o ov e fuel = c2LabelSurvey R o ov e N` — the determination hypothesis is in the theorem only, never in
an operational definition. NOT claimed: `DeterminedByData` itself (neither proved nor refuted); no concrete input is
examined, so neither a singleton nor a two-label occurrence on R is established.

**Theorem F (`docs/m6_finite_reduction_audit_report.md` §5.2), what is now kernel-checked** — for the public
composition `c2LabelSurvey` on R, under the readings M1 and M2, conditional on input authenticity:
* soundness: every output label is the actual crossing label of a compatible odd blank return
  (`c2LabelSurvey_hasLabel_iff` →, through `c2Survey_contribution_history`, `c2Survey_receipt_label`,
  `c2Candidate_label_history`);
* completeness: every label of Λ, however late its witness, is output (`c2LabelSurvey_hasLabel_iff` ←, through the
  reviewed representative coverage `c2Survey_covers_compatible`);
* nonemptiness and the input's own label for an authentic odd input (`c2LabelSurvey_own`, `c2LabelSurvey_labels_ne_nil`);
* termination in the PUBLIC FUEL with stability (`c2LabelSurvey_eventually`, `c2LabelSurvey_stable`; an existential
  threshold, not a computed N_S, and not elementary steps);
* finite observations: the transcript is the one observer transcript (`c2LabelSurvey_transcript`), lawful by the
  reviewed `observation_transcript_lawful`; the stored-record reads are the reviewed account
  (`c2LabelSurvey_reads`), bounded by the reviewed `c2Population_reads_length_le`;
* footprint determinism (`c2LabelSurvey_det`, `c2LabelSurvey_det_chain`);
* the (a)⇒singleton consequence (`determinedByData_eventually_singleton`) and the two-label contrapositive
  (`c2LabelSurvey_two_labels_not_determined`).

**What remains: the recovery-contract obligations of (c)** (`docs/m6_current_data_determination_report.md:91`: "A
function f(R, o, ov, e, n) with values in `Option Parity`, defined from the permitted inputs only (§3.2), reading the
oracles only through lawful questions recorded in a finite transcript (with footprint determinism for its own
transcript), stable in n …, and correct with termination: for every S ∈ 𝒮 there is N_S with f(R_S, o_S, ov_S, e_S, n)
= some λ_S for all n ≥ N_S — with N_S computed from the permitted data, or, if supplied, named as an extra input"):
(1) a rule f SELECTING a value is not defined — the readout returns the canonical set, and selecting from it is
correct only under (a), which is not proved; (2) N_S "computed from the permitted data" is not provided — here it is
an existential witness; (3) "elementary steps" (§5.3's step count) are not modelled — the public fuel is the
observer/geometry budget; (4) an executable representation of the record (U1): `c2Survey` is classical through
`c2ReadsOf` and `observation`, while the readout itself is finite and axiom-free; (5) U2 and U3 below; (6) the paper
deductions (c) ⇒ (b) ⇒ (a) are unchanged, and no formal (a)_R ⇔ (c)_R equivalence is introduced or claimed.

## §F Unresolved representation issues

U1 (a presented-record representation with decidable membership) remains open: the composition is a mathematical
operational model, not executable stored-record access. U2 (decisions of `OnGamma`/`OnCompanion`, needed to evaluate
a candidate's record effectively): unchanged and NOT resolved by this milestone; the readout adds no such decision.
The measured audit line of the reviewed table pipeline is `'TurmiteLean.Parity.tableFossilPipeline' depends on
axioms: [propext]` (no `Classical.choice`): it shows only that the candidate geometry computed from the finite table is
defined without choice in Lean, not that it is evaluated or that U2's decisions are implemented. U3 (the author's
acceptance of M2) is unchanged. Stop line: no execution of the procedure, no universal determination or
non-determination on R, no elimination of the transducer's residual inputs, no recovery rule integrated into M6/M7,
no U1 resolution, no achievement-(c) equivalence, no empirical execution, no Addendum 4.

## Verification

* Verifier, ONE run (21:29:29–21:31:43 GMT), `EVIDENCE=docs/m6_c2_labels_evidence`: exit 0, 184 `Compiled …` lines,
  "Proof-source scan passed for 186 Lean files.", "Prepared signatures for 5919 named parity-certificate
  declarations." (5,831 + 88), "Kernel dependency audit passed for 10442 parity-certificate declarations." (10,316 +
  126), "Preserved all 548 baseline named signatures and 1198 kernel dependency records.", `verify_parity: PASS`, no
  line with `warning` or `error`. Its statements and audit equal the dry run's (21:20:25–21:20:39) byte for byte.
* Inclusion (`inclusion_check.py`, exit 0, 17 PASS): all 5,831 prior signatures and 10,316 prior records unchanged;
  added = the 88 declarations; 126 new records = 88 declarations + 38 auxiliaries (22 of the `C2LabelReadout`
  inductive and its two constructors, 7 matcher/structural-recursion `match_n`/`_f`/`_sunfold`/`_unsafe_rec`, 9
  abstracted proofs — of which only `parityOfBit._proof_1`/`_proof_2` belong to an operational definition, both
  axiom-free); no equation, unfolding or simp record of any definition; no record of an existing name changed. Every
  finite-layer operational definition depends on no axioms; exactly `c2LabelSurvey` is classical. Failure test (the
  existing record line of `blankReplayParity` altered in a scratch copy): exit 1.
* Correspondence (`statement_correspondence_check.py`, exit 0, 196 checks (a)–(m) PASS; it supplements, not replaces,
  this reading). Negative controls, each on a scratch copy, each exit 1 with the targeted FAIL, the repository data
  unchanged (sha256 before and after): raw (`parityOfBit`'s arms swapped — "raw-bit orientation"), gate
  (`c2LabelReadout` without its `if p.ready` — "the readiness gate"), iff (the printed `c2LabelSurvey_hasLabel_iff`
  with `→` for `↔` — "both directions"), halfedge (the printed `c2Candidate_label_history` with an inserted
  `e.cell ∈ dedupCells D₀ →` — "all half-edges"), empty (`C2LabelReadout.labels` with `some []` on `incomplete` —
  "empty versus incomplete").
* Operational purity probe (`operational_purity.txt`, 21:32:20 GMT): as §B; theorems ⊆ {propext, Classical.choice,
  Quot.sound}; the signatures of `c2LabelReadout` and `c2LabelSurvey` as printed in §B.
* Refusal rehearsal (scratch replica, shimmed `lake`/`lean`, 21:19:52–21:19:56): `total: 68 ok, 0 failed` (67
  refusals exit 2, incl. `ok   [exit 2] existing symlink docs/existing_symlink (dangling)` and the newly protected
  `docs/m6_c2_population_evidence` in seven spellings; the control stopped at the shim; the replica's docs tree
  unchanged).
* Archives: the 55 (`git ls-files`: 441 files) checked with `shasum -a 256 -c` against the orchestrator's list at
  preflight (20:50:16), before the run (21:19:06) and after it (21:32:05): 441 OK each time; porcelain and
  `git diff --stat HEAD` over them empty.
* Root `scripts/verify.sh` on a fresh scratch replica (21:34:16–21:35:01; `lean --version` 4.34.1 inside it): exit 0,
  738 declarations, 36 Lean files, 1552 audited, 548/1198 preserved; its three regenerated files `cmp`-identical to
  the tracked copies.
* Tracked baseline (4,636 files, the orchestrator's list, 21:38:22): exactly four differ — `TurmiteLean/Parity/All.lean`,
  `docs/m6_c2_population_report.md` (append-only: the 27,131-byte prefix `cmp`-identical), `scripts/verify_parity.sh`,
  `scripts/parity/TheoremStatements.lean`.
* Scratch compile rounds: 8 logged (`rounds.txt`); a deliberate failing `decide` example (round 01) and a tail probe
  per module confirmed that errors are reported; every module compiles silently.

## Edits to existing files and deviations from the brief

Edits: `TurmiteLean/Parity/All.lean` (four imports appended); `scripts/verify_parity.sh` (four edits, before any
verification write: the milestone list, the header archive list, `'docs/m6_c2_population_evidence'` as the 55th
historical entry, the four modules before `All`); `scripts/parity/TheoremStatements.lean` (regenerated, +88 lines);
`docs/m6_c2_population_report.md` (append only, §0).

```
-# m6-curve-tracing, m6-companion-tracing, m6-c2-comparison and m6-c2-population milestones).
+# m6-curve-tracing, m6-companion-tracing, m6-c2-comparison, m6-c2-population and m6-c2-labels milestones).
-# docs/m6_c2_comparison_evidence) or a path
+# docs/m6_c2_comparison_evidence, docs/m6_c2_population_evidence) or a path
-              'docs/m6_companion_tracing_evidence', 'docs/m6_c2_comparison_evidence']
+              'docs/m6_companion_tracing_evidence', 'docs/m6_c2_comparison_evidence',
+              'docs/m6_c2_population_evidence']
-  … C2ReadOrder C2Population C2PopulationFuel C2Coverage All; do
+  … C2ReadOrder C2Population C2PopulationFuel C2Coverage C2Labels C2LabelHistory C2LabelCorrespondence C2LabelDetermination All; do
```

Deviations and additions: (1) the explicit `Fin 2` values of `parityOfBit` and `c2LabelSet` (§A; the brief's literal
numerals contradict its own axiom-free requirement, measured), with the correspondence check's raw-bit test adapted
to the explicit arms; (2) the soundness core `c2Survey_contribution_history` follows the commission's wording and
starts from the contributing accepted receipt (`c2Survey_receipt_label`), where the brief suggested the positional
route; both lifts are proved and the positional `c2Survey_contributions_iff` serves completeness; (3)
`c2Survey_ready_complete` lives in `C2LabelHistory.lean`, as the brief allowed; (4) additions beyond the brief's names:
`c2LabelSet_spec`, `c2LabelSet_mem_ite`, `c2LabelSet_any_iff`, `c2LabelReadout_contributions_of_ready`,
`c2LabelReadout_contributions_of_not_ready`, `c2Population_contributions_iff`, and an eighth conjunct of
`c2LabelSurvey_det_chain` (the population's readiness, the commission's "including readiness"); (5) the `scripts/verify.sh`
replica copied `.lake/build` only (120 MB), not the rest of `.lake`; the two `.lake` excludes were passed regardless.
No point of the commission required a deviation from it.

## Clock (GMT, 2026-11-09, from `date -u`)

| step | time |
|---|---|
| preflight; record written / placed | 20:47:43 (20:47:53, 20:48:19); 20:49:10 / 20:49:30 |
| archive and tracked re-check | 20:50:16–20:50:18 |
| item 1: drafted; appended, prefix verified | 20:50:56; 20:51:28 |
| reading; drafts (rounds 01–03) | 20:51–21:08; 21:08:49–21:10:30 |
| modules placed, built, compiled, tail-probed | 21:11:39; 21:11:47–21:12:02; 21:12:38 |
| purity probe; Fin-literal rewrite, rebuild, probe | 21:13:17; 21:15:52–21:16:20 |
| prechecks and clash check; verifier edits placed | 21:18:19; 21:18:47 |
| archive baseline; rehearsal; dry audit and dry checks | 21:19:06; 21:19:52; 21:20:25–21:29 |
| verifier START / END | 21:29:29 / 21:31:43 |
| archives after; purity probe; inclusion and failure test | 21:32:05; 21:32:20; 21:33:09 |
| verify.sh replica; tracked baseline | 21:34:16–21:35:01; 21:38:22 |
| report placed; correspondence check, negative controls | 21:40:59 ; immediately after (times in the evidence logs) |
| commit | (see the commit) |

## Attribution and citation check

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude
Fable 5.1 session. Citation check (scratch `citation_check.py`, adapted from the previous agent's): every backticked
span of this report outside code is classified against the new evidence's printed statements and kernel audit, the
four new modules' sources, the prior evidence, the root statements, the tracked paths, the evidence outputs, and a
short list of command words; any span not resolved is reported. Result: every one of the 385 backticked spans resolved, none unresolved (`citation_final.txt`, in this agent's scratch).

## Correction (2026-11-09, appended by the m6-c2-recovery milestone): soundness versus completeness of a singleton selector

This section was appended by the follow-up milestone (branch `lean/m6-c2-recovery-2026-11-09`; its commission is
recorded in `docs/m6_c2_recovery_instruction_verbatim.md`). Every byte above this section is unchanged.

**What was claimed.** Item (1) of "What remains: the recovery-contract obligations of (c)" above (lines 251–252)
reads: "(1) a rule f SELECTING a value is not defined — the readout returns the canonical set, and selecting from it
is correct only under (a), which is not proved;"

**What is withdrawn, and why.** The clause "correct only under (a)" is withdrawn. The reviewed theorem
`c2LabelSurvey_singleton_own` (`TurmiteLean/Parity/C2LabelDetermination.lean`), printed at line 10031 of
`docs/m6_c2_labels_evidence/theorem_statements.txt` as

```
TurmiteLean.Parity.c2LabelSurvey_singleton_own : ∀ (i : Nat) (R : TurmiteLean.Parity.StoredArcState)
  (o : { c // ¬R.Material c } → TurmiteLean.Rotor) (ov : { u // ¬R.erase.NDom u } → Bool)
  (e : TurmiteLean.LatticeHalfEdge) (fuel : Nat),
  i % 2 = 1 →
    TurmiteLean.Parity.RealisesArcs R TurmiteLean.Parity.blank i →
      TurmiteLean.Parity.RotorOracleCorrect TurmiteLean.Parity.blank TurmiteLean.Parity.blank_blockAligned i R o →
        TurmiteLean.Parity.VisOracleCorrect TurmiteLean.Parity.blank TurmiteLean.Parity.blank_blockAligned i R.erase
            ov →
          ∀ (v : TurmiteLean.Parity.Parity),
            (TurmiteLean.Parity.c2LabelSurvey R o ov e fuel).labels = some [v] →
              TurmiteLean.Parity.historyParity TurmiteLean.Parity.blank TurmiteLean.Parity.blank_blockAligned i e = v
```

carries no `DeterminedByData` hypothesis: at an authentic odd input, a completed singleton result `[v]`, at any public
fuel, is the input's own actual crossing label at e. A selector that returns `some v` only for a completed singleton
`[v]` (and `none` for an incomplete readout, a completed-empty result and the completed two-label result) is therefore
sound without that global hypothesis: whenever it returns a value at an authentic odd input, the value is the actual
label. What stands: that milestone defined no selecting rule, the readout returns the canonical set, and (a) is not
proved; the commit message of `63e34609391e129c77eb4771a738d34eb7be4691` lists "a selecting rule" among the remaining
obligations, which also stands.

**What determination is needed for.** Guaranteed recovery: that such a selector eventually returns a value at EVERY
authentic odd input (correctness with termination, as opposed to soundness). One direction is the reviewed
`determinedByData_eventually_singleton`; a completed two-label result, at which a singleton selector returns `none`,
contradicts (a) (`c2LabelSurvey_two_labels_not_determined`).

**The remaining obligations, separated.** Five distinct obligations, none interchangeable with another: (i) the
concrete selector, a pure rule on a captured readout that returns `some v` exactly for a completed singleton `[v]`;
(ii) an operational stopping mechanism, deciding from captured results alone when the label set is complete; (iii)
the mathematical M1/M2 recovery contract of (c): a rule defined from the permitted inputs, reading the oracles only
through lawful recorded questions, with footprint determinism, stability in n and correctness with termination; (iv)
elementary-step accounting: the public fuel, a search limit and an attempt count are budget parameters of the
mathematical model, and none of them is an elementary-step count; (v) an executable record representation (U1), an
implementation obligation. Resolving U1 is not necessary merely to prove a theorem in the existing mathematical access
model, and item (4) above, which lists U1 among the obligations of (c), is not a claim that it is. The follow-up
milestone's modules address (i) (`TurmiteLean/Parity/C2Selector.lean`), (ii) (`C2Search.lean`,
`C2SearchAccount.lean`, `C2SearchCorrectness.lean`) and (iii) (`C2Selector.lean` for the rule's properties,
`C2RecoveryEquivalence.lean` for the relation of correctness with termination to (a)); (iv) and (v) are not addressed
there. What those modules prove, and what they do not, is recorded in `docs/m6_c2_recovery_report.md`, not in this file.

**Scope.** This correction changes no Lean statement, proof or declaration. The committed sources, the printed
statements, the proofs, the evidence archive `docs/m6_c2_labels_evidence/` and the verification results of the
m6-c2-labels milestone are unaffected; nothing in the archive was altered. No other housekeeping is done here.
