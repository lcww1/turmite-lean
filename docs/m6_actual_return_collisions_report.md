# Actual-return collisions and the remaining determination question on R (paper-only report)

Status: **PAPER-ONLY, complete within its bounded scope** (written 2026-11-10 from 21:20 GMT). Labels used throughout:
**KERNEL-CHECKED** — a declaration of the repository at 6744f532, cited by name and file:line; **PAPER DEDUCTION** — a
complete argument from the Lean definitions and kernel-checked declarations, every step named (Appendix A);
**CANDIDATE** — unproved, with what is missing. Established on paper: the two corrections appended to the recovery
report (§0); the bridge from the unchanged `DeterminedByData` quantifiers to the three equalities of
`blank_returns_classification`, and its converse (§1); the equivalence, under equal rotor fields and equal index parity,
of a nonzero actual label difference with different full symbol fields (§1); an interval analysis (§2); and, as the main
new paper deduction, an extremal-cell argument on the interval between two returns: the actual walk never repeats its
(symbols, cell, heading) state, so two distinct returns with equal full rotor fields always differ in some crossing
label, and `DeterminedByData` holds exactly when no two distinct odd blank returns share their permitted data (§2.3,
§3). One next theorem is recommended (§4); its statement was elaborated as a proposition (Appendix B). Nothing new is
kernel-checked: no Lean source changed, no verifier ran; the proposed statement was elaborated as a proposition only.
Not claimed: determination or non-determination at any input or on R; the existence or non-existence of two distinct odd
returns with equal permitted data; reachability of any certified alternative; a bound on any actual return index;
equality of full walker states from equal permitted data.

Provenance. The commission and the orchestrating session's preflight, baseline hashing and branch creation are recorded
in `docs/m6_actual_return_collisions_instruction_verbatim.md` (the commission arrived after its 2026-11-09 23:45:44 GMT
clock entry and was saved at 2026-11-10 20:04:48 — no arrival timestamp exists; its preflight ran at 20:05:06 and the
baseline was hashed by 20:05:33): the branch `lean/m6-actual-return-collisions-2026-11-10` was created by the
orchestrating session from 6744f532c0df32fb6ab09de5baded5f3211a857f at 20:05:42 GMT (reflog); this agent ran no branch
command. This agent's preflight, 20:30:37–20:30:59 GMT: toplevel `/Users/liamwelsh/Claude/turmite-lean`, HEAD 6744f532…
on the branch, the unfiltered porcelain exactly 17 lines, all `??` (`backups/` and sixteen `docs/postrelease_*`; 1,514
with `--untracked-files=all`), 4,685 tracked files, no staged or modified file, no upstream, four tags, 63 local
branches, `lake env lean --version` inside the repository 4.34.1, the record, the report and
`docs/m6_actual_return_collisions_evidence` absent, the commission file 93 lines with its sha256, the recovery report
34,164 bytes with its sha256, the transcript copy 4,541,807 bytes with its sha256; baseline preservation
20:31:18–20:31:21 (477 and 4,685 OK, 0 failures). The record `docs/m6_actual_return_collisions_instruction_verbatim.md`
was written at 20:32:48 and placed with one `cp` (its 93-line tail is byte-identical to the commission file). Protected
trees: no command of this agent read, listed, wrote or ran anything in `/Users/liamwelsh/Claude/vant-hunts` or
`/Users/liamwelsh/Claude/Turmites`. Toolchain: every `lake`/`lean` ran from inside the repository — one
`lake env lean --version` and the `#check`-only probes through `lake env lean`; no `lake build`, no `lake -d`, no
`elan`, `~/.elan` untouched. Anchoring, to this agent's knowledge (the orchestrating session's transcript audit
supersedes this statement): this agent issued 0 assistant messages with more than one Bash call; every command began
with `cd` into the repository or into this agent's scratch directory; every git command was
`git -C /Users/liamwelsh/Claude/turmite-lean …`, with `rev-parse --show-toplevel` in the same command before `git add`
and before `git commit`; every Python invocation was `python3 -I`; no other tool than Bash was used. Method: §1 and §2.2
come from this agent's first pass (`own_analysis_v1.md`, finished 21:08:49, before the orchestrating session's sketches
were opened at 21:08:59) and agree with sketches S1–S3, which were re-derived; the interval form of the extremal-cell
argument (§2.3, A₀ and A₁) is the orchestrating session's sketch S4, re-derived step by step here — this agent's first
pass had reached the conclusion at returns by a longer route (a pose-replay lemma and the extremal cell of the resulting
periodic orbit); §3 and §4 combine both (`reconciliation.md`).

## §0 The two corrections (item 1, done first)

`docs/m6_c2_recovery_report.md` received one `cat … >>` of a 100-line, 9,073-byte scratch text (sha256 29591ae1…85c8),
issued alone in its command and message: 34,164 → 43,237 bytes, 354 → 454 lines; in the next message `head -c 34164` was
`cmp`-identical to the baseline blob
(`git -C … show 6744f532c0df32fb6ab09de5baded5f3211a857f:docs/m6_c2_recovery_report.md`) and `tail -c +34165` to the
checked scratch text (20:55:57). Its headings are "Correction 1 (2026-11-10, appended by the m6-actual-return-collisions
milestone): the threshold clause of §D" and "Correction 2 (…): the one-Bash-call-per-message claim";
`docs/m6_c2_recovery_evidence/` is untouched.
* Correction 1 quotes the bullet of §D (lines 234–237) byte for byte and separates, from the printed statements: the
  existential sufficient search LIMIT L of `c2LabelSearch_eventually_found` (the witness of the reviewed
  `c2LabelSurvey_eventually`, inside the proof); the stopping fuel f RETURNED by the search, the least completed trial
  fuel (`c2LabelSearch_found_least`); the stability of the captured readout at every fuel ≥ f
  (`c2LabelSearch_found_stable`); under `DeterminedByData`, f as a recovery threshold — `c2Recover` returns the actual
  label at every fuel ≥ f (`determinedByData_c2LabelSearch_selection`), the search limit remaining the input; and
  executability and elementary steps, which stay separate (no extracted total program, no elementary-step bound, U1
  open). Withdrawn: "not provided: N_S is an existential witness". Stands: the stop is data-driven, the limit is an
  input, a value results only for a completed singleton.
* Correction 2 replaces the claim of lines 29–30 by this agent's own count of the original transcript
  (`transcript_count.py`, `python3 -I`): 178 messages with Bash calls, 177 with one, ONE with two
  (`msg_011Cgt9biPKfxYqzs5qUTTez`, 22:33 GMT), 179 Bash calls; the two calls were the authorised append to
  `docs/m6_c2_labels_report.md` (a repository write, result 22:33:09.959Z) and its read-only verification
  (22:33:10.051Z). It records that the orchestrating session's relay called them "two read-only calls" (inaccurate for
  the first), that until this append the exception was recorded only in that session's memory and relay, and that the
  labels report's append-only property is unaffected (its 33,875-byte prefix equals the blob at 63e34609…, re-checked
  here).

## §1 The question (item 2)

Notation (blank start): T k := `returnTime blank blank_blockAligned.finiteRotorSupport k`; σ_k := `lapIter k blank`;
V_k := `visitedIter k blank emptyVisited`; λ_k q := `historyParity blank blank_blockAligned k q`; for two returns
δ q := λ_i q + λ_j q; M := `changeMask` δ (the cells whose two entry sides carry different δ); vc_k := `visitCount` σ_k.
`DeterminedByData` (DeterminationEquivalence.lean:47) quantifies over independent odd j₁, j₂, one record R, one
half-edge e, and oracle pairs (o₁, ov₁), (o₂, ov₂) on R's domains that are correct at their returns and pointwise
equal. A "collision" (i, j) is a pair of odd returns with the three equalities hV, hrot, hrec in the exact form taken
by `blank_returns_classification` (ReflectionReturns.lean:162).

**The bridge, derived (i := j₁, j := j₂).** PAPER DEDUCTION; every link KERNEL-CHECKED; no oddness used. The targets,
in the exact form of the classification: hV : V_{j₁} = V_{j₂}; hrot : ∀ x, rotorOf (σ_{j₂} x) = rotorOf (σ_{j₁} x);
hrec : stageRecord σ_{j₁} V_{j₁} = stageRecord σ_{j₂} V_{j₂} (`stageRecord` (StageRecord.lean:35)).

| equality | chain (all KERNEL-CHECKED) | uses |
|---|---|---|
| hV | `visitedLookup_correct_arcs` (Lookups.lean:265) at j₁ and at j₂, | hR₁ hR₂ |
| | `visitedLookup_ext` (Lookups.lean:136), `W_returnTime_visited` (Returns.lean:203) ×2, funext | hov₁ hov₂ hoveq |
| hrot | `rotorLookup_ext_returns` (Lookups.lean:275), both starts blank, | hR₁ hR₂ |
| | `W_returnTime_symbols` (Returns.lean:199) ×2, symm | ho₁ ho₂ hoeq |
| hrec | `RealisesArcs.eq_observeArcs` (SemanticState.lean:60) at j₁ and at j₂, | hR₁ hR₂ |
| | `observeArcs_eq_stageRecord` (StageRecord.lean:78) ×2 | |

Missing: only the assembly as one named theorem (COR-BRIDGE, Appendix B); a grep for statements producing these
equalities from two realisation hypotheses found none. **Converse** (PAPER DEDUCTION): from hV, hrot, hrec at odd i, j,
R := `observeArcs blank i` realises i (`observeArcs_realises` (StoredArcs.lean:600)) and j (`realisesArcs_iff_eq`
(SemanticState.lean:83) with `observeArcs_eq_stageRecord` and hrec); o := `actualRotorOracle` (SemanticState.lean:133)
is correct at i (`actualRotorOracle_correct` (SemanticState.lean:138)) and at j (`actualRotorOracle_eq_lapIter`
(SemanticState.lean:144), hrot, `W_returnTime_symbols`); ov := `actualVisOracle` (SemanticState.lean:152) is correct at
i (`actualVisOracle_correct` (SemanticState.lean:157)) and at j (`visOracleCorrect_of_visited_eq`
(CriterionObservation.lean:59) with hV). So for odd i, j a common permitted package exists iff hV ∧ hrot ∧ hrec.

**The obstruction.** For a collision, `blank_returns_classification`: δ is admissible (`AdmissibleChange`
(AdmissibleChange.lean:63)), σ_j = `changedField` σ_i δ, δ is reflection-invariant and vanishes on every component
meeting the mirror line, λ_j = λ_i + δ; by `changedField_injective` (AdmissibleChange.lean:262) δ is the only admissible
change producing σ_j. The actual-return obstruction is a collision with ∃ q, δ q ≠ 0, and ¬`DeterminedByData` holds iff
such a collision exists (bridge and converse).

**Label difference versus full symbol field** (PAPER DEDUCTION, both directions; Appendix A.2). (⇐) δ = 0 ⇒
σ_j = σ_i: `returns_field` (ReflectionReturns.lean:92) — hrot ONLY, any indices — gives σ_j = changedField σ_i δ, and
`changedField_zero` (AdmissibleChange.lean:300). (⇒) σ_j = σ_i ⇒ δ = 0, by route L: `labels_unique`
(CertificateUniqueness.lean:205) on the label functions of `stageCertificate` (Returns.lean:174) at i and j, with
`originIter_eq` (Transport.lean:87) and `stageCertificate_eq_history` (History.lean:109) — it uses ONLY σ_i = σ_j and
i % 2 = j % 2, and needs no cast; or by route I: `changedField_injective` with `oddCertificate`
(DecisionDomains.lean:264) and `admissible_zero` (AdmissibleChange.lean:293), using hi, hj, hV, hrot, hrec. (Through
`Certificate.τ_unique` (CertificateUniqueness.lean:232) it needs a new cast lemma for certificates.) So under hrot and
equal index parity: ∃ q, δ q ≠ 0 ⟺ σ_j ≠ σ_i ⟺ M ≠ ∅ (`changedField_of_not` (AdmissibleChange.lean:115), `flip0`
(ComponentToggle.lean:62)).

**Certified alternative versus actual return.** `simultaneous_change` (AdmissibleChange.lean:282) gives, for EVERY
admissible δ, a certified stage state changedField σ_i δ with σ_i's rotors, tiling and stage record and a certificate
with labels λ_i + δ; the twins of ReflectionReturns.lean are built the same way. None states ∃ k, σ_k = changedField
σ_i δ: the classification establishes no reachability. Precisely (PAPER DEDUCTION): a collision with δ ≠ 0 exists iff
for some odd i ≠ j, σ_j = changedField σ_i δ for an admissible δ ≠ 0 with V_j = V_i (⇐ by `rotorOf_changedField`
(AdmissibleChange.lean:132), `stageRecord_changedField` (AdmissibleChange.lean:193), and `changedField_injective` with
`returns_delta_admissible` (ReflectionReturns.lean:69)): the obstruction is the REACHABILITY of a nonzero certified
alternative as a later odd stage with the same visited set.

## §2 The interval between the two returns (item 3)

**Ordering and conventions.** Everything is symmetric in (i, j), so take i < j: T i < T j (`returnTime_lt_of_lt`
(BoundedReturns.lean:72)), j − i even and ≥ 2, D := V_i. `step` (Walker.lean:54) adds 1 (Fin 4) to the current cell's
symbol only, marks the cell LEFT as visited (`W_succ_visited` (VisitedSet.lean:49); arriving does not mark,
`arrival_not_marked` (VisitedSet.lean:72)), moves to `neighbour` (Lattice.lean:19) through `exitSide`
(Walker.lean:50) and counts the crossed edge on both half-edges; each return state IS `initial` (Walker.lean:71), head
(0, 0) heading north (`W_returnTime` (Returns.lean:186)); V(n) = {cell k : k < n} (`W_visited_iff` (History.lean:84));
`Arrival` (Walker.lean:103) holds always (`arrival_initial` (Walker.lean:110), `arrival_run` (Walker.lean:136)): with
`entryB` (Symbols.lean:75) and `oddColour` (TruchetTiles.lean:48) the heading is vertical at even cells, horizontal at
odd ones; `rotorOf` (Symbols.lean:34) is left on {0, 1}, right on {2, 3}.

**The constraints** (collision i < j unless stated; proofs in Appendix A; "chron." = uses the actual walk).

| # | constraint (collision i < j unless stated) | status | chron.? |
|---|---|---|---|
| K1 | V(n) = D for T i ≤ n ≤ T j: no new cell is visited in the interval | PAPER DEDUCTION | yes |
| K2 | cell n ∈ D for n ≤ T j: every cell occupied in [T i, T j) was occupied before T i | KERNEL-CHECKED core: | yes |
| | | `head_visited_upto_return` (BoundedReturns.lean:189), with hV | |
| K3 | the interval is exactly the j − i laps i, …, j − 1; the axis count rises by j − i | PAPER DEDUCTION | yes |
| K4 | V_k = D (i ≤ k ≤ j); every cell of the origin curve of lap k (i ≤ k < j) lies in D | PAPER DEDUCTION | yes |
| K5 | δ q = parity of moves in [T i, T j) crossing q's edge = parity of #{k ∈ [i, j) : q on Γ(σ_k)} | PAPER DEDUCTION | yes |
| K6 | σ_j x = σ_i x + increment N_x, N_x := Σ_{k=i}^{j−1} vc_k x (K5, K6: any i ≤ j) | PAPER DEDUCTION | yes |
| K7 | hrot iff ∀ x: N_x ≡ 0 (mod 4), or ≡ 1 with σ_i x even, or ≡ 3 with σ_i x odd; never ≡ 2 | PAPER DEDUCTION | yes |
| K8 | x ∈ M iff N_x odd iff the parity changes at x; NOT new: the cell equation at both returns | PAPER DEDUCTION | no |
| K9 | cells of M are passed by none of the laps i, i + 1, i + 2 (nor j, j + 1, j + 2) | PAPER DEDUCTION | no |
| K10 | if δ ≠ 0: some lap k, i + 3 ≤ k < j, passes a cell of M exactly once; hence j ≥ i + 4 | PAPER DEDUCTION | yes |
| K11 | δ reflection-invariant, zero on components meeting the line; rest of the classification | KERNEL-CHECKED: | no |
| | | `returns_delta_reflect` (ReflectionReturns.lean:104), | |
| | | `returns_delta_zero_of_meetsLine` (ReflectionReturns.lean:115), | |
| | | `blank_returns_classification` (ReflectionReturns.lean:162) | |
| K12 | each extreme corner c of the footprint of [T i, T j): occupied once, σ_i c even, σ_j c = σ_i c + 1 | PAPER DEDUCTION | yes |
| K13 | distinct returns have distinct full symbol fields; a collision with i ≠ j has δ ≠ 0, M ≠ ∅ | PAPER DEDUCTION | yes |
| K14 | no two distinct odd returns share their permitted data (missing: an invariant separating them) | CANDIDATE | — |

Odd return parity enters only through K3 (j − i even) and the classification (origin label 1 at both returns);
reflection only through K11. K1–K7 and K10, K12, K13 use the actual walk; K8, K9 and K11 are consequences of the
certificate and admissibility structure and are not presented as new reachability invariants.

**The extremal-cell constraint (A₀, A₁; PAPER DEDUCTION, Appendix A.5).** For any start and times a < b with the same
head cell and heading, let c be the top-right cell of the footprint {cell n : a ≤ n < b}. At every visit to c in [a, b)
the heading and the turn are forced — the north and east neighbours of c are outside the footprint while the head comes
from it and returns into it — so the rotor read at c is constant; `step` raises c's symbol by one per visit and
`rotorOf` is constant on {0, 1} and {2, 3} only, so c is visited at most twice and its symbol at b differs: **A₀**, the
walk never repeats its (symbols, cell, heading) state. With equal rotor fields at a and b, c is visited exactly once,
from an even symbol: **A₁** (likewise at the other three corners). At two returns this gives K12 and K13; no oddness,
visited-set, record or certificate hypothesis is used. A grep of `TurmiteLean/` (unbounded, aperiod, periodic, extremal,
escape, recurr, infinitely often) found no such result: the orchestrating session's finding stands.

**Consequences (PAPER DEDUCTIONs conditional on A₀/A₁, Appendix A.6).** C1: two distinct returns of a block-aligned
start with equal full rotor fields have some half-edge with different actual crossing labels — at an entry side of the
corner cell c (`history_cell_equation` at both returns gives δ⟨c, e₁⟩ + δ⟨c, e₂⟩ = 1), or via `returns_field` and
`changedField_zero` from A₀. C2: `DeterminedByData` holds iff no two distinct odd blank returns share a common permitted
package: the vacuity warning of §4.3 of `docs/m6_current_data_determination_report.md` becomes an equivalence — (a)_R
holds exactly when it holds vacuously. C3: every distinct collision satisfies K1–K13 with δ ≠ 0: j ≥ i + 4, a constant
visited set and confined head through the interval, pass counts ≡ 0 (mod 4) off M and odd on M ≠ ∅, M missed by laps i,
i + 1, i + 2, singly passed by a lap in [i + 3, j), and the four corners of the footprint in M.

## §3 Both directions (item 4)

**Positive route** (`DeterminedByData` true). It must exclude every nonzero admissible difference realised by two actual
returns with equal permitted data. By C1 every distinct collision realises one, so the route is exactly K14: no two
distinct odd returns share (stage record, full rotor field, visited set). This analysis contributes the reduction C2 and
the necessary conditions C3. It stops where an invariant separating two odd returns with the same visited set and rotor
field would be needed: nothing here bounds how many laps can keep the visited set fixed, and the extremal-cell argument
constrains each interval but excludes none.

**Negative route** (`DeterminedByData` false). It must establish two actual odd blank returns with equal permitted data
and different labels; by C1 the label part is automatic once two DISTINCT odd returns with equal permitted data are
established. A realised single mirror-pair twin (a collision whose δ is the indicator of one mirror pair of anchor-free
components, the change of the SymmetricPair module) would be such a pair. Excluding every single-pair twin would not
exclude collisions whose δ changes several mirror pairs at once (`AdmissibleChange.add`, `simultaneous_change`): the
distinction stays. The route stops at existence: no construction of a distinct collision is known, and nothing may be
decided by evaluating the walk, a search or a candidate.

**The C2 search** characterises the compatible labels: its captured label set is Λ (`c2LabelSearch_found_exact`
(C2SearchCorrectness.lean:85)); its existence does not make every completed label set a singleton. A completed two-label
result refutes `DeterminedByData` (`c2LabelSurvey_two_labels_not_determined` (C2LabelDetermination.lean:105)). With C1,
a distinct collision gives a two-label Λ at SOME half-edge, not necessarily at the queried one. Neither route is
settled; nothing here asserts determination or non-determination.

## §4 The recommended next theorem (item 5)

**Statement** (elaborated by the probe as a proposition, Appendix B, REC): for a block-aligned start σ₀ and returns i <
j with equal full rotor fields, some half-edge carries different actual crossing labels:
```lean
∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i j : Nat), i < j →
  (∀ x, rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x)) →
  ∃ e : LatticeHalfEdge, historyParity σ₀ hb i e ≠ historyParity σ₀ hb j e
```
Hypotheses: block alignment (for `returnTime` and the history identification), i < j, equal rotor fields; nothing else
(no oddness, visited set, record or certificate). It adds a constraint on actual returns and is the step that turns the
obstruction into K14.

**New dynamical content.** The extremal-cell argument A₀ on the actual walk between the two returns: the Truchet arrival
class forces the heading and the turn at the top-right cell of the footprint, and the L L R R rotor cycle then allows at
most two visits there.

**Dependency chain** (existing declarations).

| declaration | role |
|---|---|
| `W` (Returns.lean:55), `step` (Walker.lean:54) | the actual walk; +1 to the current cell's symbol only |
| `exitSide` (Walker.lean:50) | the exit side: the rotor's turn of the heading |
| `turn` (Walker.lean:37), `turnLeft` (Walker.lean:29), `turnRight` (Walker.lean:33) | the turn tables |
| `neighbour` (Lattice.lean:19) | the four neighbours' coordinates |
| `W_succ_cell` (VisitedSet.lean:45), `W_add` (VisitedSet.lean:35) | the move rule; composition |
| `Arrival` (Walker.lean:103), `arrival_initial` (Walker.lean:110), `arrival_run` (Walker.lean:136) | heading class |
| `entryB` (Symbols.lean:75), `oddColour` (TruchetTiles.lean:48) | entry sides by colour |
| `rotorOf` (Symbols.lean:34) | the L L R R rotor of a symbol |
| `exists_least_nat` (FiniteCycles.lean:27) | the first visits to c in [a, b) |
| `W_returnTime` (Returns.lean:186), `returnTime_lt_of_lt` (BoundedReturns.lean:72) | the two return states, T i < T j |
| `returns_field` (ReflectionReturns.lean:92), `changedField_zero` (AdmissibleChange.lean:300) | δ = 0 ⇒ equal fields |
| `historyParity` (DecisionDomains.lean:269) | the labels as counter parities |

**Proof outline** (Appendix A.5–A.6). (1) a := T i < b := T j, both states at cell (0, 0) heading north
(`W_returnTime`). (2) If all labels agreed, δ = fun _ => 0 and σ_j = σ_i (`returns_field`, `changedField_zero`), so the
states would have equal symbols. (3) A₀ at (a, b) contradicts (2); A₀ is (3a) the footprint list and its top-right cell,
(3b) the forced heading and turn at each visit (`Arrival`, the move rule, the turn tables), (3c) VISITS and the
three-value rotor table. **Bounded**: two colours × four headings × two rotors of case analysis, Nat induction for
VISITS, a maximum over a finite list. **First unresolved step**: none mathematically — every step has a complete paper
argument. The first step that needs new Lean infrastructure is (3a), the top-right cell of a finite nonempty list of
cells (a lexicographic maximum, without Mathlib); the second is VISITS (no existing statement; `prefix_invariant` is the
lap itinerary's version).

**Labelled consequences** (not further recommendations): COR-FIELDS (no two returns share a full symbol field, from A₀);
COR-BRIDGE (the assembly of §1); COR-DET (= C2, from REC and the bridge); K10 for every distinct collision (REC makes δ
≠ 0) and K12 (from A₁). Recorded only conditionally and NOT inferred here: `bounded_representative`
(BoundedReturns.lean:266) returns a representative with the same full symbol field, so a kernel-checked COR-FIELDS would
identify it with the return itself; the commission forbids inferring a bound on the actual return index from the
representative bound, and no such bound is stated or used in this report.

## §5 Scope and stop line

The adopted M2 construction and the M1 reading are continued within their recorded scope; no read interface, oracle
question or contract is introduced, and none of the C2 modules is touched. Everything is symbolic: no trajectory, search
or candidate was evaluated, no stage field, lap, return time or label was computed, and no example appears. Not claimed:
determination or non-determination at any input or on R; the existence or non-existence of two distinct odd returns with
equal permitted data; reachability of any certified alternative; a bound on any actual return index; equality of full
walker states from equal permitted data (§2 derives the opposite, distinct full symbol fields at distinct returns, as a
PAPER DEDUCTION). The commission's stop list holds: no Lean implementation, concrete trajectory or candidate evaluation,
synthetic example, Golly, extraction, empirical run, U1 implementation, selector integration into M6/M7, residual
elimination or Addendum 4.

## §6 Verification

* **Probe** (`#check` only; `import TurmiteLean.Parity.All`, comments, `open TurmiteLean TurmiteLean.Parity in #check`
  forms; no `theorem`, `lemma`, `example`, `def`, `instance` or proof term; run as `lake env lean <scratch probe>` from
  inside the repository): item-1 probe, 14 `#check @` (20:53:20–20:53:24, exit 0); run 1 `probe_v1.lean`, 101 `#check @`
  and 8 propositions (21:18:29–21:18:33, exit 0, no error or warning); run 2 `probe_final.lean`, 94 `#check @` and the
  same 8 propositions (21:29:11–21:29:15, exit 0, no error or warning line); final run `probe_final2.lean`, 90
  `#check @` — exactly the declarations this report cites with a file:line, four names having left with a dropped
  appendix paragraph — and the same 8 propositions (21:37:36–21:37:39, exit 0, no error or warning line).
* **Citation check** (`citation_check.py`, adapted from the previous agent's): every backticked span outside fenced code
  resolves to a declared Lean name or a field, a path, a command or an allow-listed word; every file:line citation is
  the declaration line of the cited name; the cited-with-line set equals the final probe's Part 1. Runs: on drafts at
  21:26:40 (FAIL: the checker's single-space citation pattern missed citations broken across a line and `cp` was not
  allow-listed — checker defects, fixed — and two scratch files were not yet written), 21:27:02 (FAIL: the same two
  files; two citations of files with a digit in their names were not yet examined, a letters-only file pattern, widened
  before the next run) and 21:29:00 (FAIL: only the not yet written output file; 108 file:line citations of 94 names,
  all on their declaration lines); on the finished text at 21:37:04 (FAIL: 90 cited-with-line names against the probe's
  94 — the probe was rerun with exactly the 90); the run on the text as placed, and its result, are recorded in the
  commit message.
* **Preservation.** Before any write (20:31:18–20:31:21): 477 archive files and 4,685 tracked files OK. After the record
  and the append (21:32:59–21:33:02): archives 477 OK, 0 failures; tracked 4,684 OK and exactly one failure,
  `docs/m6_c2_recovery_report.md`, whose first 34,164 bytes are `cmp`-identical to the baseline blob (append-only). The
  final check after the report was placed and the commit are recorded in the commit message.
* **Not run**: `scripts/verify_parity.sh` and `scripts/verify.sh` (in the repository or on a replica), `lake build`, any
  evaluation of the walk, a search, a candidate or a stage field. No evidence directory was created.

## §7 The previous agent's anchoring sentence, checked against the transcript

Source: the byte copy of the m6-c2-recovery agent's original transcript (4,541,807 bytes, sha256 1be615d3…a546), read
with `transcript_count.py` and `transcript_clauses.py` (`python3 -I`). The commands as submitted are the records'
`wireToolInputs` (the content blocks carry them with the leading `cd … &&` stripped: 127 of 179 differ by exactly that).
(1) "carried exactly one" — FALSE as a universal: 178 messages, 177 with one, one with two; 179 Bash calls (the
hand-back said "about 174"). (2) the leading `cd` — CONFIRMED, 179 of 179 (127 into the repository, 52 into its scratch
`c2_recovery` or below). (3) `git -C /Users/liamwelsh/Claude/turmite-lean` — CONFIRMED: 56 invocations at a command
position (heredoc bodies stripped), all of that form; one textual occurrence inside a double-quoted `echo` clock line is
not an invocation. (4) the toplevel check before `git add` and `git commit` — CONFIRMED for both. (5) `python3 -I` —
CONFIRMED: 39 invocations at a command position, all with `-I`, and 3 `subprocess.run(['python3', '-I', …])` in Python
bodies. Outside the sentence: the second call of the two-call message wrote a scratch clock line with the time "22:33:21
UTC", which no `date -u` had produced (the append's `date -u` printed 22:33:09); a later command (record stamped
22:33:19) rewrote it to 22:33:09 in the scratch clock, and the repository report uses 22:33:09. The orchestrating
session's audit (`orchestrator_transcript_audit.txt`) reports the same message, 179 Bash calls and the same 127/52
split.

## Clock (GMT, 2026-11-10, from `date -u`)

| step | time |
|---|---|
| brief and commission read, scratch created; preflight; baseline | 20:30:31; 20:30:37–20:30:59; 20:31:18–20:31:21 |
| record written / verified after placement | 20:32:48 / 20:33:09 |
| reading | 20:33:41–20:48:52 |
| item 1: transcript count; drafted; probe | 20:47:29; 20:52:26; 20:53:20–20:53:24 |
| item 1: checked (2nd run); appended; prefix verified | 20:55:00; after 20:55:25; 20:55:57 |
| first pass finished; sketches opened; reconciliation written | 21:08:49; 21:08:59; 21:13:31 |
| probe run 1; report drafting | 21:18:29–21:18:33; from 21:19:26 |
| probe runs 2 and 3 (final) | 21:29:11–21:29:15; 21:37:36–21:37:39 |
| citation-check runs; preservation after the writes | 21:26:40, 21:27:02, 21:29:00, 21:37:04; 21:32:59–21:33:02 |
| report placed; commit | (see the commit message) |

## Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable
5.2 session. Citation check result: see §6; the run on the text as placed is recorded in the commit message
(`citation_out.txt`, in this agent's scratch).

## Appendix A — the paper deductions, complete

Throughout: W n := `W blank n` (or `W σ₀ n` in A.5), cell n, heading n, symbols n its fields; C_k := the counters at T
k; e₁ x, e₂ x := the two entry sides `(entryPair (oddColour x)).1/.2` (`entryPair` (Symbols.lean:84)).

**A.1 Bridge and converse.** The chains of §1 are complete as stated; the only orientation steps are `symm` (hrot) and
`funext` over `Bool`-valued equalities (hV). The converse's rotor step: o c = rotorOf (σ_i c)
(`actualRotorOracle_eq_lapIter`) = rotorOf (σ_j c) (hrot c, symm) = rotorOf ((W (T j)).symbols c)
(`W_returnTime_symbols`).

**A.2 Label difference versus field, route L.** τ₁ := (`stageCertificate` blank _ i).τ and τ₂ := … j.τ satisfy cross
consistency and arc constancy for `tiling` σ_i resp. σ_j, the cell equation for σ_i resp. σ_j, and the origin labels
`originIter` i 0 resp. j 0 (the `Certificate` fields). If σ_j = σ_i, rewrite τ₂'s arc and cell hypotheses by it;
`originIter_eq` gives originIter k 0 = 0 + natParity k, equal for i % 2 = j % 2. `labels_unique` gives τ₁ = τ₂, and
`stageCertificate_eq_history` identifies τ₁ q = λ_i q and τ₂ q = λ_j q, so δ = 0. The converse direction and the mask
statement are as in §1: if M is empty, changedField σ_i δ = σ_i (`changedField_of_not` at every cell); if x ∈ M,
changedField σ_i δ x = flip0 (σ_i x) ≠ σ_i x (`changedField_of` (AdmissibleChange.lean:111); flip0 complements the
parity).

**A.3 K1–K9.** K1: `visited_mono_le` (VisitedSet.lean:108) gives V(T i) ⊆ V(n) ⊆ V(T j) for T i ≤ n ≤ T j, and both ends
are D (`W_returnTime_visited`, hV). K2: `head_visited_upto_return` (0 < T j as j ≥ 1) gives cell n ∈ V(T j) = D for n ≤
T j; `W_visited_iff` at T i turns "cell n ∈ V(T i)" into an earlier occupation. K3: an origin encounter heading north at
a time of [T i, T j] is a return (`returns_complete` (Returns.lean:255)), returns are strictly increasing
(`returnTime_lt_of_lt`), and `no_return_between` (Returns.lean:240) excludes others; `counters_axis_returnTime`
(History.lean:117) gives C_k axisEdge = k. K4: V_k = V(T k) = D by K1; V_{k+1} = lapVisited σ_k V_k (`visitedIter_succ'`
(Returns.lean:117)) marks exactly the cells with 0 < vc_k x (`lapVisited` (Lap.lean:88)), which are the cells of the
origin curve (`gammaCell_iff` (Companions.lean:43)), so they lie in V_{k+1} = D. K5: W (T j) = run (T j − T i) (W (T i))
(`W_add`); `counters_eq_moves` (History.lean:34) gives C_j q = C_i q + Δ_q with Δ_q the countP of `crossesAt` over the
interval; in Fin 2, ⟨C_i q % 2⟩ + ⟨(C_i q + Δ_q) % 2⟩ = ⟨Δ_q % 2⟩. Lap form: C_k = countersIter k blank zeroCounters
(`W_returnTime_counters` (Returns.lean:207)), and each lap adds `gammaIndicator` (Lap.lean:59) σ_k q
(`countersIter_succ'` (Returns.lean:123), `lapCounters` (Lap.lean:98)). K6: σ_{k+1} = lapSymbols σ_k (`lapIter_succ'`
(Returns.lean:112)), lapSymbols σ x = σ x + increment (visitCount σ x) (`lapSymbols` (Lap.lean:84)), and in Fin 4
increment a + increment b = increment (a + b). K7: by K6 the claim is rotorOf (s + increment N) = rotorOf s iff (N % 4 =
0) or (N % 4 = 1 and s even) or (N % 4 = 3 and s odd): the sixteen cases s ∈ {0, 1, 2, 3}, N % 4 ∈ {0, 1, 2, 3} of the L
L R R table. K8: `parity_add` (Symbols.lean:45) and K6 give parity (σ_j x) = parity (σ_i x) + natParity N_x;
`returns_field` and `parity_changedField` (AdmissibleChange.lean:125) give parity (σ_j x) = parity (σ_i x) + δ⟨x, e₁⟩ +
δ⟨x, e₂⟩; cancel and use `changeMask_iff` (AdmissibleChange.lean:89). K9: the classification's admissible δ vanishes on
every side of every cell of GammaCell σ_i, of GammaCell (lapSymbols σ_i) = GammaCell σ_{i+1} (`lapIter_succ'`) and of
CompanionCell σ_{i+1} (the fields of `AdmissibleChange`); a cell of M has δ⟨x, e₁⟩ ≠ δ⟨x, e₂⟩, so it is in none of them;
`gammaCells_succ_subset` (DecisionDomains.lean:90) at i + 1 puts every cell of the origin curve of σ_{i+2} in GammaCell
σ_{i+1} or CompanionCell σ_{i+1}; `gammaCell_iff` turns "not a cell of the curve" into vc = 0. The j-side statement is
the same argument for the classification of (j, i) (hV.symm, hrot reversed, hrec.symm; δ is symmetric).

**A.4 K10.** δ ≠ 0 gives σ_j ≠ σ_i (§1), hence some x ∈ M (A.2). N_x is odd (K8) and vc_i x = vc_{i+1} x = vc_{i+2} x =
0 (K9), so j ≥ i + 3 and Σ_{k=i+3}^{j−1} vc_k x is odd: the range is nonempty (j ≥ i + 4) and some term is odd, hence
equal to 1 (`visitCount_cases` (Lap.lean:79)).

**A.5 A₀ and A₁.** Let a < b, cell a = cell b, heading a = heading b. F := the list of cell (a + k), k < b − a
(nonempty). c := an element of F with the largest second coordinate and, among those, the largest first coordinate. By
`neighbour`, the north neighbour (c.1, c.2 + 1) and the east neighbour (c.1 + 1, c.2) are not in F. Move rule (`step`,
`W_succ_cell`): cell (n + 1) = neighbour (cell n) (heading (n + 1)), heading (n + 1) = exitSide (W n). (i) Exit at a
visit n ∈ [a, b) to c: cell (n + 1) ∈ F if n + 1 < b, and cell (n + 1) = cell b = cell a ∈ F if n + 1 = b; so the exit
side is south or west. (ii) Heading at the visit: `Arrival` holds at every time (`arrival_initial`, `arrival_run`); by
`entryB` and `oddColour` the heading is north or south at an even cell, east or west at an odd cell. If n > a, cell (n −
1) ∈ F and cell n = neighbour (cell (n − 1)) (heading n): heading south would make cell (n − 1) the north neighbour of
c, heading west its east neighbour, both excluded. If n = a, apply the same to time b: heading b = heading a, cell b = c
and cell (b − 1) ∈ F (b − 1 ≥ a). So the heading is north (even c) or east (odd c). (iii) Turn (`turnLeft`,
`turnRight`): from north, left gives west and right gives east; from east, left gives north and right gives south. With
(i): the rotor read at c is left at an even cell and right at an odd cell, at every visit in [a, b). (iv) Counting: by
`step` only the current cell's symbol changes, by + 1; if n₁ < n₂ < n₃ were three visits to c in [a, b) taken
consecutively (`exists_least_nat`), the symbols read would be s, s + 1, s + 2 for s := symbols n₁ c, which never share a
rotor (s = 0: L L R; 1: L R R; 2: R R L; 3: R L L), against (iii). So there are m ∈ {1, 2} visits and symbols b c =
symbols a c + m ≠ symbols a c: A₀. (v) If the rotor fields at a and b agree, m = 2 is impossible (`rotorOf_add_two`
(Symbols.lean:54), `switchRotor_ne` (Symbols.lean:63)), so m = 1 and rotorOf (s + 1) = rotorOf s forces s even
(`rotorOf_add_one` (Symbols.lean:58)): A₁, with s = 0 at an even and s = 2 at an odd top-right cell. The other corners:
the same steps with the excluded neighbours (north, west), (south, east), (south, west) give forced rotors right/left,
right/left, left/right at even/odd cells, hence the same conclusion with s = 2/0, 2/0, 0/2. The attack list of the
orchestrating session's sketch (the visit at time a, the last visit, c = cell a, small b − a — b = a + 1 is impossible
by `neighbour_ne` (VisitedSet.lean:55) — a = 0, the colour, direction and Int conventions, the untouched symbol between
visits, the maximum without Mathlib) was worked through; no step failed (`reconciliation.md`).

**A.6 C1–C3.** C1 (REC): at a := T i < b := T j both states have cell (0, 0) and heading north (`W_returnTime`). If
every label agreed, δ = fun _ => 0, and `returns_field` with `changedField_zero` gives σ_j = σ_i, so the states have
equal symbols, against A₀. (Sharper: A₁ gives c with parity flipped; `history_cell_equation` (History.lean:139) at i and
j gives δ⟨c, e₁⟩ + δ⟨c, e₂⟩ = 1.) C2: (⇐) equal indices give equal labels; (⇒) a distinct pair with a common package has
hrot (bridge), so C1 gives an e with λ_{j₁} e ≠ λ_{j₂} e, refuting `DeterminedByData` at that e. C3: K1–K11 for the
collision, K12 from A₁ at all four corners with K8, K13 from A₀ and C1.

## Appendix B — the proposed statements, verbatim from the final probe

Inputs: the text after `#check` in `probe_final2.lean` (each preceded by `open TurmiteLean TurmiteLean.Parity in`);
printed types from `probe_final2_out.txt` (run 21:37:36–21:37:39, exit 0), shown for REC and A0. REC is the recommended
theorem; A0, A1 and VISITS are steps of its proof; COR-FIELDS is a labelled consequence. COR-BRIDGE (the assembly of
§1), COR-DET (= C2) and K10 also elaborated in the same run; their texts are in the scratch probe. None is proved here.

**REC (the recommended statement): two distinct returns with equal full rotor fields have a label difference**
```lean
(∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i j : Nat), i < j →
  (∀ x, rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x)) →
  ∃ e : LatticeHalfEdge, historyParity σ₀ hb i e ≠ historyParity σ₀ hb j e : Prop)
```
printed:
```
∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i j : Nat),
  i < j →
    (∀ (x : Cell), rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x)) →
      ∃ e, historyParity σ₀ hb i e ≠ historyParity σ₀ hb j e : Prop
```
**A0 (proof step, new): the walk never repeats its (symbols, cell, heading) state**
```lean
(∀ (σ₀ : SymbolField) (a b : Nat), a < b → (W σ₀ a).cell = (W σ₀ b).cell →
  (W σ₀ a).heading = (W σ₀ b).heading → (W σ₀ a).symbols ≠ (W σ₀ b).symbols : Prop)
```
printed:
```
∀ (σ₀ : SymbolField) (a b : Nat),
  a < b →
    (W σ₀ a).cell = (W σ₀ b).cell → (W σ₀ a).heading = (W σ₀ b).heading → (W σ₀ a).symbols ≠ (W σ₀ b).symbols : Prop
```
**A1 (proof step, new): with equal rotor fields, a cell occupied exactly once, even before, +1 after**
```lean
(∀ (σ₀ : SymbolField) (a b : Nat), a < b → (W σ₀ a).cell = (W σ₀ b).cell →
  (W σ₀ a).heading = (W σ₀ b).heading →
  (∀ x, rotorOf ((W σ₀ b).symbols x) = rotorOf ((W σ₀ a).symbols x)) →
  ∃ c : Cell, (W σ₀ b).symbols c = (W σ₀ a).symbols c + 1 ∧ parity ((W σ₀ a).symbols c) = 0 ∧
    (List.range (b - a)).countP (fun k => decide ((W σ₀ (a + k)).cell = c)) = 1 : Prop)
```
**VISITS (proof step, new infrastructure): the symbol of a cell after an interval**
```lean
(∀ (σ₀ : SymbolField) (a n : Nat) (c : Cell),
  (W σ₀ (a + n)).symbols c = (W σ₀ a).symbols c +
    increment ((List.range n).countP (fun k => decide ((W σ₀ (a + k)).cell = c))) : Prop)
```
**COR-FIELDS (consequence of A0 at returns): no two returns share a full symbol field**
```lean
(∀ i j : Nat, lapIter i blank = lapIter j blank → i = j : Prop)
```

## Correction 1 (2026-11-10, appended by the m6-return-separation milestone): the statement about Bash calls per message in the provenance paragraph

The two sections below were appended by the follow-up milestone (branch `lean/m6-return-separation-2026-11-10`; its
commission is recorded in `docs/m6_return_separation_instruction_verbatim.md`); every byte above them is unchanged.

Claimed (provenance paragraph, lines 35–36): "Anchoring, to this agent's knowledge (the orchestrating session's
transcript audit supersedes this statement): this agent issued 0 assistant messages with more than one Bash call; …".
The original transcript shows otherwise. Counted here, with this milestone's own script (`python3 -I`; `tool_use` blocks
grouped by `message.id`, the submitted command text read from `wireToolInputs`), on a byte copy of it supplied by the
orchestrating session (4,756,401 bytes, sha256 c7a13a565a60ac7c490b7f735131c32d0c47e273a8aadd20397ebd8fa0a3b1ce): 187
Bash calls and one `SubagentHandback` (the hand-back, after the commit), no other tool; 186 assistant messages carry
Bash calls, 185 of them one each and ONE two — `msg_011CguuCAPTDV4yUT4mreexu`, its two calls stamped 2026-11-10
20:45:16.707 and 20:45:17.189 GMT, both read-only `sed -n` reads of
`docs/m6_c2_recovery_evidence/theorem_statements.txt`, each submitted beginning with the `cd` into the repository
(results at 20:45:18 GMT, neither an error). The exception was first found by the orchestrating session's review and
relayed to the author on 2026-11-10; it is re-checked here against the transcript copy, and these counts agree with that
review's. Withdrawn: "0 assistant messages with more than one Bash call". Stands, re-examined here on the submitted
text: all 187 commands begin with `cd` into the repository or into that agent's scratch directory; the 48 `git`
invocations at a shell command position and the 2 inside a quoted `$(…)` (heredoc bodies and other quoted text excluded)
are all `git -C /Users/liamwelsh/Claude/turmite-lean …`, and the one `git add` and the one `git commit` each follow
`rev-parse --show-toplevel` in the same command; the 65 `python3` invocations at a command position are all
`python3 -I`; no tool other than Bash precedes the hand-back. Commands issued by Python scripts inside heredoc bodies
were not examined. Nothing else in the report depends on the sentence.

## Correction 2 (2026-11-10, appended by the m6-return-separation milestone): the duration of an interval with a fixed visited set (§3)

Claimed (§3, lines 194–196): "It stops where an invariant separating two odd returns with the same visited set and rotor
field would be needed: nothing here bounds how many laps can keep the visited set fixed, and the extremal-cell argument
constrains each interval but excludes none." Withdrawn: the unqualified clause "nothing here bounds how many laps can
keep the visited set fixed". Recorded instead, as a **PAPER DEDUCTION** from A₀ (§2, Appendix A.5) and confinement: for
two returns i < j of a block-aligned start with the same finite visited set D, m = |D|,

T_j − T_i < 2·m·4^m.

Each step was re-derived here. (1) The inclusive interval [T_i, T_j] contains T_j − T_i + 1 times; by A₀ any two of them
with the same head cell and heading have different symbol fields, so their core states (symbols, cell, heading) are
pairwise distinct. (2) Confinement: the visited set is D throughout the interval (K1: `visited_mono_le`
(VisitedSet.lean:108) between the visited sets D at T_i and at T_j); the head cell at every time of the interval lies in
D (K2: `head_visited_upto_return` (BoundedReturns.lean:189), with T_j > 0 by `returnTime_lt` (Returns.lean:96)); a cell
outside D is unvisited at T_j, hence at every earlier time (`unvisited_of_le` (VisitedSet.lean:114)), and keeps its
start symbol (`unvisited_symbols_start` (VisitedSet.lean:80)), so the symbols outside D are fixed on the interval. (3)
`Arrival` (Walker.lean:103) holds at every time (`arrival_initial` (Walker.lean:110), `arrival_run` (Walker.lean:136))
and permits two headings per head cell — vertical at an even cell, horizontal at an odd one — so at most m · 2 · 4^m
core states are available (a cell of D, one of its two headings, the symbols on D), and T_j − T_i + 1 ≤ 2·m·4^m. Each
lap has positive length (`returnTime_lt`), so j − i ≤ T_j − T_i: how many laps can keep the visited set fixed IS bounded
by a function of |D|. This is not the old representative bound and is not yet a kernel-checked counting theorem:
`bounded_representative` (BoundedReturns.lean:266) bounds the time of a representative return with the same full symbol
field, not the duration between two returns; the counting step (an injection of the times into a finite set of core
states) is not formalised; and when this report was written A₀ was itself a PAPER DEDUCTION (its kernel-checking is the
subject of the follow-up milestone: see `docs/m6_return_separation_report.md`). Stands: the rest of §3 — an invariant
separating two odd returns with the same visited set and rotor field is still what the positive route needs; the bound
limits durations and excludes no collision; K14 remains a CANDIDATE; nothing here asserts determination or
non-determination. Attribution: the bound was pointed out by the orchestrating session's review and is recorded by the
author's commission; re-derived here.
