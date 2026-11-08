# Finite C2 comparison of a generated candidate against a captured observation (correspondence report)

Status: **COMPLETE within its bounded scope** (written 2026-11-08 from about 21:46 GMT). Four new modules, **138 named
declarations (110 theorems, 24 definitions, 2 structures, 2 inductive types)**, kernel-checked by the verifier's only
run (`verify_parity: PASS`). **Every commissioned target closed as stated or in a stronger form**; nothing was
weakened (the shapes that differ from the brief are listed in §Edits and deviations). The finite core is axiom-free or
depends on `propext` only (the footprint of the reviewed decoder `tableSymbols`); exactly the M1 boundary `c2ReadsOf`
and its two users `c2Compare` and `c2Observe` depend on `[propext, Classical.choice, Quot.sound]` (§B).

Provenance. Commission received by the orchestrating session about 20:11 GMT and saved at 20:13:57; the dedicated
branch `lean/m6-c2-comparison-2026-11-08` was created by the orchestrating session at 20:27:54 GMT from
`545fdbcc78a0096d67e533f1cbc33d1f7b7dc0e1` (the agent ran no branch command). This agent's preflight, 2026-11-08
20:44:30 GMT: toplevel `/Users/liamwelsh/Claude/turmite-lean`, HEAD `545fdbcc78a0096d67e533f1cbc33d1f7b7dc0e1` on the
branch, the unfiltered porcelain exactly 17 lines, all `??` (`backups/` and sixteen `docs/postrelease_*`; 1,514 with
`--untracked-files=all`; 4,588 tracked files), `lean --version` 4.34.1 inside the repository, the three destinations
absent. The verbatim record `docs/m6_c2_comparison_instruction_verbatim.md` was written at 20:45:57 and placed with
one `cp` at 20:46:10 GMT (its 83-line tail is byte-identical to the commission file, sha256 c0019364…). Protected
trees: this agent never read, listed, wrote or ran anything in `/Users/liamwelsh/Claude/vant-hunts` or
`/Users/liamwelsh/Claude/Turmites`. Toolchain: every `lake`/`lean` ran from inside the repository (or a replica with
the repository's `lean-toolchain`); no `lake -d`, no `elan`, `~/.elan` untouched. Anchoring: one Bash call per
message; every command began with `cd` into the repository or this agent's scratch directory; every git command was
`git -C /Users/liamwelsh/Claude/turmite-lean …`, with `rev-parse --show-toplevel` checked in the same command before
`git add` and before `git commit`.

Scope (the commission's words). The adopted M2 construction is continued within its recorded scope. M1 is used only in
its established sense of individual pointwise stored-field or domain reads: the decisions `R.F0 x`, `R.F1 x` and
`R.erase.PiDom x`, and the guarded read `R.π ⟨x, h⟩` inside that domain, all inside `c2ReadsOf`. This remains a
mathematical operational model until U1 is resolved: the public R-dependent wrapper is not claimed executable merely
because its list processing is computable. Everything is symbolic: no trajectory or concrete candidate is evaluated,
and no synthetic witness, Golly run, extraction or validation rerun is involved. The comparison adds no external
question and regenerates no transcript. The correctness theorems are conditional on input authenticity; the checker is
not an authenticity test for arbitrary R. Not done here: no fold of the checker over the candidate population, no
candidate labels, no Λ, no procedure P, no achievement (c), no determination or non-determination claim on R, no
parity recovery, no residual elimination, no Addendum 4, no `arcsAtt` integration and no complete stored-record
construction.

Modules (in dependency order): `TurmiteLean/Parity/C2Reads.lean` (items 1, 2, 6: the M1 boundary and the read events;
133 lines, 13 declarations), `C2Core.lean` (items 1, 2, 4: the finite core, the executed-read account, exactness and
determinism; 675 lines, 66), `C2Compare.lean` (items 3, 4: the public wrapper, the composition with the observer, fuel
and stability, footprint determinism; 711 lines, 45), `C2Correctness.lean` (item 5: exact compatibility; 369 lines,
14).

## A. Finite computation

**The four comparisons** are Boolean list operations over computed data only (`C2Core.lean`):
* `c2RotorsOk F rotors := rotors.all (fun p => decide (p.2 = rotorOf (tableSymbols F p.1)))` — the CAPTURED input
  rotors against the candidate's decoded rotors, over the captured rotor list (no record read, no oracle question);
* `c2F0Ok I F r₁ := (traceCountOne r₁).all (fun x => decide (I.f0 x = tableExchanged F r₁ x))` — F0 against the
  computed exchange decision of the ORIGINAL table, on the first count-one list;
* `c2F1Ok I F₁ r₂ := (traceCountOne r₂).all (fun x => decide (I.f1 x = tableExchanged F₁ r₂ x))` — F1 against the
  computed exchange decision of the computed LAP table, on the second count-one list;
* `c2PiOk I F pi := pi.all (c2PiCheck I F)`,
  `c2PiCheck I F x := match I.pi x with | none => true | some v => decide (v = parity (tableSymbols F x))` — the
  stored π against the parity of the ORIGINAL table, over the generated Π list, with the guard: outside the Π-domain
  the clause is vacuously true and nothing is read or substituted.

The exactness theorems `c2RotorsOk_iff`, `c2F0Ok_iff`, `c2F1Ok_iff`, `c2PiOk_iff` state each Boolean as its clause for
an arbitrary read shape `I : C2Reads`.

**Evaluation policy: collect-all, made explicit as a construction.** `c2Core I rotors F r₁ F₁ r₂ pi` first COLLECTS
the three ordered read lists — `c2ReadsF0 I 0 (traceCountOne r₁)`, `c2ReadsF1 I 0 (traceCountOne r₂)`,
`c2ReadsPi I 0 pi`, at every generated position — and only then decides, by
`c2Verdict rotors F r₁ F₁ r₂ readsF0 readsF1 readsPi`, which receives the collected events and the computed geometry
and NO read shape: each stored-record verdict is computed from the recorded answers by `C2Read.check` (F0 answer
against `tableExchanged F r₁`, F1 answer against `tableExchanged F₁ r₂`, guarded π value against
`parity (tableSymbols F x)`, a domain decision passing by itself). `c2Core_eq_verdict` (`rfl`) records the two phases;
`c2Core_f0Ok`, `c2Core_f1Ok`, `c2Core_piOk`, `c2Core_rotorsOk` prove that the decided Booleans ARE the direct
comparisons, so `c2Core_accepted_iff` (acceptance ⇔ all four) holds exactly. Why collect-all: the account is then a
function of the generated lists and the read shape alone, never of the order of the comparisons or of a first
mismatch; the verdict cannot use an answer that is not recorded, because `c2Verdict` has no access to a read shape;
and the account lists the executed reads, not a potential list — every listed read is consumed by the verdict.

**The executed-read account.** `C2Read` has four constructors: `f0 k x b`, `f1 k x b`, `piDom k x b` and `pi k x v` —
which comparison, the generated position k (0-based in its own list), the cell, the answer used. The counting
convention: one event per F0 read, per F1 read, per Π-domain decision and per guarded π value read; NO event for the
rotor comparison (it reads the captured list). `c2PiReadsAt I k x` is `[piDom k x false]` outside the domain and
`[piDom k x true, pi k x v]` inside it. Proved: every read at its generated position with the answer used
(`mem_c2ReadsF0`, `mem_c2ReadsF1`: the n-th cell at position k + n; `mem_c2ReadsPi`, indexed, both directions),
`c2ReadsF0_cells`, `c2ReadsF1_cells`, the recorded answers are the shape's (`c2ReadsF0_agrees`, `c2ReadsF1_agrees`,
`c2ReadsPi_agrees`, `c2Core_reads_agrees`), every read in its generated finite domain (`c2Core_reads_mem`), π values
read only inside R's own domain (`c2ReadsPi_pi_in_dom`), each value preceded at its position by its own positive
domain decision (`c2ReadsPi_pi_guarded`), recorded domain decisions are R's own (`c2ReadsPi_piDom_decision`), the
exact count (`c2Core_reads_length`: |L1| + |L2| + |Π| + |{x ∈ Π inside the domain}|) and the bound
(`c2Core_reads_length_le`:
|L1| + |L2| + 2·|Π|), and determinism on the recorded reads (`c2ReadsF0_det`, `c2ReadsF1_det`, `c2ReadsPi_det`,
**`c2Core_det`**: a shape agreeing with every recorded read gives the same verdicts AND the same account).

**Genericity and footprint.** The core is generic over `I : C2Reads` only so that these theorems can be stated; it
takes no record, oracle, index, period, history, certificate or proof (printed signatures, `operational_purity.txt`
Part 5). Purity probe: `c2ReadsF0`, `c2ReadsF1`, `c2PiReadsAt`, `c2ReadsPi`, `C2Read` and its constructors,
`C2Read.cell`, `C2Reads`, `C2Evidence` (with `C2Evidence.accepted`), `C2Outcome` and its projections depend on no
axioms; `c2RotorsOk`, `c2F0Ok`, `c2F1Ok`, `c2PiCheck`, `c2PiOk`, `C2Read.check`, `c2Verdict`, `c2Core` on `[propext]`
only — the footprint of the reviewed decoder `tableSymbols` (directly or through `tableExchanged`, both `[propext]`).

**The wrapper** `c2Compare R obs F fuel` (`C2Compare.lean`) matches the captured observation FIRST:
`.exhausted _ => .observationIncomplete obs F` (an incomplete INPUT; no geometry is computed). On
`.completed _ rotors _` it runs the reviewed `tableFossilPipeline F fuel` and propagates its three failure branches
verbatim (`firstIncomplete`, `secondIncomplete`, `fossilsIncomplete`, with exactly the pipeline's traces, lap table,
sites and receipts); only on `.complete r₁ F₁ r₂ sites rs pi` is the core run, on the record's own reads `c2ReadsOf R`
and the CAPTURED `rotors`, giving `.accepted` or `.rejected` with the source geometry and the evidence. The six branch
equations are proved (`c2Compare_of_exhausted` … `c2Compare_of_complete_rejected`), with the outcome specs in both
directions (`c2Compare_accepted_spec`, `c2Compare_rejected_spec`, `c2Compare_observationIncomplete_spec`,
`c2Compare_firstIncomplete_spec`, `c2Compare_secondIncomplete_spec`, `c2Compare_fossilsIncomplete_spec`; the reviewed
`tableFossilPipeline_*Incomplete_spec` theorems describe the propagated evidence), `c2Compare_incomplete_iff`,
`c2Compare_definitive_iff`, `c2Compare_exclusive` and `c2Compare_reads_of_incomplete` (incomplete branches perform no
comparison read). The composition `c2Observe R o ov fuel₀ F fuel := c2Compare R (observation R o ov fuel₀) F fuel`
passes the two oracles to the reviewed observer only.

## B. M1 reads

**Every operation using classical pointwise record access** (item 6) lies inside the single definition `c2ReadsOf`
(`C2Reads.lean`), the only declaration under `open Classical in` in the four modules:
1. `decide (R.F0 x)` — the F0 read, made at each cell of the first count-one list;
2. `decide (R.F1 x)` — the F1 read, at each cell of the second count-one list;
3. `if h : R.erase.PiDom x` — the Π-domain decision, at each cell of the generated Π list;
4. `R.π ⟨x, h⟩` — the stored-value read, made ONLY in the positive branch of 3, with the decision's own proof `h`
   (outside the domain the read returns `none`: no out-of-domain read and no substituted parity).

M1 interpretation (audit report §1, reading M1): each is "a read of a predicate decided classically, exactly as the
reviewed `rotorLookup` … decides `R.Material x`" — an individual pointwise stored-field read (1, 2, 4) or domain read
(3), at a cell generated by the finite computation. No equality of two records or of two oracle functions is decided,
and no global proposition (`RealisesArcs`, oracle correctness, `CriterionLists`, connectivity) is decided anywhere:
the source blocks of all operational definitions contain none of these names (correspondence check (a)). The boundary
is never a free argument: `c2Compare` and `c2Observe` take no `C2Reads` and instantiate the read shape from R itself.
Inherited, not new: `c2Observe` calls the reviewed `observation`, whose own classical reads are `R.Material x` (in
`rotorLookupQ`) and `R.erase.NDom u` (in `visitedLookupQ`). Hence `c2ReadsOf`, `c2Compare` and `c2Observe` depend on
`[propext, Classical.choice, Quot.sound]` (expected and documented): **the public R-dependent wrapper is NOT claimed
executable** — its list processing is computable, its record reads are not (U1, §E).

**The finite core, audited separately**: no classical decision, no choice of answers. Its definitions (`c2RotorsOk`,
`c2F0Ok`, `c2F1Ok`, `c2PiCheck`, `c2PiOk`, `c2ReadsF0`, `c2ReadsF1`, `c2PiReadsAt`, `c2ReadsPi`, `C2Read.check`,
`c2Verdict`, `c2Core`) are axiom-free or `[propext]` (§A); each `[propext]` one reads `tableSymbols` or
`tableExchanged` or another `[propext]` core definition, and no axiom-free one reads the decoder (correspondence check
(a)); their only record access is through the three read functions of the shape, at the generated cells; their only
decisions are of decidable equalities of `Bool`, `Rotor` and `Parity` values.

**No external question.** `c2Compare_transcript`: `(c2Compare R obs F fuel).transcript = obs.transcript` — the
outcome's transcript is the captured observation's own (`C2Outcome.transcript` projects it), and `c2Compare` has no
oracle argument; the stored reads are `C2Read` events, not `Query` questions, and no new question type exists.
`c2Observe_transcript`: the observer's captured external transcript is preserved, not regenerated.

**Footprint determinism, derived in the commission's order** (`c2Observe_det_chain`, same R, from the single
hypothesis `∀ q ∈ (observation R o ov fuel₀).transcript, q.AgreesWith R o' ov'`): (1) equal observations — the
reviewed `observation_det`; (2) equal explorations — read off (1) through `observation_state` (the state each
observation carries); (3) equal generated candidate data — the candidate times and decoded tables of the reviewed
blank replay on E, by `congrArg` over the exploration state (the candidate list depends on E only); (4) equal geometry
per candidate — derived from (3) by mapping the pipeline over the equal (time, table) list (`List.map_map`); (5) equal
comparisons for every table, from (1). No intermediate equality is assumed; `c2Observe_det` and
`c2Observe_det_candidates` are its consequences. In addition `c2Compare_det_reads`: a record R' whose own pointwise
reads agree with every read recorded by the comparison against R gives the same outcome, evidence and account.

## C. Conditional semantic correctness

**The exact guarded π clause** (item 2). `c2PiOk_readsOf_iff` (printed):
`c2PiOk (c2ReadsOf R) F pi = true ↔ ∀ (x : Cell), x ∈ pi → ∀ (hx : R.erase.PiDom x), R.π ⟨x, hx⟩ = parity (tableSymbols F x)`
— the reviewed clause `∀ x ∈ LPi, ∀ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = parity σcandidate x` with LPi the generated
list and σcandidate the decoded ORIGINAL table, exactly: vacuous outside R's domain (`c2PiOk_readsOf_vacuous`), no
substituted value, no out-of-domain read, no stronger membership requirement; independent of the membership proof
(`StoredArcState.π_irrel`, used in the proof: the read's own witness and the clause's arbitrary witness give the same
stored value). The Π-domain identification is DERIVED, never assumed: inside the reviewed C2 proof (step 6 of
`candidateCriterion_reverse`, reached through `candidate_fossils_criterion`), and explicitly as
`c2_piDom_identification` — for an authentic input, once the three PRECEDING comparisons (rotors, F0, F1) pass,
`∀ x, x ∈ pi ↔ R.erase.PiDom x`, through the reviewed `criterion_piDom_iff_record`. The test itself never uses it.

**The comparisons are the reviewed clauses** (no authenticity hypothesis): `c2_comparisons_iff` and its projections
`c2_rotors_iff`, `c2_f0_iff`, `c2_f1_iff`, `c2_pi_iff`, and `c2_evidence_iff` — for a candidate of the reviewed blank
replay on ANY domain list with complete geometry, and one derived odd j with c.1 = T_j: the rotor comparison over any
captured list is the rotor clause at T_j; F0 is the F0 clause at stage j (ORIGINAL table); F1 is the F1 clause at
stage j + 1 (computed LAP table); the guarded π comparison is the π clause of `candidateCriterion_of_observation` at
T_j. `candidate_fossils_symbols` carries the reviewed `candidate_fossils` together with the decoded-table equation
`tableSymbols (tableOfSnapshot c.2) = lapIter j blank` for ONE j (two witnesses identified by `returnTime_inj`), and
`c2_exchange_decisions` the reviewed `tableExchanged_iff` for both closed origin traces. **`c2_criterionLists_iff`**:
acceptance by the core over the captured rotors is exactly the reviewed
`CriterionLists R o j E (traceCountOne r₁) (traceCountOne r₂) pi`, for any record R.

**Exact candidate compatibility** (item 5). Hypotheses of `c2_accepted_iff`, `c2_rejected_iff`, `c2_compatibility`
(and no other): `RealisesArcs R blank i`, `RotorOracleCorrect blank blank_blockAligned i R o`,
`VisOracleCorrect blank blank_blockAligned i R.erase ov` (input authenticity at the blank return i with correct
original-domain oracles), `(exploration R ov fuel₀).queue = []` (completed observation),
`c ∈ (blankReplay (exploration R ov fuel₀).positives).candidates`,
`tableFossilPipeline (tableOfSnapshot c.2) fuel = .complete r₁ F₁ r₂ sites rs pi` (completed candidate geometry). NOT
assumed: anything about j, candidate realisation, full rotor equality, Π-domain equality, compatibility,
`CriterionLists`, any list presentation. Conclusion of `c2_accepted_iff`: ∃ j, j odd, c.1 = T_j, the candidate's
visited set is exactly E (`∀ x, visitedIter j blank emptyVisited x = true ↔ x ∈ E`), equal to the input's
(`visitedIter j blank emptyVisited = visitedIter i blank emptyVisited`), and
`(c2Observe R o ov fuel₀ (tableOfSnapshot c.2) fuel).IsAccepted ↔ RealisesArcs R blank j ∧ RotorOracleCorrect … j R o ∧ VisOracleCorrect … j R.erase ov`
on R's original domains. `c2_rejected_iff`: the same j-conjuncts and `IsRejected ↔ ¬(…)`; `c2_compatibility`: both for
one j, with definiteness. Derivation: `c2_criterionLists_iff` (acceptance ⇔ `CriterionLists`), the reviewed
`candidate_fossils_criterion` (realisation and rotor-oracle correctness at j ⇔ `CriterionLists`, under authenticity
and the visited equality from `visitedIter_eq_of_positives`), the reviewed `visOracleCorrect_of_visited_eq`
(visitedness correctness at j), and `returnTime_inj` (one j). Both directions are genuine: acceptance ⇒ package runs
through the reviewed reverse chain (`candidateCriterion_reverse`, which derives the Π-domain identification), package
⇒ acceptance through `criterion_forward`. **These theorems are conditional on input authenticity; the checker is not
an authenticity test for arbitrary R**: for an inauthentic record `c2Compare` still returns an outcome, about which
nothing is claimed. i and j appear in theorem statements only (j only under ∃), never as operational inputs.

## D. Termination

`c2Compare_exists_fuel`: for a complete observation there is N with every fuel ≥ N definitive (accepted or rejected) —
from the reviewed `tableFossilPipeline_exists_fuel`; the bound is existential inside the proof and no definition
carries a budget (no hidden adequate budget, no per-candidate budget, no second fuel on the core). `c2Compare_stable`:
a definitive comparison is reproduced verbatim at any larger fuel — the reviewed `tableFossilPipeline_stable` gives
the same geometry, hence the same core evidence; `c2Compare_eventually_stable` packages both. An exhausted observation
is definitive at NO fuel (`c2Compare_of_exhausted`, `c2Compare_exhausted_incomplete`): it is an incomplete input,
never a failed comparison. The observer's own termination and stability are the reviewed `observation_terminates` and
`observation_stable`.

## E. Unresolved representation issues

* **U1** (audit report §7.3: "A presented-record representation: finite data with decidable membership … Without it,
  stored-field reads are classical (M1) and no computable procedure exists"): unchanged. The four reads of §B are
  classical; `c2ReadsOf`, `c2Compare`, `c2Observe` are mathematical operational definitions, not executable code.
* **U2** (a decision of `OnGamma` and `OnCompanion` for a known, finitely supported field, "needed to evaluate a
  candidate's record effectively"): the comparison needs no such decision — it consumes the lists COMPUTED by the
  reviewed table tracing (`tableFossilPipeline`: the two count-one lists, the exchange decisions and the Π list, with
  their exact correctness theorems), whose footprint is `[propext]`. No candidate record is evaluated or constructed,
  so U2 in its general wording is not claimed resolved.
* **U3** (the author's acceptance of M2): M2 is continued within its recorded scope; nothing new depends on it beyond
  the reviewed blank replay and table tracing.
* **The stop line**: no definition folds the checker over the candidate population (theorems only quantify `∀ c ∈ …`);
  no candidate labels, no Λ, no procedure P, no achievement (c), no determination or non-determination assertion on R,
  no empirical execution, no residual elimination, no parity recovery, no Addendum 4; no `arcsAtt` integration and no
  complete stored-record construction; `blankLabelSet` untouched (it occurs in no new source). The brief's optional
  `c2_input_candidate_accepted` was deliberately not added (an existence claim about the candidate population).

## Verification

* **Compile rounds** (scratch `rounds.txt`): nine draft rounds, errors in rounds 1, 2, 4 and 5, the full four-part
  draft clean from round 8 (errors fixed: a classical instance cannot be passed through `decide_eq_true_iff` by
  unification — solved by `c2_decide_eq_true_iff`, which takes the decision procedure explicitly; `nomatch …, …`
  parsed as two discriminants; an index-validity proof inside a lambda; `List.filter_cons_of_neg` inferring the wrong
  predicate; an unknown `Bool.true_ne_false`); two rounds in the repository (a docstring reword and two line wraps,
  then a clean rebuild); a deliberate `example : ¬ (0 : Nat) = 0 := by decide` confirmed that errors are reported; the
  tail probe (one error exactly at the inserted line) passed on the full draft and on each placed module; the
  unused-variable linter fires on a probe. `lake build TurmiteLean.Parity.All` exit 0 with no warning; `lake env lean`
  of each new module empty, exit 0.
* **Pre-checks**: the generator's regex finds 138 names, none inside a comment (one docstring line beginning with the
  word "instance" was reworded before placement), no `namespace`/`section`/`end` line inside a comment; `#check @` of
  all 138 names, zero diagnostics; no clash with the 5,565 prior printed signatures or any existing Lean declaration;
  no `sorry|admit|axiom|native_decide|unsafe|implemented_by|if_pos|if_neg|#eval`; `open Classical in` once, before
  `c2ReadsOf`, `Classical` nowhere else outside comments; `rotorLookup` (1 line), `RealisesArcs` (8), `OracleCorrect`
  (17) and `CriterionLists` (1) occur in code only inside theorem blocks of `C2Correctness.lean` (and in its
  docstrings), never in `C2Reads`/`C2Core`/`C2Compare` code; no forbidden token in any operational source block (a
  constructor docstring of `C2Outcome` said "is run" and was reworded); no module imports `All`; transitive import
  closures: `C2Reads` 39, `C2Core` 67, `C2Compare` 162, `C2Correctness` 174 modules.
* **Verifier edits** (§Edits): `sh -n` ok; the historical list has 53 entries equal, in order, to the header list; the
  compile loop has 176 modules.
* **Archives**: the 53 archives (the 52 of the old `historical` list plus `docs/m6_companion_tracing_evidence`), 405
  tracked files, no untracked entry inside them; `shasum -a 256 -c` against the orchestrator's list: 405 OK before the
  rehearsal and 405 OK after the verifier run (and against this agent's own list), with `git status --porcelain` and
  `git diff --stat HEAD` over them empty.
* **Refusal rehearsal** (scratch replica; `lake`/`lean` shimmed): **total: 66 ok, 0 failed** — 65 refusals (EVIDENCE
  unset; the newly protected `docs/m6_companion_tracing_evidence` as plain path, trailing slash, dot path, absolute
  path, symlink alias, descendant through the alias and direct descendant; each of the 52 earlier archives; an
  existing directory, file and DANGLING symlink; a path outside `docs/`; `docs` itself), each exit 2 with "Nothing was
  built or written" and no build attempt, the replica's docs tree unchanged (snapshot `c5aef5d8…`); the control (the
  genuine destination) passes the guard and the shim stops it (exit 1, directory created in the replica only).
* **Dry audit** (scratch, from inside the repository): 5,703 signatures, 10,120 kernel records, all 9,792 prior
  records present, 328 new ones all attributed, no equation/unfolding/simp record; both checkers and all five negative
  controls dry-run on scratch roots as expected.
* **The verifier, once** (21:39:13–21:41:00 GMT): exit 0, last line `verify_parity: PASS`, zero lines containing
  `warning`/`error`, 176 `Compiled …` lines, `Proof-source scan passed for 178 Lean files.`,
  `Prepared signatures for 5703 named parity-certificate declarations.`,
  `Kernel dependency audit passed for 10120 parity-certificate declarations.`,
  `Preserved all 548 baseline named signatures and 1198 kernel dependency records.` Its statements and audit are
  byte-identical to the dry run's. No other verifier run.
* **Inclusion check** (`inclusion_check.py`, exit 0, 18 PASS): all 5,565 prior signatures present and unchanged; added
  = exactly the 138 new declarations (C2Reads 13, C2Core 66, C2Compare 45, C2Correctness 14; 110 theorems, 24
  definitions, 2 structures, 2 inductive types); all 9,792 prior records with identical axiom lines; 328 new records =
  138 declarations + 190 generated auxiliaries (structure/inductive companions, matchers, structural-recursion
  helpers, four `_proof_n` of theorems), none unattributed, no equation lemma of an existing definition, none of a new
  one; every operational definition has exactly its expected line, and exactly `c2ReadsOf`, `c2Compare`, `c2Observe`
  carry `Classical.choice`. Failure test (one existing record line altered in a scratch copy): exit 1.
* **Statement correspondence** (`statement_correspondence_check.py`, exit 0, 274 passed, 0 failed): items (a)–(l) of
  the brief's step 13, the commission's audit list. **Negative controls** (each on a scratch copy; repository files'
  sha256 unchanged): (1) `c2Core`'s audit line made classical — exit 1 [mandatory]; (2) the guard of the printed
  `c2PiOk_readsOf_iff` turned into `∃ (hx : R.erase.PiDom x)` — exit 1 [mandatory]; (3) `c2_accepted_iff` one
  direction only (`↔` → `→`) — exit 1; (4) `c2F1Ok_readsOf_iff` with `tableExchanged F r₂` (lap table dropped) — exit
  1; (5) `c2Compare` with an added oracle argument — exit 1. Each control's log (the FAIL line, the checker's sha256,
  the data hashes unchanged) is in the evidence directory.
* **Root `scripts/verify.sh`** on a fresh scratch replica (`lean --version` 4.34.1 inside it): exit 0,
  `Prepared signatures for 738 named project declarations.`, `Proof-source scan passed for 36 Lean files.`,
  `Kernel dependency audit passed for 1552 declarations.`,
  `Preserved all 548 baseline named signatures and 1198 kernel dependency records.`, no warning or error line; its
  three regenerated files (`scripts/TheoremStatements.lean`, `docs/kernel_axiom_audit.txt`,
  `docs/theorem_statements.txt`) are byte-identical to the tracked copies (`cmp`).
* **Tracked baseline** (`shasum -a 256 -c` of the orchestrator's 4,588-line list): 4,585 OK and exactly three FAILED:
  `TurmiteLean/Parity/All.lean`, `scripts/verify_parity.sh` and `scripts/parity/TheoremStatements.lean` — the three
  authorised edits.
* **Citation check** (§Attribution): every backticked span resolved (`citation_check.py`, exit 0).

## Edits to existing files and deviations from the brief

Edits (the only existing files touched): `TurmiteLean/Parity/All.lean` — four imports appended after
`TurmiteLean.Parity.TableCandidateFossils` (`C2Reads`, `C2Core`, `C2Compare`, `C2Correctness`);
`scripts/verify_parity.sh` — exactly four edits (header milestone list:
`m6-curve-tracing, m6-companion-tracing and m6-c2-comparison milestones).`; header archive list:
`docs/m6_curve_tracing_evidence, docs/m6_companion_tracing_evidence) or a path`; `historical` list:
`'docs/m6_companion_tracing_evidence'` appended as the 53rd entry on its own wrapped line; compile loop:
`C2Reads C2Core C2Compare C2Correctness` inserted before `All`); `scripts/parity/TheoremStatements.lean` — regenerated
by the verifier only (138 new `#check` lines).

Deviations (shapes the brief recommended; the named properties are all kept): (1) collect-all made a construction:
`c2Core` is `c2Verdict` of its own collected read lists, with `C2Read.check` deciding each recorded read (two
definitions beyond the brief) and the per-position helpers `c2PiCheck` and `c2PiReadsAt`; `c2Core_f0Ok` etc. prove the
decided Booleans equal the brief's direct comparisons; (2) **commission over brief**: `c2Observe_det_chain` orders its
conjuncts as the commission does — observations first, then explorations (read off the observations), candidate data,
geometry (derived from the candidate data), comparisons — where the brief listed explorations first; (3) **commission
over brief**: `c2_accepted_iff` is proved through `candidate_fossils`, `candidate_fossils_criterion` and the reviewed
observation correspondence, as the commission directs, rather than through `candidateCriterion_of_observation` (the
latter's right-hand side is still matched exactly, by `c2_evidence_iff`); (4) `c2_rotors_iff`, `c2_f0_iff`,
`c2_f1_iff`, `c2_pi_iff`, `c2_evidence_iff` hold for a replay on any domain list (and any captured rotor list), more
general than the brief's E; `mem_c2ReadsPi` is an indexed `↔` (the brief allowed a `→`); (5) further theorems beyond
the brief's list (e.g. `c2_criterionLists_iff`, `c2_piDom_identification`, `c2Compare_det_reads`, the outcome specs,
`c2ReadsPi_pi_guarded`); (6) the optional `c2_input_candidate_accepted` was not added; (7) correspondence-check
adaptations: `noncomputable` is allowed as the keyword of the three boundary definitions (the brief's own design
declares `c2Compare` and `c2Observe` noncomputable), and `StoredArcState.π_irrel` is `[propext]`, the footprint of the
reviewed `StoredArcState` type, not axiom-free.

## Clock (GMT, 2026-11-08, from `date -u`)

| step | time |
|---|---|
| preflight | 20:44:30, 20:44:44 |
| record written / placed | 20:45:57 / 20:46:10 |
| reading done; first compile round | 20:56:47 ; 21:04:28 |
| full draft clean (rounds 8, 9) | 21:21:38, 21:23:22 |
| modules placed; build | 21:24:53 ; 21:25:00–21:25:02 (rebuild 21:27:45–21:27:50) |
| purity probe (final) | 21:28:17 |
| verifier edits placed | 21:28:55 |
| archive baseline | 21:29:21 |
| refusal rehearsal | 21:29:52 |
| dry audit | 21:30:24–21:30:37 |
| verifier (once) | 21:39:13–21:41:00 |
| inclusion check | about 21:42 (outputs placed 21:43:10) |
| verify.sh replica | 21:44:02–21:44:47 |
| report placed; correspondence check, negative controls | 21:50 ; immediately after (times in the evidence logs) |
| commit | (see the commit) |

## Attribution and citation check

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude
Fable 5.1 session. Citation check (scratch `citation_check.py`, adapted from the previous agent's): every backticked
span of this report outside code is classified against the new evidence's printed statements and kernel audit, the
four new modules' sources, the root statements, the tracked paths, the evidence outputs, and a short list of command
words (a branch name, scratch file names, quoted text of the edited verifier); a name the report states to be absent
is checked to be absent; any other span is reported as unresolved. Result: every span resolved, none unresolved.

## Correction (2026-11-08, appended by the m6-c2-population milestone): the read-order claim

This section was appended by the follow-up milestone (branch `lean/m6-c2-population-2026-11-08`; its commission is
recorded in `docs/m6_c2_population_instruction_verbatim.md`). Every byte above this section is unchanged.

**What was claimed.** §A above (the executed-read account) says "each value preceded at its position by its own
positive domain decision (`c2ReadsPi_pi_guarded`)". The module header of `TurmiteLean/Parity/C2Core.lean` said "each
π value preceded at its position by its own positive domain decision (`c2ReadsPi_pi_guarded`)", and the theorem's
docstring said "**The guard precedes the value**: every guarded value event is accompanied, at the same position and
cell, by a positive domain decision." The words "preceded" and "precedes" claim an ORDER in the list.

**What `c2ReadsPi_pi_guarded` actually proves.** Its statement (unchanged, and printed correctly in this milestone's
archive `docs/m6_c2_comparison_evidence/theorem_statements.txt`) is

    theorem c2ReadsPi_pi_guarded (I : C2Reads) (k : Nat) (L : List Cell) (n : Nat) (x : Cell) (v : Parity)
        (h : C2Read.pi n x v ∈ c2ReadsPi I k L) : C2Read.piDom n x true ∈ c2ReadsPi I k L

From the membership of a guarded value event it concludes the MEMBERSHIP of the matching positive domain event, at
the same position n and cell x, in the same list. That is co-membership only: it says nothing about the relative
order of the two events in the list (neither that the decision comes first nor that it comes immediately before the
value). The theorem is correct and stays unchanged; the overclaim was in prose only.

**The order, now proved.** The follow-up milestone proves the order as a new theorem in
`TurmiteLean/Parity/C2ReadOrder.lean`, for the existing construction and with no distinctness assumption on the list:

    theorem c2ReadsPi_pi_adjacent (I : C2Reads) (k : Nat) (L : List Cell) (n : Nat) (x : Cell) (v : Parity)
        (h : C2Read.pi n x v ∈ c2ReadsPi I k L) :
        ∃ pre post : List C2Read, c2ReadsPi I k L = pre ++ [C2Read.piDom n x true, C2Read.pi n x v] ++ post

This is an equation of the whole account: the positive decision sits immediately before its value. It is lifted to
the core account (`c2Core_pi_adjacent`, the same shape on `(c2Core I rotors F r₁ F₁ r₂ pi).reads`) and to the
accepted and rejected accounts of the public wrapper (`c2Compare_pi_adjacent`, the same shape on
`(c2Compare R obs F fuel).reads`; the four incomplete outcomes have the empty account). The follow-up's report,
`docs/m6_c2_population_report.md`, names the commit.

**Text corrected.** The two sentences in `C2Core.lean` were corrected as text only (no statement, proof, definition,
import or blank line changed). The header now reads "each π value accompanied at its position by its own positive
domain decision (`c2ReadsPi_pi_guarded`, a co-membership statement; the list ORDER — the decision immediately before
its value — is `c2ReadsPi_pi_adjacent` in `C2ReadOrder.lean`)", and the docstring now reads "**The guard accompanies
the value** (co-membership, NOT order): every guarded value event has, at the same position and cell, a positive
domain decision somewhere in the same account. This theorem proves membership only; the list order (the decision
immediately before its value) is `c2ReadsPi_pi_adjacent` in `C2ReadOrder.lean`." The sentence of §A above is not
edited; this section supersedes it. Two further docstrings describe the order of the construction without citing a
theorem: `C2Read` in `C2Reads.lean` ("A `pi` event follows a `piDom … true` event at the same position") and
`C2Read.check` in `C2Core.lean` ("the value event that follows carries the check"). They are accurate descriptions of
`c2PiReadsAt`, now backed by `c2ReadsPi_pi_adjacent`, and were left unchanged.

**The archive is unchanged.** Nothing in `docs/m6_c2_comparison_evidence/` was altered: its `theorem_statements.txt`
prints the old theorem correctly. The follow-up milestone's verification, reported in
`docs/m6_c2_population_report.md`, checks every archived file by sha256 and checks that the printed statement and the
kernel record of `c2ReadsPi_pi_guarded` are unchanged by the text correction.
