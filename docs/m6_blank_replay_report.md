# Finite-state blank replay and bounded candidate generation, with exact correspondence to the genuine walker (correspondence report)

Status: **COMPLETE within its bounded scope** (written 2026-11-08 from 11:15 GMT). Five new modules, **151 named
declarations (128 theorems, 20 definitions, 2 structures, 1 inductive type)**, kernel-checked by the verifier's only
run (`verify_parity: PASS`). **Every commissioned target closed as stated or in a stronger form**; nothing was
weakened. Against the brief's expectations: candidate correctness needs only the strict prefix of the head's stay in
D, and eleven operational definitions depend on `propext` (the `Fin 4` numerals of the public rules, as for `step` and
`blank`), none on `Classical.choice` or `Quot.sound` (§A).

Provenance. Preflight 2026-11-08 10:14:21 GMT: toplevel `/Users/liamwelsh/Claude/turmite-lean`, HEAD
`73cb3f8d2edea50dbdec1970ba5b85a781448a59` on `lean/m6-blank-replay-2026-11-08`, the unfiltered porcelain exactly 17
lines, all `??` (`backups/` and sixteen `docs/postrelease_*`; 1,514 with `--untracked-files=all`; 4,518 tracked), the
three destinations absent; the commission 88 lines, sha256
`cd5cf56de19c00046c45e36ec8c1a0c2a7a9535370079d5171b7b2f0e2407565`. **Branch**: created by the orchestrating session
at 2026-11-08 09:48:29 GMT from `73cb3f8d…` (the HEAD of `lean/m6-c2-criterion-2026-11-07`) with
`git -C /Users/liamwelsh/Claude/turmite-lean switch -c …`, after checking `rev-parse --show-toplevel` and HEAD in the
same command, because the classifier refuses agents' branch commands; this agent ran no branch command. Verbatim
record: [m6_blank_replay_instruction_verbatim.md](m6_blank_replay_instruction_verbatim.md), written in scratch at
10:15:16 before any other work, placed with one `cp` (`tail -n 88 … | cmp -` empty at 10:15:30). **Protected trees**:
no command of this agent read, listed or wrote anything in `/Users/liamwelsh/Claude/vant-hunts` or
`/Users/liamwelsh/Claude/Turmites`, entered them or ran anything there; no manuscript was opened. **Anchoring, on the
submitted text** (this run's own transcript, read-only, by the scratch `wire_count.py`; counts in §Clock): every Bash
command began with `cd` to the repository or to the scratch directory `…/scratchpad/blank_replay`, never to the
scratchpad parent; every git invocation was `git -C /Users/liamwelsh/Claude/turmite-lean …`, with
`rev-parse --show-toplevel` checked immediately before the `git add` and the `git commit`; Python only as
`python3 -I`. **One deviation**: one assistant message (about 11:12) carried TWO Bash calls — the `cp` of
`inclusion_check.py` into the evidence directory and the run of that copy, each beginning with `cd` to the repository
— against the one-call rule; a single-call re-run at 11:13:41 gave byte-identical output. No permission refusal
occurred.

## A. Finite replay (`BlankReplayState.lean`)

**The representation, and why it is genuinely finite.** `structure BlankReplayState (D : List Cell)` has exactly the
fields `symbols : {x : Cell // x ∈ D} → Symbol`, `visited : {x : Cell // x ∈ D} → Bool`,
`parities : {x : Cell // x ∈ D} → Side → Bool`, `cell : Cell`, `heading : Side`. Every table is indexed by the member
subtype of the finite list D, enumerated by the explicit list `D.attach` of length |D|
(`blankReplayRows_enumeration`): one row per cell of D — its symbol, visited flag and the counter parities of its four
half-edges — so a state is m symbols, m flags, 4m parity bits and the head. No field is a function on `Cell`,
`LatticeHalfEdge` or `Nat`; the decoders `blankReplaySymbols`, `blankReplayVisited`, `blankReplayParity` are used in
statements and proofs, not stored. **Duplicates**: `dedupCells` (the last occurrence kept; the construction of
`exists_nodup_presentation`), `mem_dedupCells`, `dedupCells_nodup`, `dedupCells_length_le`,
`dedupCells_eq_self_of_nodup`; membership in D is decided by the structural `blankReplayMemDec`. **Initial state**
`blankReplayInit D`: symbols `blank y.val`, nothing visited, every parity `false`, head `(0, 0)` heading north; every
half-edge, the axis edge ⟨(0, 0), south⟩ included, decodes to false (`blankReplayInit_parity`,
`blankReplayInit_axis`): the initial axis edge is not a crossing.

**The step, defined only with the head in D.** `BlankReplayState.exitSide st h` and `blankReplayStep st h` take
`h : st.cell ∈ D`. The exit side is the public turning rule `turn (rotorOf (st.symbols ⟨st.cell, h⟩)) st.heading`; the
head row's symbol gets the public update `+ 1` on `Fin 4`; visited: `st.visited y || decide (y.val = st.cell)` (the
departure row only). **Both representatives**: the crossed edge {⟨cell, s⟩, ⟨neighbour cell s, s.opposite⟩} has its
departure entry always in the table and its arrival entry exactly when the arrival cell lies in D; the update toggles
`(y.val = st.cell ∧ d = s) ∨ (y.val = neighbour st.cell s ∧ d = s.opposite)`, and
`blankReplayStep_representatives_distinct` (from `neighbour_ne`) shows these are different entries, so one crossing is
never toggled twice. Decoded: the crossed edge flips at both representatives (`blankReplayStep_parity_departure`,
`blankReplayStep_parity_arrival`) and every other half-edge keeps its parity (`blankReplayStep_parity_other`). **The
invariant**: `BlankReplayState.Consistent` (the entries ⟨y, d⟩ and ⟨neighbour y d, d.opposite⟩ of an edge with both
endpoints in D agree) holds initially and is preserved (`blankReplayInit_consistent`, `blankReplayStep_consistent`,
`blankReplayTraj_consistent`); the decoder reads the row of `p.cell`, else of `(cross p).cell`, else returns false,
and is well defined for either representative (`blankReplayParity_cross`).

**M2 and operational purity.** The operational definitions use as constants only `blank`, the public rules (`turn`,
`rotorOf`, `+ 1`, `neighbour`, `Side.opposite`, `cross`), `axisEdge` and `projectedStateBound` — no supplied history,
return index, certificate, crossing label, record, oracle or history-dependent budget (checked on the source blocks
and printed signatures). **The purity probe** (`operational_purity.txt`): no operational definition depends on
`Classical.choice` or `Quot.sound`. Twelve operational definitions and data types depend on no axioms; eleven —
`blankReplayInit`, `blankReplayStep`, `blankReplaySymbols` (it reads `blank`) and every definition built on the first
two, down to `blankReplay` — depend on `propext` only. The brief expected none; the source is the public rules
themselves: the `NeZero 4` instance `Nat.instNeZeroSucc` of the numeral `1` in `+ 1` (abstracted as
`blankReplayStep._proof_1`) and the numeral `0` of `blank`, which give the reviewed `step` and `blank` the same
footprint `[propext]`. Core's default membership decision would add `propext` and `Quot.sound` (`Int.instLawfulBEq`);
`blankReplayMemDec` avoids it.

## B. Actual-walker correspondence (`BlankReplayCorrespondence.lean`; the run record in `BlankReplayCandidates.lean`)

`BlankReplayRepresents st w`: the same cell and heading, and on every row of D the same symbol, visited flag and
counter parity of each of the row's half-edges (the reviewed `ProjEq`, restricted to the rows).
`blankReplayInit_represents`: the initial state represents `W blank 0` (`W_zero_fields`). **Step correspondence**
`blankReplayStep_represents (st w h) (hr) : BlankReplayRepresents (blankReplayStep st h) (step w)`, field by field in
the pattern of `projection_step`: exit sides (`blankReplayStep_exitSide`: only the head row's symbol is read), cell,
heading, symbols (`+ 1` at the head row), visitedness — the DEPARTURE cell becomes visited and merely arriving does
not mark, as in the genuine `visited c || decide (c = w.cell)` — and counters: the genuine step adds 1 to both
representatives, `blankReplay_succ_mod_two` makes each one toggle.

**The trajectory, frozen after an exit.** `blankReplayTraj D (t + 1) = blankReplayAdvance (blankReplayTraj D t)`,
where `blankReplayAdvance` steps only when the head lies in D and otherwise retains the state: after an exit no step
is taken and no symbol is read (`blankReplayTraj_frozen`). **Correspondence by induction**:
`blankReplayTraj_represents (D t) (hin : ∀ s, s < t → (W blank s).cell ∈ D)`; the prefix transfer
`blankReplayInside_prefix_iff` shows the replay's head stays in D exactly when the genuine one does.
**Reconstruction** `blankReplay_reconstruct`: under `hin`, the full genuine symbol field and visited set at t are the
decoded tables with the blank and false defaults outside D (`before_departure`), and every counter parity is the
decoded parity — a row entry when an endpoint lies in D (via the genuine `run_crossConsistent` when only the other one
does), zero when neither does (`before_departure`).

**First exit and the cap.** `blankReplayFirstExit D n`, the least t < n with the table's head outside D, is a bounded
search reading only head membership (`blankReplayInside`); `blankReplayFirstExit_some_iff_W`:
`= some e ↔ e < n ∧ (W blank e).cell ∉ D ∧ ∀ s, s < e → (W blank s).cell ∈ D`. **The inspected times** are 0, …,
`blankReplayInspected D B` − 1 (the first exit before B + 1, else B + 1): `blankReplayInspected_iff`, t < inspected ↔
t ≤ B ∧ ∀ s ≤ t, (W blank s).cell ∈ D. The run `blankReplayRunWith D B` records the cap, inspected count, terminal
time and state, reason (`leftDomain` / `capReached`) and the raw candidates of the inspected prefix. **Boundary
equations**: `blankReplayRun_leftDomain` — a first exit e ≤ B is retained as the terminal state with time e, reason
`leftDomain`, `inspected = e` (the exit time is not inspected) and its head outside D; `blankReplayRun_capReached` —
with no exit up to B: time B, reason `capReached`, **`inspected = B + 1`, so time B is inspected**;
`blankReplayRun_exit_at_cap` — an exit at the cap is an exit (`inspected = B`, `leftDomain`; W-form
`blankReplayFirstExit_eq_cap_iff_W`); also `blankReplayRun_state_represents`, `blankReplayRun_time_le`,
`blankReplayRun_inspected_le`. The inputs are the list and the cap only
(`blankReplayRunWith : (D : List Cell) → Nat → BlankReplayRun D`): no authenticity hypothesis.

## C. Raw candidate generation (`BlankReplayCandidates.lean`)

`blankReplayIsCandidate D st := decide (st.cell = (0, 0)) && decide (st.heading = Side.north) && blankReplayParity st axisEdge && blankReplayAllVisited st`
— the three commissioned conditions, a finite test with no return index. `blankReplayCandidates D n` lists
`(t, blankReplayTraj D t)` for the t < n passing it: each raw candidate carries its replay time and captured finite
state; `mem_blankReplayCandidates` (exact membership), `blankReplayCandidates_pairwise` (strictly increasing times),
`blankReplayCandidates_times_nodup`, `blankReplayCandidates_unique` (uniqueness by time); over the run,
`mem_blankReplayRunWith_candidates` is the exact membership over the inspected prefix. **Correctness** under `hin`
(the head in D before t): `blankReplayCandidate_atOrigin`, `blankReplayCandidate_axis` (genuine axis parity one),
`blankReplayCandidate_visited_eq` — **every row visited means the full genuine visited set is exactly D** (no cell
outside D is visited before the exit) — and `blankReplayCandidate_odd_return`: ∃ i, i % 2 = 1 ∧ t = T_i with visited
set D, the odd index DERIVED in the proof through `blank_odd_return_iff_axis`, never supplied or searched;
`blankReplayIsCandidate_iff_W` is the semantic characterisation. (The brief proposed the hypothesis ∀ s ≤ t; the
strict prefix suffices, so these theorems are stronger; at every inspected time both hold.)

**Time zero, the empty domain, the cap.** `blankReplayInit_not_candidate` (the initial axis parity is false, whether
or not (0, 0) ∈ D) and `blankReplayCandidates_time_pos`; semantically an odd index is positive (`returnTime_pos_iff`).
Over `[]` no state passes the test (the axis edge decodes to false on the empty table, `blankReplayIsCandidate_nil`),
the trajectory is frozen at the initial state, the first exit is at 0, nothing is inspected, no candidate
(`blankReplayTraj_nil`, `blankReplayFirstExit_nil`, `blankReplayInspected_nil`, `blankReplayCandidates_nil`,
`blankReplayRunWith_nil`); the wrapper's bound is `projectedStateBound 0 = 0`. An exit at the cap: the candidates are
those below B and none has time B (`blankReplayRun_candidates_exit_at_cap`); the cap with the head inside: the state
at B is a candidate exactly when it passes the test (`blankReplayRun_candidates_cap`). **Not done**: no record is read
or compared, C2 is not applied, no whole-record test is made and no candidate is claimed compatible with anything —
these are raw candidates.

## D. Bounded representative coverage (`BlankReplayCoverage.lean`)

**The wrapper**:
`blankReplay (D₀ : List Cell) : BlankReplayRun (dedupCells D₀) := blankReplayRunWith (dedupCells D₀) (projectedStateBound (dedupCells D₀).length)`
— one input, the domain; the cap B = m · 2 ^ (7m + 2) is computed from m = |dedupCells D₀| alone (`blankReplay_bound`,
`blankReplay_bound_eq`); `mem_blankReplay_candidates` is its exact membership on the genuine walk. **Coverage**
`blankReplay_covers (D₀ : List Cell) (j : Nat) (hj : j % 2 = 1) (hD : ∀ x, (W blank T_j).visited x = true ↔ x ∈ D₀)`
(T_j the return time `returnTime blank blank_blockAligned.finiteRotorSupport j`) concludes: ∃ c ∈
`(blankReplay D₀).candidates`, ∃ j', j' % 2 = 1 ∧ c.1 = T_{j'}, with T_{j'}'s full symbol field and visited set equal
to T_j's,
`∀ p : LatticeHalfEdge, historyParity blank blank_blockAligned j' p = historyParity blank blank_blockAligned j p`, and
c.2 decoding to T_j's symbol field, visited set and labels (`blankReplaySymbols c.2`, `blankReplayVisited c.2`,
`(blankReplayParity c.2 p).toNat = (historyParity … j p).val`).
Proof: `bounded_representative` (L8) gives j' ≡ j, T_{j'} ≤ B, the same full fields and labels; T_{j'} > 0
(`returnTime_pos_iff`) and its visited set is D, so the head stays in D up to T_{j'} (`head_in_domain_upto_return`,
from `head_visited_upto_return`) — **T_{j'} is inspected; the first-exit stop cannot omit it**; it passes the test
(`blankReplayIsCandidate_iff_W`, `atOrigin_W_returnTime`, `odd_return_iff_axis`) and decodes to the return's fields
(`blankReplay_reconstruct`). **Departure exclusion**: `blankReplay_exit_excludes` — no positive return at or after the
exit time e has visited set D₀ (`departure_excludes_returns`; e itself included);
`blankReplay_pending_arrival_excluded` — the pending arrival outside D₀ is not an origin encounter with visited set D₀
(`pending_arrival_excluded`), and the run does not inspect it; `no_positive_return_without_origin` and
`blankReplay_exit_zero_iff` handle the exit at time 0. **No bound on the input's own return**: `blankReplay_covers`
has exactly the hypotheses `hj` and `hD`; neither bounds T_j or j, and its conclusion bounds nothing;
`blankReplayCandidate_time_le_bound` bounds a CANDIDATE's time by the cap. **Soundness for any list**:
`blankReplay_candidate_sound_general` — every generated snapshot is an actual odd blank return with visited set D₀,
decoding to its full fields and labels. **Order invariance**: `blankReplay_congr` — member-equivalent lists give the
same cap, inspected count, terminal time, reason and candidate times (`candidates.map Prod.fst`) and, at every
inspected time, the same decoded fields and parities; `blankReplay_candidates_congr` pairs the candidates; the tables
are not compared.

## E. The connection to completed observations (`BlankReplayObservation.lean`)

E := `(exploration R ov fuel).positives` = `(observation R o ov fuel).state.positives`
(`observation_positives_state`), completed when `(exploration R ov fuel).queue = []` (equivalently `IsComplete`,
`observation_isComplete_iff`). `observation_presents_visited`: E presents the full visited set at T_i (the reviewed
`exploration_complete_of`). Duplicate removal preserves E: E is duplicate-free (`exploration_positives_nodup`), so
`dedupCells E = E` (`dedupCells_positives_eq`) and the cap is `projectedStateBound |E|`
(`blankReplay_positives_bound`). **Coverage of every compatible return**: `blankReplay_covers_compatible` takes `hc`,
`hj : j % 2 = 1` and the three compatibility hypotheses at j (`RealisesArcs R blank j`, `RotorOracleCorrect … j R o`,
`VisOracleCorrect … j R.erase ov`); the same completed exploration presents T_j's visited set (its completion does not
depend on j), `blankReplay_covers` gives the representative, and `realisesArcs_transport`,
`rotorOracleCorrect_transport`, `visOracleCorrect_transport` move realisation and both oracle-correctness properties
to j', whose index stays inside the existential; the conclusion also carries j's labels and the decoded symbol field
and visited set. `blankReplay_covers_input`: the input's own return is covered. **Soundness**:
`blankReplay_candidate_sound (R ov fuel)` — each generated snapshot is an actual odd blank return with visited set E
(no hypothesis needed); `blankReplay_candidate_sound_input` adds that on an authentic input this is the input's own
visited set. Compatibility with R remains an ADDITIONAL condition, not tested. The replay asks no external oracle
question, reads no stored-record field and has no transcript: its only input is the list.
`blankReplay_positives_congr`: any other presentation of E's cells gives the same candidate times and decoded
contents.

## F. The remaining gaps

This milestone closes the gap "candidate replay or enumeration" of the C2 report's §E as a SYMBOLIC construction: the
finite replay, its exact correspondence to the genuine walker and the raw candidate list with representative coverage
are defined and proved; nothing was enumerated. Remaining, NOT done: effective C2-domain generation; operational C2
filtering; the complete procedure P; achievement (c); any claim about Λ's cardinality; a parity-recovery rule; U1 (an
executable presented-record representation); the candidate-geometry part of U2 — a candidate's symbol field is now
FINITE DATA (`blankReplaySymbols c.2`: m rows and the blank default), U2's "known, finitely supported field", but
deciding `OnGamma`/`OnCompanion` on it is not done; the spatial carrier L4/L5/L7; empirical execution (no Golly run,
extraction, synthetic witness or validation rerun); residual elimination; Addendum 4.

* **M2 was adopted for this construction**: the blank start and the public step rule are constants of the internally
  built replay; it does not change the frozen M6 interface and does not assert a class-independent recovery rule.
* **No trajectory was evaluated**: no `#eval`, no example, no candidate or record was produced; the only `rfl` proofs
  are the defining equations of the new definitions at symbolic arguments.
* **C2 has not been operationally applied**: no candidate is compared with any record.
* **Neither U1 nor the remaining candidate-geometry part of U2 is resolved.**

## Verification

* **Compile rounds** (scratch `rounds.txt`): probes 0a–0d (10:20–10:33) measured the decidability footprint first;
  round 1 (10:44:19, module 1 plus the deliberate `¬ (0 : Nat) = 0` example) reported exactly that error; rounds 2–5
  (10:45:55–10:50:19, one module added each) were silent at the first attempt, each tail probe one error at its line.
  Placed: `lake build TurmiteLean.Parity.All` (183 jobs) and `lake env lean` per module silent, one tail-probe error
  each. Two docstring-only rewordings (a line beginning "class-independent"; "step", "run" in a scanned constructor
  docstring) were rebuilt and re-probed; dry outputs unchanged. No `simp`, `unfold`, `#eval`, `example`.
* **Pre-checks** (10:54:54): 151 names, none an existing record or record prefix; `#check @` of all silent; no `All`
  import; forbidden-word grep empty; Parity closures 22 / 23 / 24 / 25 / 128 (the last includes `BoundedLabels`' 119
  with 16 adapter- or tracer-like modules, none used).
* **Dry audit** (10:57:20–10:57:48; nothing written to the repository): generator 5,276 = 5,125 + 151 (insertions
  only); 9,311 records = 9,069 + 242 (151 declarations, 91 auxiliaries); no equation, unfolding or simp record, none
  of an existing name.
* **The verifier, its only run** (`EVIDENCE=docs/m6_blank_replay_evidence sh scripts/verify_parity.sh`,
  11:09:05–11:10:46): exit 0; last line `verify_parity: PASS`; 0 lines containing warning or error; 160 `Compiled`
  lines (155 + 5); `Proof-source scan passed for 162 Lean files`; `Prepared signatures for 5276`;
  `Kernel dependency audit passed for 9311`;
  `Preserved all 548 baseline named signatures and 1198 kernel dependency records.` Statements, audit and
  `TheoremStatements.lean` byte-identical to the dry run. No failed run, no rerun.
* **Inclusion** (`inclusion_check.py`, exit 0): the 5,125 prior signatures and 9,069 prior records identical; added
  exactly the 151 (per module 50 / 38 / 35 / 17 / 11); 242 new records = the 151 and 91 auxiliaries (28
  structure-command records, 11 fields, 16 inductive-command records, 21 recursion and matcher records, 15 abstracted
  proofs); no equation/simp record; axiom sets 92 none, 80 `[propext]`, 42 `[propext, Quot.sound]`, 28
  `[propext, Classical.choice, Quot.sound]`; every operational definition has exactly its expected line (12 none, 11
  `[propext]`; `blankReplayStep._proof_1` the only propext-carrying abstracted proof).
* **Statement correspondence** (`statement_correspondence_check.py`, ends `sys.exit(0 if ok else 1)`):
  `203 PASS, 0 FAIL`, `exit: 0` (11:21:25) — (a)–(l): operational purity (blocks, signatures, exact audit lines), both
  representatives, departure versus arrival, the initial axis counter, inspection at the cap, first-exit stopping,
  derived odd-return recognition, coverage without a bound on the input, item 5, 43 reviewed blocks byte-identical
  (statement and audit line), scope sentences (module headers, this report), no evaluation or placeholder. It
  supplements, and does not replace, the reading above. **Negative controls** (fresh scratch roots, the unchanged
  checker; `statement_correspondence_negative_control.py`): (1) the audit line of `blankReplay` set to
  `depends on axioms: [Classical.choice]`: checker exit 1, 1 FAIL; (2) the premise
  `returnTime blank blank_blockAligned.finiteRotorSupport j ≤ projectedStateBound (dedupCells D₀).length →` inserted
  into `blankReplay_covers`: exit 1, 3 FAIL; (3, optional) `(hR : RealisesArcs R blank i)` added to the signature of
  `blankReplay`: exit 1, 2 FAIL; the repository files' sha256 unchanged in all three.
* **Refusal rehearsal** (scratch replica, `lake`/`lean` shimmed, 10:56:49–10:56:53): `total: 63 ok, 0 failed` — 62
  refusals, each exit 2, "Nothing was built or written", no build attempt (EVIDENCE unset;
  `docs/m6_c2_criterion_evidence` in seven spellings; the 49 earlier archives; an existing directory, file and
  `existing symlink docs/existing_symlink (dangling)`; outside docs; docs itself) and the control (exit 1 at the
  shim); docs-tree snapshot `6bce0439…b776` unchanged.
* **Archives**: the 50 archives' 358 files hashed at 10:56:07 (= the orchestrator's list, 358 OK); after the run
  (11:11:14) and again after the evidence writes, `shasum -a 256 -c`: 358 OK; porcelain and `git diff --stat HEAD`
  over them empty. Whole-tree baseline (4,518 files, 11:24:09): 4,515 OK, exactly three differ —
  `TurmiteLean/Parity/All.lean`, `scripts/verify_parity.sh`, `scripts/parity/TheoremStatements.lean`. **Root
  verifier** on a fresh scratch replica: (11:22:57–11:23:40): exit 0; 738 declarations; 36 files; 1552 audited; 548 /
  1198 preserved; its three regenerated files byte-identical to the tracked copies (`cmp`).
* **Evidence**: `docs/m6_blank_replay_evidence/`, 15 files: the verifier's three and its output, the rehearsal log,
  the purity probe, the root-verifier output, both checkers with outputs, the control driver, three control logs.

## Edits to existing files

* `scripts/verify_parity.sh`, exactly four edits before any verification write: the header milestone line ends
  `m6-finite-observations, m6-c2-criterion and m6-blank-replay` / `# milestones).`; the header archive list ends
  `docs/m6_finite_observations_evidence, docs/m6_c2_criterion_evidence) or a path`; the 50th `historical` entry
  `'docs/m6_c2_criterion_evidence'`; the five modules inserted before `All` in the compile loop; `sh -n` passes; 5
  insertions, 4 deletions; the 50 entries equal the header list and the orchestrator's, in order.
* `TurmiteLean/Parity/All.lean`: five imports appended. `scripts/parity/TheoremStatements.lean`: regenerated by the
  verifier, +151 lines, 0 deletions. Nothing else changed; no existing document was edited.
* **Deviations from the brief**: (1) candidate correctness under the strict prefix (∀ s < t) instead of ∀ s ≤ t
  (stronger); (2) eleven operational definitions depend on `propext` (§A); (3) shapes: `blankReplayAdvance` as the
  trajectory's step, `Option.elim`/`Option.getD` instead of `match`, the candidates as `filter` + `map`, the visited
  update in the genuine `||` form, initial symbols `blank y.val`; (4) the decision `blankReplayMemDec`; (5)
  `blankReplay_candidate_sound` takes no authenticity hypothesis (as the brief directs) and
  `blankReplay_candidate_sound_input` adds the input's visited set; (6) extra declarations (equation lemmas, decoded
  flips, `blankReplayTraj_frozen`, `blankReplay_candidates_congr` and others); (7) the optional third control was run;
  (8) the coverage citation check follows `blankReplay_covers` → `head_in_domain_upto_return` →
  `head_visited_upto_return`; (9) the checker reads this report's scope sentences, so the report was placed as a draft
  before its run; afterwards only the later results, the last clock rows and the citation paragraph were added (no
  scope sentence changed), and a confirmation run on the final text gave byte-identical output; (10) the two-call
  message (Provenance).

## Clock

GMT, 2026-11-08, from `date -u` (scratch `clock.txt`).

| event | time |
|---|---|
| commission received (orchestrator); branch created (orchestrator) | ≈ 09:45; 09:48:29 |
| preflight; record written; placed | 10:14:21; 10:15:16; 10:15:30 |
| probes; rounds 1–5; placement, build, tail probes; purity probe; pre-checks | 10:20–10:33; 10:44:19–10:50:19; 10:52:16–10:52:52; 10:53:26; 10:54:54 |
| verifier edits; archive baseline; rehearsal; dry audit; docstring rebuild | 10:55:42; 10:56:07; 10:56:49–10:56:53; 10:57:20–10:57:48; 11:02:37–11:03:08 |
| verifier run (only run) | 11:09:05–11:10:46 |
| archives re-checked; inclusion (single-call re-run); report drafted, placed as a draft | 11:11:14; 11:12:24 (11:13:41); 11:15–11:20 |
| correspondence; controls; root `scripts/verify.sh` replica; whole tree | 11:21:25; 11:21:54–11:21:57; 11:22:57–11:23:40; 11:24:09 |
| final anchoring count (163 Bash commands, all beginning with cd: 76 repository, 87 scratch, 0 scratchpad parent; 3 name a protected path as text only; 45 python3, all -I; 7 git, all git -C; 162 messages, one with two calls) | 11:25:56 |
| last citation run; report placed; confirmation run; commit (these follow the count) | 11:26:42; just after; just after; in the hand-back |

## Attribution and citation check

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude
Fable 5.1 session; the commit carries both `Co-Authored-By` trailers (Opus 5.5, then Fable 5.1).

**Citation check** (scratch `citation_check.py`, reading this report, the new evidence's printed statements and
outputs, the five modules and the tracked file list): the final run, on this final text (run 5, 11:26:42 GMT),
classified all 338 backticked spans outside fenced code (284 distinct) — 267 identifiers or expressions of the printed
statements and sources, 14 repository paths or evidence files, 10 quoted fragments of the edited verifier, 10
symbolic, 9 quoted evidence outputs, 8 commands, 8 scratch files, 4 hashes, 4 names resolved by Lean (NeZero,
propext), 2 branches, 1 scratch path, 1 evidence-script fragment — 0 unresolved; 1 relative link, resolving. Earlier
runs, reported honestly: run 1 (11:25:10) left the git option `--untracked-files=all` unclassified (allowed as a
command since); run 2 (11:25:23) passed on the text before this paragraph, run 4 (11:26:16) on the text before two
wording fixes.
