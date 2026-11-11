# The permitted-data bridge and determination on R as return-data injectivity (m6-permitted-data-bridge report)

Status: **COMPLETE within its bounded scope** (written 2026-11-11 from 19:29 GMT). Every commissioned statement closed
EXACTLY as stated — [D1] `BlankReturnDataEq`, [D2] `OddBlankReturnDataInjective` and [S1]–[S17] of the brief's §9,
inserted into the modules by script from the brief and checked by the layer-(i) conformance — with no added or dropped
hypothesis, no weakening, no helper lemma and no further definition. **KERNEL-CHECKED**: a declaration of this
milestone, verified by its single verifier run; **PAPER**: not kernel-checked; **CANDIDATE**: unproved. These are
equivalences of properties and conditional statements: neither injectivity nor determination is established or refuted.

Provenance. The commission, the orchestrating session's preflight (18:25:56), baseline hashing (by 18:26:48), branch
creation and probes are recorded in `docs/m6_permitted_data_bridge_instruction_verbatim.md` (the commission arrived
after its 00:37:30 GMT clock entry; no arrival timestamp exists). The branch `lean/m6-permitted-data-bridge-2026-11-11`
was created by the orchestrating session from f0324f70… at 18:27:01 GMT (reflog: `branch: Created from HEAD`), alone in
its own command; this agent ran no branch command. The orchestrating session's two scratch probes (`lake env lean`
inside the repository, 18:31:05–18:31:10 and 18:37:57–18:38:01, exit 0, no diagnostic) were statements only — the
relation and the injectivity property as scratch definitions and the proposed statements elaborated as propositions; no
theorem, `example` or proof, nothing written into the repository. This agent's preflight, 18:40:11 GMT: toplevel
`/Users/liamwelsh/Claude/turmite-lean`, HEAD f0324f70… on the branch, the unfiltered porcelain exactly 17 lines, all
`??` (`backups/`, sixteen `docs/postrelease_*`), `lean --version` inside the repository `Lean (version 4.34.1, …)`; by
18:41:44 the destinations absent, the inputs confirmed by size and sha256, the baseline confirmed (6,059 signatures,
10,677 kernel records, 501 archive files: 501 OK; 4,717 tracked files OK). The record was written at 18:43:14 and placed
with one `cp` at 18:43:31 (its 112-line tail byte-identical to the commission file). Protected trees: no command of this
agent read, listed, wrote or ran anything in `/Users/liamwelsh/Claude/vant-hunts` or `/Users/liamwelsh/Claude/Turmites`.
Toolchain: every `lake`/`lean` ran from inside the repository, except the root `scripts/verify.sh` comparison, run
inside its scratch replica, whose `lean-toolchain` pin selected 4.34.1 (`lean --version` there); no `lake -d`, no
`elan`, `~/.elan` untouched. Conduct (one Bash call per message, the leading `cd`, `git -C`, `python3 -I`) is audited by
the orchestrating session from the transcript; this report makes no self-assessment of it.

## §0 The correction (item 1, done first)

`docs/m6_return_separation_report.md` received one `cat … >>` of a 26-line, 2,603-byte scratch text (sha256
221713f7…076a), alone in its command: 26,144 → 28,747 bytes, 334 → 360 lines; at 18:51:36 `head -c 26144` was
`cmp`-identical to the baseline blob and `tail -c +26145` to the checked text (26 insertions, no deletion). Its heading
is the brief's prescribed one; at 124 characters it is the only appended line over 120.

What it records, from this agent's own reading (`transcript_item1.py`, `python3 -I`) of the byte copy of the previous
agent's transcript (4,023,957 bytes, sha256 cac00863…379d; 155 Bash calls numbered from 0 and one `SubagentHandback`, no
other tool; times as submitted): before the append Lean ran twice — #13 (23:31:59.624), the preflight's
`lean --version`, and #58 (23:42:47.426), the `#check`-only probe `probe_item1.lean` (two `import`, one `open`, nine
`#check @` lines; no declaration, `example` or proof; `lake env lean` inside the repository, 23:42:48–23:42:52, exit 0,
no error or warning); no other `.lean` file was written. The append is #61 (23:43:29.238; prefix verified 23:43:40); the
first Lean with declarations, `combined_r01.lean`, is #69 (23:52:25.019); the modules were placed by #78 (23:56:42.518).
Earlier, the orchestrating session's probe (23:22:35–23:22:39 by its clock), disclosed in that report's lines 18–20:
`brief_probe.lean`, 93 lines — 14 statements as propositions, 22 `#check @` lines, ten scratch `example`s (six by
`decide`, two `rfl` and one `cross_involutive` fact about `neighbour`, one `omega` fact), no commissioned theorem. All
agree with the orchestrating session's review. Corrected reading, narrowly: before the append, that agent wrote no
module, definition, theorem or proof of the commissioned work; its `#check`-only probe and, earlier, the orchestrating
session's statement-and-finite-table probe did precede it ("no proof or Lean probe preceded the append" is not claimed).
Everything else in that §0 and report stands.

Lean run by THIS agent before its own append (18:51:36): only `lean --version` at its preflight (18:40:11) — no `#check`
probe and no Lean file. Its first Lean file is the generated combined draft, compiled at 18:59:45 (round r01).

## §A The newly kernel-checked reduction (items 2–6)

Printed statements as `#check` prints them with `TurmiteLean` and `TurmiteLean.Parity` open (the layer-(i) output;
`theorem_statements.txt` carries the same statements with full names, checked equal). All are KERNEL-CHECKED.

**The relation [D1]** — `BlankReturnDataEq` (ReturnDataBridge.lean:57), printed `Nat → Nat → Prop`: the commission's
three equalities, oriented as the hypotheses hV, hrot, hrec of `blank_returns_classification`
(ReflectionReturns.lean:162); a plain proposition (no structure, decidability instance or Boolean test); no oddness.
```lean
def BlankReturnDataEq (i j : Nat) : Prop :=
  visitedIter i blank emptyVisited = visitedIter j blank emptyVisited ∧
  (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) ∧
  stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) =
    stageRecord (lapIter j blank) (visitedIter j blank emptyVisited)
```
The third conjunct equates COMPLETE `StoredArcState` values of the reviewed `stageRecord` (StageRecord.lean:35): all ten
fields, the dependent N and π included, with its timestamps (arcs0, c0, F0, arcsAtt at the stage; arcs1, c1, F1, arcsFos
at the next) — never `.erase` or a finite criterion. `blankReturnDataEq_iff` (ReturnDataBridge.lean:64; `Iff.rfl`),
`blankReturnDataEq_refl` (ReturnDataBridge.lean:72), `blankReturnDataEq_symm` (ReturnDataBridge.lean:76):
```
∀ (i j : Nat),
  BlankReturnDataEq i j ↔
    visitedIter i blank emptyVisited = visitedIter j blank emptyVisited ∧
      (∀ (x : Cell), rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) ∧
        stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) =
          stageRecord (lapIter j blank) (visitedIter j blank emptyVisited)
∀ (i : Nat), BlankReturnDataEq i i
∀ (i j : Nat), BlankReturnDataEq i j → BlankReturnDataEq j i
```
**COR-BRIDGE, forward [S4]** — `blankReturnDataEq_of_package` (ReturnDataBridge.lean:86); one record, oracle pairs on
the original domains agreeing on their ENTIRE domains; no oddness, no relation between i and j, no label or field:
```
∀ (i j : Nat) (R : StoredArcState) (o₁ o₂ : { c // ¬R.Material c } → Rotor) (ov₁ ov₂ : { u // ¬R.erase.NDom u } → Bool),
  RealisesArcs R blank i →
    RotorOracleCorrect blank blank_blockAligned i R o₁ →
      VisOracleCorrect blank blank_blockAligned i R.erase ov₁ →
        RealisesArcs R blank j →
          RotorOracleCorrect blank blank_blockAligned j R o₂ →
            VisOracleCorrect blank blank_blockAligned j R.erase ov₂ →
              (∀ (c : { c // ¬R.Material c }), o₁ c = o₂ c) →
                (∀ (u : { u // ¬R.erase.NDom u }), ov₁ u = ov₂ u) → BlankReturnDataEq i j
```
Route (the collisions report's §1 table): visited sets by `visitedLookup_correct_arcs` (Lookups.lean:265) at i and j,
`W_returnTime_visited` (Returns.lean:203) at both, `funext` and `visitedLookup_ext` (Lookups.lean:136); rotors by
`rotorLookup_ext_returns` (Lookups.lean:275), both starts blank, and `W_returnTime_symbols` (Returns.lean:199) at both;
records by `RealisesArcs.eq_observeArcs` (SemanticState.lean:60) and `observeArcs_eq_stageRecord` (StageRecord.lean:78).

**COR-BRIDGE, converse [S5]** — `commonPackage_of_blankReturnDataEq` (ReturnDataBridge.lean:115):
```
∀ (i j : Nat),
  BlankReturnDataEq i j →
    ∃ R o ov,
      RealisesArcs R blank i ∧
        RotorOracleCorrect blank blank_blockAligned i R o ∧
          VisOracleCorrect blank blank_blockAligned i R.erase ov ∧
            RealisesArcs R blank j ∧
              RotorOracleCorrect blank blank_blockAligned j R o ∧
                VisOracleCorrect blank blank_blockAligned j R.erase ov
```
Witnesses, inside the proof only: the record `observeArcs blank i` (`observeArcs_realises` (StoredArcs.lean:600); at j
`realisesArcs_iff_eq` (SemanticState.lean:83) and the record equality); `actualRotorOracle` (SemanticState.lean:133) and
`actualVisOracle` (SemanticState.lean:152) at i, correct at i by `actualRotorOracle_correct` (SemanticState.lean:138)
and `actualVisOracle_correct` (SemanticState.lean:157), at j through `actualRotorOracle_eq_lapIter`
(SemanticState.lean:144), the rotor equality and `W_returnTime_symbols`, resp. the two-line argument of
`visOracleCorrect_of_visited_eq` (CriterionObservation.lean:59) repeated inline (that module is not imported). These
canonical actual oracles are witnesses inside these semantic proofs, not implementations from stored data.

**The two iffs [S6], [S7]** — `blankReturnDataEq_iff_commonPackage` (ReturnDataBridge.lean:141) and
`blankReturnDataEq_iff_agreeingPackages` (ReturnDataBridge.lean:158), the shape of `DeterminedByData`
(DeterminationEquivalence.lean:47); each ∃-bound oracle (types not printed) is the last argument of
`RotorOracleCorrect … R _` / `VisOracleCorrect … R.erase _` with the same bound R (check (c)):
```
∀ (i j : Nat),
  BlankReturnDataEq i j ↔
    ∃ R o ov,
      RealisesArcs R blank i ∧
        RotorOracleCorrect blank blank_blockAligned i R o ∧
          VisOracleCorrect blank blank_blockAligned i R.erase ov ∧
            RealisesArcs R blank j ∧
              RotorOracleCorrect blank blank_blockAligned j R o ∧
                VisOracleCorrect blank blank_blockAligned j R.erase ov
∀ (i j : Nat),
  BlankReturnDataEq i j ↔
    ∃ R o₁ o₂ ov₁ ov₂,
      RealisesArcs R blank i ∧
        RotorOracleCorrect blank blank_blockAligned i R o₁ ∧
          VisOracleCorrect blank blank_blockAligned i R.erase ov₁ ∧
            RealisesArcs R blank j ∧
              RotorOracleCorrect blank blank_blockAligned j R o₂ ∧
                VisOracleCorrect blank blank_blockAligned j R.erase ov₂ ∧
                  (∀ (c : { c // ¬R.Material c }), o₁ c = o₂ c) ∧ ∀ (u : { u // ¬R.erase.NDom u }), ov₁ u = ov₂ u
```
**The injectivity property [D2]** — `OddBlankReturnDataInjective` (ReturnDataInjectivity.lean:47), printed `Prop`;
independent quantifiers; content only the permitted return data (no label, no `DeterminedByData`); its source is the §9
text (check (f)); `oddBlankReturnDataInjective_iff` (ReturnDataInjectivity.lean:51) unfolds it:
```
OddBlankReturnDataInjective ↔ ∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → i = j
```
**The conditional witnesses [S9], [S10]** — `collision_label_witness` (ReturnDataInjectivity.lean:58), REC
`returns_label_separation` (ReturnSeparation.lean:66) applied to the relation's rotor equality, and
`collision_package_witness` (ReturnDataInjectivity.lean:68): existential in the half-edge; neither asserts a pair.
```
∀ (i j : Nat),
  i < j →
    BlankReturnDataEq i j →
      ∃ e, historyParity blank blank_blockAligned i e ≠ historyParity blank blank_blockAligned j e
∀ (i j : Nat),
  i < j →
    BlankReturnDataEq i j →
      ∃ R o ov e,
        RealisesArcs R blank i ∧
          RotorOracleCorrect blank blank_blockAligned i R o ∧
            VisOracleCorrect blank blank_blockAligned i R.erase ov ∧
              RealisesArcs R blank j ∧
                RotorOracleCorrect blank blank_blockAligned j R o ∧
                  VisOracleCorrect blank blank_blockAligned j R.erase ov ∧
                    historyParity blank blank_blockAligned i e ≠ historyParity blank blank_blockAligned j e
```
**COR-DET and its negation [S11]–[S15]** — `determinedByData_of_oddBlankReturnDataInjective`
(ReturnDataInjectivity.lean:84): [S4], injectivity, `congrArg` at the shared half-edge;
`not_determinedByData_of_collision` (ReturnDataInjectivity.lean:93): the package of [S5] and the half-edge obtained from
`collision_label_witness`, passed to `DeterminedByData` (one pair twice) — the witness's half-edge, never a preselected
one; `oddBlankReturnDataInjective_of_determinedByData` (ReturnDataInjectivity.lean:101): trichotomy and [S3];
`determinedByData_iff_oddBlankReturnDataInjective` (ReturnDataInjectivity.lean:110);
`not_determinedByData_iff_collision` (ReturnDataInjectivity.lean:116), forward by `Classical.byContradiction`:
```
OddBlankReturnDataInjective → DeterminedByData
DeterminedByData → OddBlankReturnDataInjective
DeterminedByData ↔ OddBlankReturnDataInjective
¬DeterminedByData ↔ ∃ i j, i < j ∧ i % 2 = 1 ∧ j % 2 = 1 ∧ BlankReturnDataEq i j
∀ (i j : Nat), i < j → i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → ¬DeterminedByData
```
**The recovery equivalences [S16], [S17]** — `determinedByFiniteObservations_iff_oddBlankReturnDataInjective`
(ReturnDataRecovery.lean:28) through `determination_equiv` (DeterminationEquivalence.lean:103), and
`c2EventualRecovery_iff_oddBlankReturnDataInjective` (ReturnDataRecovery.lean:34) through
`determinedByData_iff_c2EventualRecovery` (C2RecoveryEquivalence.lean:95); the three existing propositions unchanged:
```
DeterminedByFiniteObservations ↔ OddBlankReturnDataInjective
C2EventualRecovery ↔ OddBlankReturnDataInjective
```
These are equivalences of properties. Neither injectivity nor determination is established. No algorithm for recovering
the return index is constructed, and no M6/M7 residual input is eliminated.

**The commission's audit points** ((a)–(n): checks of the correspondence checker; NC: its negative controls; L: the
Lean-level controls of layer (i)):

| audit point | settled by |
|---|---|
| complete record equality and timestamps | (b): [D1] source, three conjuncts, no `.erase`; printed [S1]; NC (1) |
| original restricted oracle domains | §9 binders explicit; layer-(i) `example`s; (c): printed binders, ∃-positions |
| full-function agreement | (d): printed [S4] antecedents, [S7] conjuncts, no `Query` vocabulary; NC (3) |
| absence of oddness from the bridge | (e); no `% 2` anywhere in `ReturnDataBridge.lean`; NC (2); L on [S4] |
| independent indices | (f): [S4]–[S7] over `(i j : Nat)`, no order or equality; [D2] as stated |
| both directions of the common-package iff | (g): printed [S6], [S7] are `↔`; [S4], [S5] present |
| the existential half-edge | (h): [S9], [S10] conclude `∃ … e`; [S15] passes the witness's `e`; NC (6); L on [S9] |
| both directions of COR-DET and its negation | (i): printed [S11]–[S15]; NC (4), (5); L on [S13] |

## §B Still open

The existence or exclusion of distinct permitted-data collisions: `OddBlankReturnDataInjective` is neither proved nor
refuted. By [S14] its failure — equivalently (by [S13], [S16], [S17]) that of `DeterminedByData`,
`DeterminedByFiniteObservations` and `C2EventualRecovery` — is exactly the existence of an ordered pair i < j of odd
blank returns with equal permitted data, of which none is constructed and none is excluded (K14 remains a CANDIDATE).
Also open: Correction 2's duration bound and convex-corner avoidance (PAPER); U1; the elementary steps of the paper
chain listed by the return-separation report as not kernel-checked.

## §C Scope and stop line

Stopped, as commissioned, before: proving or refuting the injectivity property, constructing a collision, formalising
duration bounds or convex-corner avoidance, changing C2/replay budgets, resolving U1, integrating recovery into M6/M7,
eliminating residual inputs, empirical execution and Addendum 4; no concrete trajectory or candidate evaluation,
synthetic example, Golly run, extraction, empirical validation, push, tag or amendment. Nothing is evaluated. The
relation is semantic, not an operational equality test; the bridge itself requires no oddness. The C2 and replay budgets
are unchanged; U1 is unresolved; duration bounds and convex-corner avoidance are not formalised; no collision is
constructed.

## §Verification

Modules: `ReturnDataBridge.lean` (175 lines; imports `SemanticState`, `StageRecord`; 1 def, 7 theorems; import closure
137 modules), `ReturnDataInjectivity.lean` (132; `ReturnDataBridge`, `ReturnSeparation`, `DeterminationEquivalence`; 1
def, 8 theorems; 162), `ReturnDataRecovery.lean` (37; `ReturnDataInjectivity`, `C2RecoveryEquivalence`; 2 theorems;
202): 19 declarations; no `instance`, no other `def`, no auxiliary constant.

Compile rounds (`rounds.txt`): r01 (18:59:45–18:59:49) the combined draft (by `gen_modules.py` from the templates and
the brief's blocks) with a deliberately failing `decide` example: exactly that error; r02 (19:00:05): exit 0, no output;
its tail probe: one error, at the inserted line; r03 (19:01:29–19:01:33) `lake build TurmiteLean.Parity.All`: exit 0,
219 jobs, no warning; r04 (19:01:51–19:01:56) each module silent, each tail probe one error at its inserted line.

Pre-checks (19:03): no comment line begins with a declaration keyword; the 19 names `#check @`-ed, zero diagnostics; no
clash with the 6,059 printed signatures or 271 other sources; none of the six forbidden words, `if_pos`, `if_neg`,
`#eval`, `#reduce`, `example`, `open Classical`, `Decidable`, `decide`; no `% 2`, `historyParity`, `DeterminedByData`,
`Query`, `observation` or `fuel` anywhere in `ReturnDataBridge.lean`; the actual oracles only in the proof of [S5],
`Classical.` only in that of [S14]; the diff over `TurmiteLean` lists only `All.lean`; no import of the `All` module.

Dry audit (19:06:45–19:06:59, generator on a scratch copy): 6,078 signatures; statements and audit exit 0, empty stderr;
10,696 records = the 10,677 prior lines (none missing or changed) + 19 new = the 19 declarations; no equation, unfolding
or simp record; none of an existing name. Refusal rehearsal (19:05:34–19:05:39, scratch replica, shims):
`total: 71 ok, 0 failed` — 70 refusals exit 2, the dangling symlink among them, and the newly protected archive in seven
spellings; the control passed the guard and was stopped by the shim; the docs-tree snapshot 649a14b0… unchanged.

The verifier, ONCE (19:17:36–19:19:54): exit 0, last line `verify_parity: PASS`, zero warning or error lines, 196
`Compiled` lines, 198 files scanned, 6,078 signatures, 10,696 kernel records, 548/1198 preserved
(`verify_parity_output.txt`); statements and audit `cmp`-identical to the dry run;
`scripts/parity/TheoremStatements.lean` (+19 lines) identical to the dry generator's. Axiom sets: all 19 new records
`[propext, Classical.choice, Quot.sound]` (`kernel_footprint.txt`, 19:24:16).

Inclusion check (19:21:11, `inclusion_check.py`): exit 0, 15 PASS — prior signatures and records unchanged, added
exactly the 19 declarations (8, 9, 2 per module), every new record attributed, none of an existing name, every axiom set
standard. Failure test (19:21:26, `determination_equiv` record altered in a scratch copy): exit 1.

Statement correspondence. Layer (i): `statement_conformance.lean.txt` (19:09:16 and 19:21:52, inside the repository):
exit 0, seventeen printed types, no diagnostic, identical outputs; the Lean-level controls ([S4] with `i % 2 = 1 →`,
[S9] with `∀ e`, [S13] with `→`): exit 1, three `Type mismatch` errors. Layer (ii), `statement_correspondence_check.py`,
dry runs: scratch root (19:16:01) exit 0, 74 passed; repository with the report pending (19:22:19) exit 0, 75 passed.
Final run on the repository (19:37:50; the report read through `CORRESPONDENCE_REPORT` from its scratch draft, which
differs from this text only in the result sentences of this paragraph and of §Attribution): exit 0, 76 passed, 0 failed
(`statement_correspondence_check_output.txt`); the checker is re-run on the placed report before the commit. Layer
(iii), its negative controls on mutated scratch copies: (1) [D1]'s record conjunct as an `.erase` equality, (2) printed
[S4] with `i % 2 = 1 →`, (3) printed [S4] with a `Query`-list agreement, (4) printed [S13] with `→`, (5) printed [S14]
without `i < j ∧`, (6) printed [S9] with `∀ (e : LatticeHalfEdge)`; dry runs (19:16–19:17): each checker exit 1 with its
targeted FAIL lines. Final runs on the repository (19:37:59–19:38:02, the same draft): each checker exit 1 with exactly
its targeted FAIL lines (3, 3, 3, 2, 2 and 3), the evidence files and the bridge source unchanged
(`statement_correspondence_negative_control_d1_erase.txt` and five more).

Root `scripts/verify.sh` on a fresh scratch replica (rsync 19:22:48–19:22:51 without `.git`, `backups/`,
`docs/postrelease_*` and every `.lake` entry but `.lake/build`; `lean --version` 4.34.1 inside it): 19:23:02–19:23:44
exit 0, 33 `Compiled`, 738 signatures, 36 files scanned, 1,552 records audited, 548/1198 preserved; its three
regenerated files `cmp`-identical to the tracked copies.

Archives: the 58 (57 `historical` + `docs/m6_return_separation_evidence`), 501 files: 501 OK before (19:04:43) and after
the run (19:20:46), porcelain and `diff --stat HEAD` over them empty. Tracked baseline (19:24:58): 4,713 of 4,717 OK;
exactly four differ — `TurmiteLean/Parity/All.lean`, `docs/m6_return_separation_report.md` (append-only, §0),
`scripts/parity/TheoremStatements.lean`, `scripts/verify_parity.sh`.

Failures and fixes, all in scratch tools (the Lean needed none): the first transcript reader matched `lean` in the
repository path (masked, rerun); a wrapping helper had a syntax error (fixed); my clash check first flagged the module
names in the just-appended `All.lean` imports (it now scans the baseline copy); a checker-fix script stopped on an
over-broad assertion before writing (narrowed, rerun); the footprint comparison crashed on wrapped lines (rejoined).

## §Edits to existing files

`scripts/verify_parity.sh`, exactly four edits (5+ 5−; still 151 lines): (a) the header milestone list gains
`m6-permitted-data-bridge` (lines 13–14); (b) the header archive list gains `docs/m6_return_separation_evidence` (line
42); (c) the python `historical` list gains `'docs/m6_return_separation_evidence'` as its 58th entry (line 99); (d) the
compile loop gains `ReturnDataBridge ReturnDataInjectivity ReturnDataRecovery` before `All` (line 118). `sh -n` passes;
the historical list equals the header list and the orchestrating session's 58 names; the loop has 196 entries, one per
Parity file. `All.lean`: three import lines appended (7,901 → 8,037 bytes, prefix `cmp`-identical); the
return-separation report: the append of §0; `TheoremStatements.lean`: regenerated by the verifier (+19). No other
existing file changed.

## §Clock (GMT; from `date -u`)

| step | time |
|---|---|
| preflight / record written / placed | 2026-11-11 18:40:11 / 18:43:14 / 18:43:31 |
| item-1 correction drafted / appended and prefix verified | 18:51:18 / 18:51:36 |
| first compile round / build of `TurmiteLean.Parity.All` | 18:59:45 / 19:01:29–19:01:33 |
| verifier edits / archive baseline / rehearsal / dry audit | 19:04:13 / 19:04:43 / 19:05:34 / 19:06:45 |
| verifier start / end | 19:17:36 / 19:19:54 |
| archives after / inclusion / conformance / `scripts/verify.sh` replica | 19:20:46 / 19:21:11 / 19:21:52 / 19:23:02 |
| report written | from 19:29 |

## §Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable
5.2 session. Citation check (scratch `citation_check.py`, `python3 -I`): every backticked span outside fenced code
resolves, and the 40 citations of the form name (File.lean:N) point at the declaring lines: PASS.

## Clarification (2026-11-11, appended by the m6-corner-avoidance milestone): the draft chronology of §0

This section was appended by the follow-up milestone (branch `lean/m6-corner-avoidance-2026-11-11`; its commission is
recorded in `docs/m6_corner_avoidance_instruction_verbatim.md`); every byte above it is unchanged.

What was written (§0, lines 51–52): "Lean run by THIS agent before its own append (18:51:36): only `lean --version` at
its preflight (18:40:11) — no `#check` probe and no Lean file. Its first Lean file is the generated combined draft,
compiled at 18:59:45 (round r01)."

The transcript of this report's agent (byte copy, sha256 31495b15…d6af, read with the follow-up milestone's
`transcript_item1.py`; Bash calls numbered from #0; GMT as submitted) shows, in order: #55 (18:51:26.590) the correction
append and #56 (18:51:35.862; `date -u` 18:51:36) its prefix check; #60, #61, #62 (18:58:09.878, 18:58:52.316,
18:59:04.463) the hand-written proof templates `templates/ReturnData{Bridge,Injectivity,Recovery}.lean.tmpl` (docstrings
and proofs by hand, `@@…@@` placeholders for the statements); #63 (18:59:30.394) wrote and ran `gen_modules.py`, which
inserted the statement texts extracted from the brief and wrote the generated combined draft `combined_r01.lean` (with a
deliberately failing `decide` example); #64 (18:59:43.674; `date -u` 18:59:45, 18:59:49) the first compilation, `lake
env lean` inside the repository: exit 1, exactly the deliberate `decide` error (round r01). 18:40:11 is the preflight's
`date -u` line (#10). All agree with the orchestrating session's review.

Clarified reading, narrowly: the first Lean text of the commissioned modules written by that agent was the hand-written
proof templates, not the generated combined draft; the combined draft is the first Lean file that was compiled; both
followed the correction append. §Verification's compile-rounds paragraph (line 237) already names the templates and the
generator. Everything else in that §0 and in the report stands.
