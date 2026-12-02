# M2: the focused driver's archive guard repaired; component K and anchor E audited on paper

Branch lean/m2-focused-archive-guard-component-k-anchor-e-2026-12-01; baseline commit
b6363a65edbba1b33ecfabc65a33be55ebb675a9 (parent efe781adb7b75779cb82aa434c9eac8e3acf7dcb). Evidence paths below are
relative to docs/m2_focused_archive_guard_component_k_anchor_e_evidence/.

## Summary

The focused driver's guard accepted a new child of an existing archive (reproduced by control K1 on the base
script). The repaired guard refuses, before creating anything or running Lean or Lake, every destination
at or beneath a protected archive — by reserved name, archive identity anywhere on the resolved chain, _evidence name
or toolchain.txt marker — with status 2 and a reason, keeping exclusive leaf creation. Controls in disposable replicas
on case-sensitive and case-insensitive images met every expectation (381/380 cases); the session's independent
sample (54 cases on the accepted version) found no departure from the specification. The one production run passed;
its five outputs equal the base commit's byte for byte.

The paper audit, source reading only, excludes no terminal pair and is inconclusive; its new results are paper
deductions, not kernel-checked. Under the hypotheses: K persists as a curve up to offset ρ; for ρ ≥ 4 no anchor of the
library (B1–B3, C, D, E) has K as its curve at either base return — it is not shown that the base data cannot force
one, and showing that they do would be the exclusion; at ρ = 3 an anchor E on K can exist in at most one history;
every terminal pair needs an anchor-free curve at one odd blank return. First unsupported implication: the hypotheses
⟹ h_u⟨x, b⟩ = h_v⟨x, b⟩.

## Part A — the focused driver's archive guard

**A1 The finding, reproduced.** The commission: `In scripts/plateau_slide_failure/verify_plateau_slide_failure.sh, the parent-directory check and exclusive mkdir at lines 53–61 accept a new child of an existing archive.`[C:11]
Control group K1 ran the base script in a replica on both images (ACTUAL). For EVIDENCE set to
docs/m2_plateau_mask_arcs_slide_failure_evidence/focused_rerun, and for a child of that archive's focused/, the base
script created the directory and called the lake shim (lake env lean --version, then lake build), ending with status 97,
the shim's own. The repaired script refused both with status 2 (class marker): it created nothing, made no shim call,
and the fixture snapshot stayed equal (guard/controls/results_cs_r7.tsv, results_ci_r7.tsv).

**A2 The guard as repaired** (guard/guard_change.diff: 389 lines inserted, 10 deleted; the script grows from 96 to 475
lines).
- **Where it sits.** Between the base's first checks (unchanged) and the exclusive mkdir, a shell function runs one
  Python program (python3 -I, Python 3.10 or later, from a quoted here-document). 
- **The checks, in order.**
  1. The leaf (., .., empty, control characters).
  2. The parent must exist as a directory, resolved strictly.
  3. The destination must not exist as a file, a directory or a dangling link.
  4. docs/ of the working directory is resolved strictly.
  5. G3b: a stat of each of the 80 reserved names of docs/ (through links), one listing of docs/, and a stat of every
     entry whose casefolded name ends in _evidence. Each directory found becomes an archive identity.
  6. A walk from the resolved parent up to /. For each directory: its own lookup, the toolchain.txt marker, its
     archive identity, and, strictly beneath docs/, the _evidence name.
  7. For a first component beneath docs/: the reserved spellings, the case-mode probe and the unknown-mode treatment
     of ambiguous spellings, as in the reference.
- **Refusal form.** Status 2; two lines on standard error, "verify_plateau_slide_failure: refused (<class>):
  <reason>" and "Nothing was created, built or written."; nothing on standard output (the placed script, lines 402
  and 423–424). The classes are leaf, parent, exists, lookup, marker, archive, reserved, unknown-mode and internal.
  Neither Lean nor Lake runs. Every lookup is three-valued: an I/O or permission error on a needed lookup refuses (lookup).
- **Retained.** The existing-directory parent; exclusive creation of the leaf by mkdir -- (an existing file, directory
  or dangling link refuses); a leaf beginning with a hyphen read as an ordinary pathname.
- **Reference.** scripts/verify_parity.sh, unchanged (its destination guard is lines 142–320): the reserved names, the
  case-insensitive _evidence suffix, the marker and the probe. Departures, with reasons in guard/spec_check_v2.txt:
  - (a) "beneath docs/" is decided by the identity of a chain directory;
  - (b) destinations outside docs/ stay eligible (the reference refuses them all);
  - (c) lookups are three-valued;
  - (d) the marker is checked on the whole chain up to /;
  - (e) archive identities are checked on the whole chain, for reserved names and _evidence entries, through links;
  - (f) docs/ is resolved once, strictly;
  - (g) the G3b lookups run for every destination, and any of their failures refuses every destination;
  - (h) the probe makes its own second listing, so the reference's probe is unchanged.
- **Why G3b.** The session's sample of candidate v1 found two planted probes accepted. In each, a reserved name or an
  _evidence entry of docs/ was a link to a folder outside docs/, and a child was spelled in the target. That was a gap
  in the session's own specification G0–G9. The session added G3b (archive identities on the whole chain), and
  candidate v2 implements it (guard/candidates/diff_v1_v2.txt: 5 hunks, 67 lines added, 43 removed).

**A3 The commission's cases against the controls.**
- **Harness.** The harness of record, guard/controls/gka_guard_controls_v2.py, runs the actual entry point in
  disposable replicas, with lake and lean shims first on PATH. It used two disposable images, case-sensitive APFS (CS)
  and APFS (CI), with modes taken from diskutil info.
- **What each run records.** Every case runs on the base script and on the repaired one. A refusal must show status 2,
  its class, no created path, no shim call and an unchanged snapshot. An acceptance records the resolved destination
  and the shim calls.
- **Runs of record, r7.** CS: 762 runs, 381 cases. CI: 760 runs, 380 cases. Every expectation was met. Per mode, 16
  base runs of K14 were recorded without an expectation.
- **SIMULATED and ACTUAL.** SIMULATED means a labelled fault injected into one of the guard's file-system lookups, or a
  fake python3; there are 42 SIMULATED cases per mode. All other runs are ACTUAL.
- **Earlier runs** (guard/controls/earlier_runs/): consoles, result and derived tables, the first harness, and per
  run its summary.txt, script_used.py and diskutil outputs; the per-case logs of those runs (results.jsonl,
  guard_log.txt) are not placed, for size. Both r7 run folders are complete.

Counts are CS/CI; A = accepted, R = refused.

| Group | Commission's case | Cases | Base → repaired |
|---|---|---|---|
| K1 | fresh child of the F2/F3 archive; child of its focused run | 2/2 | A→R all |
| K2 | direct and deeper children of a frozen-M6-shaped archive | 8/8 | A→R all |
| K3 | archives with and without markers, nested children | 9/9 | A→R all |
| K4 | marker-only directories, in docs/ and in scratch | 10/10 | A→R all |
| K5 | the 80 reserved names, the M6 scratch archive, absent reservations | 168/168 | A→R 161/165, A→A 3/0, R→R 4/3 |
| K6 | symlinked parents, aliases into archives | 13/13 | A→R 10/10, A→A 3/3 |
| K7 | dot segments, relative and absolute | 10/10 | A→R 6/6, A→A 4/4 |
| K8 | case-folded spellings; distinct case-sensitive sibling | 5/4 | A→R 1/3, A→A 1/0, R→R 3/1 |
| K9 | unrelated fresh scratch destinations, absolute ones included | 10/10 | A→A all |
| K10 | existing leaf or link | 8/8 | R→R all |
| K11/K12 | repeated run; child of a completed focused run | 8/8 | A→R 3/3, A→A 2/2, R→R 3/3 |
| K13 | leaves beginning with a hyphen | 16/16 | R→A 4/4, A→A 4/4, R→R 8/8 |
| K14 | unset, empty, ., .., /, control characters | 16/16 | A→R 3/3, R→R 13/13 |
| K15 | unsearchable or looping parents | 4/4 | R→R all |
| K16 | inconclusive lookups (29 SIMULATED, 1 ACTUAL) | 30/30 | A→R 24/25, A→A 6/5 |
| K17 | archive identities on the whole chain (13 SIMULATED, 34 ACTUAL) | 47/47 | A→R 35/35, A→A 7/7, R→R 5/5 |
| X | further cases of the subagent | 17/17 | A→R 10/10, A→A 6/6, R→R 1/1 |

- **Outcomes of the repaired script (CS/CI).** Refusals: archive 113/113 (112 by identity, 1 by the _evidence name,
  K17.N1), reserved 84/88, marker 43/46, lookup 32/32, exists 22/23, parent 13/9, leaf 9/9, internal 7/7,
  unknown-mode 4/4; the base's own first checks, unchanged, 3/3 (unset 2, root 1); the mkdir race 1/1, refused by the
  exclusive mkdir (L1), not by the guard. In all 331/335 refusals, each with status 2, and 50/45 acceptances, each
  ending with the shim's status 97.
- **Where the volumes differ.** Only in K5 and K8, through case variants (distinct names on CS, one name on CI), and in
  K16.S10a, where the case-mode probe answers conclusively.
- **The four R→A cases** are hyphen leaves that the base's mkdir read as options.

**A4 The session's independent sample** (guard/session_sample/). On candidate v1 the session ran 39 cases.
- **v1, scratch volume:** 37 met; the two planted probes were not met.
- **v1, case-sensitive image:** 35 met. Not met were those two probes and two cases whose own note says the
  case-sensitive outcome is the opposite one.
- **First run of v1:** void, because of the session's PATH order (python3 3.9.6 found first).
- **Candidate v2:** 54 cases; 54 met on the scratch volume and 52 on the image, the two others being the same two
  opposite-outcome cases.
- **Base script, dry run of the first 39 cases** (sample_base_dryrun2_results_scratch_volume.json): 34 accepted,
  5 refused.
- **v1 r3, the 54 cases on candidate v1, scratch volume** (sample_v1_r3_v2cases_results_scratch_volume.json): 43
  met; the 11 not met are the two planted probes and nine of the cases added for G3b (T1–T4, T6, T8–T10, T12).

**A5 The one production run.** The destination was gka_run/focused_out, a fresh directory under an ordinary, existing
and empty scratch parent of the session's scratch folder.
- **The run.** Start 01:04:37 UTC, end 01:04:52 UTC, exit 0. The last of 308 lines was
  "verify_plateau_slide_failure: PASS". python3 was the pyenv shim (Python 3.13.12); lake was /opt/homebrew/bin/lake.
- **The five files.** Each equals the base commit's blob (by sha256 and by cmp, in step 4 of Phase 2):

| File | Bytes | sha256 |
|---|---|---|
| plateau_slide_failure_kernel_axiom_audit.txt | 2636 | a2fa0f9a26b85d521c2e4fc41b6500647bac223ef11930a03cbd855d80a0b8f0 |
| plateau_slide_failure_kernel_declarations.txt | 5859 | 0e9c24588f66b9745f6550b9db3f1c7ff06ddcb040d80892e675efb31ce9296a |
| plateau_slide_failure_kernel_identities.txt | 10143 | d117ca6641d4024cee0f1ed9566f3666eb348bf1820b8620aa2d63e13090d74e |
| plateau_slide_failure_theorem_statements.txt | 2406 | 4510d32893ff852b720999e3bcb499572c66cd6a14d7ad5583da6da5b076b18a |
| toolchain.txt | 106 | 20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e |

- **The session's comparison** (focused_run/session_cmp_of_five_outputs.txt). For each of the five files, cmp
  against the base commit's blob (read with git cat-file) and against the working-tree file of the earlier archive
  exits 0; rerun and recorded at 02:50:39 GMT, first made at 01:08:44 GMT without a saved record.
- **Signatures and declarations.** "Signatures captured for 3 public theorems; they equal the expected statements byte
  for byte". The kernel dependency audit passed for 18 declarations (3 public theorems, 3 private, 12 generated; by defining module, MaskArcs 11 and SlideFailure 7, as the captured
  output states in focused_run/focused_run_output.txt).
- **The captured output** (focused_run/output_vs_record.diff) differs from the record in 4 blocks, all in Lake's build
  replay log:
  - StoppedShadow's 22-line block is printed later;
  - four job counters shift (164→178, 172→171, 177→176, 178→177);
  - the lines are the same multiset once the counters are blanked.
  
  This is consistent with a different replay order of cached modules; the five outputs do not depend on it.

**A6 Limits and open points**, as they stand for the placed script:
- L1 between the guard's lookups and the mkdir, only the exclusive mkdir protects;
- L2 an archive name deeper than docs/'s own entries that is a link out of docs/ is recognised only by the marker in
  its target;
- L3 outside docs/, an archive is recognised by its marker, or by its identity when a name of docs/ leads to it;
- L4 an unmarked, unreserved archive not named *_evidence is not recognised (as in the reference);
- L5 a toolchain.txt anywhere on the chain refuses, but a run directory left without one is not protected;
- L6 docs/ is the working directory's;
- L7 without python3 3.10 or later on PATH, every destination is refused;
- L8 destinations outside docs/ face only the leaf, parent, exists, marker and identity rules: nothing else of the
  repository is policed (a fresh destination under scripts/ or TurmiteLean/ is accepted, as by the base script; the
  commission asked for the protection of archives);
- L9 the here-document's temporary file in TMPDIR;
- L10 before Python 3.13.4/3.12.11, strict realpath dissolves file/.. lexically.

Two further consequences:
- an archive name of docs/ that leads to a directory high up refuses every destination beneath that directory
  (K17.UP1);
- a refusal by archive identity or by a G3b lookup names an entry of docs/, so a refused production run's output
  belongs in private.

**Who decided what.** The specification (G0–G9 and G3b), the acceptance of the subagent's design answers, and the
independent sample are the session's. The implementation, the control harness and every control and production run
are the subagent's.

## Part B — the paper audit

**B0 Status words and hypotheses.**
- **Method.** Source reading and symbolic reasoning only; nothing was evaluated, enumerated or simulated
  (`The paper phase is source reading and symbolic reasoning only.`[C:45]).
- **Status words.** KT: an inherited kernel-checked theorem or definition, statement read at the cited line. EP: an
  earlier paper deduction. NP: a new paper deduction of this milestone, not kernel-checked. OPEN: not derived. No paper
  deduction is called proved.
- **Party marks.** "both": the subagent's blind pass (paper/blind_pass.md) and the session's closed note
  (paper/session_note_closed.md), each reached independently. "subagent": the pass only. "session, checked": a step of
  the note that the subagent checked (paper/review_of_session_note.txt).
- **The hypotheses (H).** u % 2 = 1, v % 2 = 1, u < v, BlankReturnDataEq u v, FirstSinglePass u v ρ, and
  ¬ BlankReturnDataEq (u + 2) (v + 2). `terminal_sliding`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:187]
  reaches such a pair from any ordered odd collision, with `n = 0 permitted`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:21],
  so no predecessor is used. Moreover ρ ≥ 3 (`firstSinglePass_three_le`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:168]).
- **Notation.** σ_r = lapIter r Parity.blank; T_r is its tiling and Γ_r its origin curve. h_r = historyParity
  Parity.blank blank_blockAligned r is the crossing count mod 2. δ = labelDifference u v = h_u + h_v, and
  M = returnMask u v = changeMask δ.

**B1 The equal base data.**
- **Unfolded.** `BlankReturnDataEq`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:57] consists of (V) equal visited sets,
  (Rot) equal rotor fields and (Rec) equal records `stageRecord`[M2:TurmiteLean/Parity/StageRecord.lean:35], whose ten
  fields describe σ and its lap.
- **T_v = T_u.** `tiling`[M2:TurmiteLean/Parity/Symbols.lean:37] is a function of the rotors, so T_v = T_u and their
  curves coincide (NP, both).
- **What passes up to ρ.** Through `field_shadow_upto`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:70]
  and the toggle lemmas, T_{v+k} = T_{u+k}, Γ_{v+k} = Γ_{u+k} and the visit counts agree for k ≤ ρ.
  `zero_below`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:97] holds only for k < ρ, so
  `onCompanion_toggleOn`[M2:TurmiteLean/Parity/ComponentToggle.lean:266] gives equal companions, sites and exchange
  sets only for k < ρ. `labelDifference_shift`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:240]
  holds for k ≤ ρ + 1. These consequences are NP, both.
- **Terminality.** It is exactly the inequality of the records at u + 2 and v + 2, because visited sets and rotors agree
  there (NP, subagent).
- **Symmetry.** Every hypothesis except u < v is symmetric in u and v, FirstSinglePass v u ρ included (NP, subagent).

**B2 The witness, K and the disputed equality.**
- **The two alternatives.** By `terminal_alternatives`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:63],
  either ρ = 3, or ρ ≥ 4 with a mask cell on a lap-(u + 3) companion.
- **ρ = 3.** x is a contact cell, which lies on a lap-(u + 2) companion
  (`contact_cell_on_companion`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:88], offset ρ − 1). s is a
  side there, on x's role arc on Γ_{u+3} (NP, subagent).
- **ρ ≥ 4.** x is the alternative's mask cell and s a side on its companion; at ρ = 4, x may be a contact cell.
- **b and F2.** b is a side off the arc of s (`exists_other_side`[M2:TurmiteLean/Parity/DecisionDomains.lean:251]).
  F2, `returnMask_arcs_before_firstSinglePass`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:135] (KT,
  proof read), at k = 2 resp. 3 gives δ⟨x, s⟩ = 0, h_u⟨x, s⟩ = natParity k and δ⟨x, b⟩ = 1. Its proof carries x's tile
  back to T_u.
- **K.** K is the T_u curve through ⟨x, b⟩. δ = 1 on K by
  `labelDifference_admissible`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:59] and
  `AdmissibleChange.constant_on_connected`[M2:TurmiteLean/Parity/AdmissibleChange.lean:146]. K is also the T_v curve
  (NP, both).
- **The disputed equality, at the named half-edge.** (E_K): historyParity Parity.blank blank_blockAligned u ⟨x, b⟩ =
  historyParity Parity.blank blank_blockAligned v ⟨x, b⟩. Under (H) it is false; deriving it from (H) would exclude the
  pair (`Such equality at one identified half-edge of K would contradict its label difference 1.`[C:23]). Only now are
  h_u(K) := h_u⟨x, b⟩ and h_v(K) := h_v⟨x, b⟩ defined; they are constant on K
  (`historyParity_connected`[M2:TurmiteLean/Parity/DecisionAnchor.lean:67]).
- **K versus M versus supp δ.** supp δ is a union of T_u curves, of which K is one. M is a set of cells: those whose two
  arcs carry different δ (the converse direction uses `arcEntry_pair`[M2:TurmiteLean/Parity/Symbols.lean:119]). A cell
  with both arcs on K is not in M (`not_changeMask_of_both`[M2:TurmiteLean/Parity/AdmissibleChange.lean:107]), and a
  mask cell may lie on another curve of supp δ (NP, both).

**B3 Locating the witness.** F3, `two_step_slide_fails_iff`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:64]
(KT, proof read): the slide fails iff some cell of M lies in `Node7Domain`[M2:TurmiteLean/Parity/DecisionDomains.lean:189]
or `Node11Domain`[M2:TurmiteLean/Parity/DecisionDomains.lean:193] at u.
- **ρ = 3.** The node-7 witnesses are exactly the contact cells (NP, both). A node-11 witness has count 0 at u + 3, so it
  is never a contact cell (NP, session, checked). The selected x is a witness by choice; it is not identified with the
  existential one.
- **ρ = 4.** No node-7 witness exists. The witnesses are exactly the mask cells on lap-(u + 3) companions: every contact cell is one, and a witness need not be a contact cell, since the node-11 domain asks no pass at
  u + 4 (NP, both).
- **ρ ≥ 5.** A witness's δ = 0 arc carries h_u = natParity 3 = 1 (F2 at k = 3); a contact cell's carries
  natParity (ρ − 1) (F2 at k = ρ − 1). A mask cell has one δ = 0 arc, so for odd ρ no witness is a contact cell; for
  even ρ ≥ 6 this is OPEN (NP, both, by different routes).

**B4 The anchors.**
- **The library.** The anchors are (B1)–(B3) and (C) (`These are sufficiency results: a curve without a recognised anchor is simply not decided`[M2:TurmiteLean/Parity/Anchors.lean:28]),
  E, and the axis anchor D (`(1) the cache lookup — a hit returns the cached label; (2) the E test; (3) the core probe (B1–B3, C);`[M2:TurmiteLean/Parity/TracingD.lean:11]).
- **B1–B3 and C.** Their anchor cells carry δ = 0 on every side, by admissibility's zero fields, so K passes none at u
  (EP); the anchor cells at v are the same cells (NP, both). This holds for every curve of supp δ.
- **D.** By `blank_axis_zero`[M2:TurmiteLean/Parity/AxisZero.lean:124], valid at every return, a K meeting the mirror
  line would give h_u⟨x, b⟩ = 0 = h_v⟨x, b⟩. So K, and every curve of supp δ, misses the line (NP, subagent; the
  statements were read by the session).
- **The observation at u + 2** is retained: `the anchored label is h_u(K) at the untouched x and differs between the histories: the terminal failure.`[M2:docs/m2_verifier_repair_terminal_contact_report.md:127]
  The anchors (B2) and (B3) read their value from the record at u + 2.
- **Fields.** Available and equal: the visited sets, the rotors, the ten base record fields, and their KT consequences;
  none of them sees K. Denied: the records at u + 2 and v + 2.
- **x.** Its role arc carries δ = 0, so x supplies no E anchor (NP, both). Under E_recognised's premises, the entry other
  than the normalised start is the role arc's (`entry_other_arc`[M2:TurmiteLean/Parity/DecisionAnchor.lean:255]), so
  connectivity fails at x (NP, session, checked).
- **An arbitrary decision cell z on K.**
  - Node 7: its role arc on Γ_{u+3} carries δ = 0, so z ∈ M is a contact cell at offset 3; for ρ ≥ 4 no node-7 cell is
    on K.
  - Node 11, ρ ≥ 4: its fossil arcs carry δ = 0, so z is a witness met on its other arc.
  - Node 11, ρ = 3: three cases — z ∈ M with K on the non-fossil arc; z ∈ M with K on a fossil arc; or z ∉ M with both
    arcs in supp δ (NP, subagent; the session withdrew its own bullet).
  - Both arcs on K: then z ∉ M, F2 does not apply, and z keeps its symbol in both histories through offset ρ. This is possible only for a node-11 cell at ρ = 3, and there only in the history whose label on K is 1; whether it
    occurs is not established (B10) (NP, both).
- **What the data force.** The base data force no such cell, no valid context on K and no anchor encounter (NP, both).

**B5 The exact E premises** (i ∈ {u, v}).
- **Node 7.** `node7_E_history`[M2:TurmiteLean/Parity/DecisionAnchor.lean:95] needs i odd, y ∈ Node7Domain i, a side a
  on Γ_{i+3}, and connectivity in the base tiling T_i of ⟨y, b⟩ with ⟨y, a⟩. It gives h_i⟨y, b⟩ = 0.
- **Node 11.** `node11_E_history`[M2:TurmiteLean/Parity/DecisionAnchor.lean:102] needs z ∈ Node11Domain i, a side f
  attached by lap i + 3 of that history (connected in T_{i+3}), and base-tiling connectivity. It gives h_i⟨z, b⟩ = 1.
- **History v.** The node-7 premises use Γ_{v+3} = Γ_{u+3}; the node-11 premises use lap-(v + 3) companions, which equal those of u + 3 for ρ ≥ 4; at ρ = 3 they differ through the sites at the contact cells (B6).
- **The context.** `ValidContext`[M2:TurmiteLean/Parity/DecisionAnchor.lean:174] is the domain together with a role side
  off whose arc the start lies (the other arc). `E_history`[M2:TurmiteLean/Parity/DecisionAnchor.lean:229] gives the
  value 0 at node 7 and 1 at node 11.
- **The decision bit.** `E_bit`[M2:TurmiteLean/Parity/DecisionAnchor.lean:243] gives bit 0 in both kinds, so the bit
  alone does not identify the label.
- **Recognition.** `E_recognised`[M2:TurmiteLean/Parity/DecisionAnchor.lean:287] needs RealisesArcs, a correct permitted
  rotor oracle, a valid context, an entry e at the cell distinct from the normalised start, and base-tiling
  connectivity. It returns the validity's role side, connected to the start. It never supplies validity (NP, both).
  The traversal premises are shared between the histories once one record and one oracle serve both returns, which is
  not established (NP, subagent).

**B6 Which premises transfer.**
- **The endpoint.** `labelDifference_zero_on_gamma`[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:93] holds
  for k ≤ ρ, endpoint included. Hence every node-7 role side of either history is off K: no node-7 E anchor has K as its
  curve, for every ρ ≥ 3 (NP, both).
- **The strict conditions.** F2's first conjunct holds for every half-edge on a lap-(u + k) companion, k < ρ, whatever
  its cell; its proof never uses the mask hypothesis (NP, both: the session's G1). So for ρ ≥ 4 every fossil side
  carries δ = 0, and no node-11 E anchor of either history lies on K (NP, both). F2's third conjunct, the mask property,
  does not extend to z ∉ M.
- **Persistence derived from (H)** (NP; session, checked; the locality link added by the subagent).
  - Every cell with a side on K has count 0 at u + m for m < ρ. Otherwise it has a side on Γ_{u+m} with δ = 0 and one
    on K with δ = 1, so it lies in M, which zero_below forbids.
  - KT `connected_iff_of_untouchedDuring`[M2:TurmiteLean/Parity/RequestPersistence.lean:123] then makes K the T_{u+m}
    curve and the T_{v+m} curve through ⟨x, b⟩, for every m ≤ ρ.
  - This is not base-tiling equality: it uses zero_below and the mask, that is the collision, and it holds for the
    curves of supp δ, not for arbitrary curves. With it, D holds in T_{u+m} too, since the T_{u+m} curve through K is K (NP,
    subagent).
  - Labels persist as well: h_{u+m} = h_u(K) on K for m ≤ ρ + 1
    (`historyParity_blank_const_off_gamma`[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:69]; NP, subagent).
- **The companion anchor** (NP, subagent). A half-edge of K on a lap-(u + m) companion, m ≤ ρ + 1, forces
  h_u(K) = natParity m (by F1, `companion_history_label`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:81],
  private); likewise at v. So K meets no lap-(u + m) companion for m < ρ, and no companion attached at one offset m ≤ ρ + 1 in both histories.
- **The contact lap at ρ = 3.**
  - Off M, the sites of the two laps agree (`exchanged_single_iff`[M2:TurmiteLean/Parity/Lap.lean:167]); each contact
    cell is a site in exactly one history (`exchange_decisions_opposite`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:146])
    (NP, subagent).
  - The history w with h_w(K) = 1 is the one exchanging x (`node7_exchange_history`[M2:TurmiteLean/Parity/DecisionDomains.lean:296]).
  - In w, K is itself the lap-(w + 3) companion attached at x. Its cells on Γ_{w+3} are contact cells; its others are
    node-11 cells whose arc on K is a fossil arc (NP, session, checked). A node-11 E instance on K exists in w exactly
    when K passes such a cell on both arcs (NP; this sharpening is the subagent's, from its review).
  - In the other history no E instance has K as its curve (NP, both).
- **Some side, a common side, recognition in both.**
  - A fossil side in each history (`node11_has_fossil_arc`[M2:TurmiteLean/Parity/DecisionDomains.lean:321]) matters only
    if it lies on K.
  - A common fossil side on K is impossible under (H) for every ρ ≥ 3, by F1 and the label shift, without E. Proving
    that the data force one would itself exclude the pair.
  - Recognition in both histories is impossible, as are distinct sides or sites forcing one value (NP, both).
  - These exclusions use δ(K) = 1: they are the contradiction read backwards (NP, session, checked).
- **Domain transfer.** Node7Domain(v) = Node7Domain(u) for ρ ≥ 3, and Node11Domain(v) = Node11Domain(u) for ρ ≥ 4 (NP,
  subagent).

**B7 Verdict by case.** In every case the chain ends in the corrected B7's
`First unsupported implication (OPEN; both): BlankReturnDataEq u v ⟹ h_u(K) = h_v(K), which would contradict δ(K) = 1.`[M2:docs/m2_verifier_repair_terminal_contact_report.md:137]
At the named half-edge: (H) ⟹ (E_K) is not established.
- **ρ = 3: no exclusion.**
  - Chain: (H) (B0, B1) → x a contact cell, F2 at k = 2 (B2, B3) → K, δ = 1 (B2) → B1–B3 and C off K by the zero
    fields, D by the axis-zero theorem, node-7 E by the endpoint, node-11 E at most one-sided (B4, B6) → it stops at
    (E_K); in full, paper/blind_pass.md, section 4.
  - B1–B3, C, D and node-7 E never apply to K; node-11 E applies in at most one history, with value 1.
  - Strictly weaker necessary conditions: K misses the mirror line; K is the T_{u+m} curve for m ≤ 3; K avoids every
    companion common to both histories at one offset m ≤ 4; at the return whose label on K is 0, K is anchor-free.
- **ρ = 4: no exclusion.**
  - Chain: (H) → a node-11 witness x, F2 at k = 3 (B2, B3) → K, δ = 1 → B1–B3, C and D off K (B4), node-7 E by the
    endpoint, node-11 E by companion agreement (B6) → it stops at (E_K); in full, paper/blind_pass.md, section 4.
  - Under (H), for every decision cell and in both histories, no anchor E has K as its curve; with B1–B3, C and D, no
    anchor of the library decides K at u or at v (NP, both; D: subagent). Its logical form: (H) ⟹ no base-return
    anchor on K. An argument that the base data force such an anchor on K would be the exclusion itself; it is not
    shown that the data cannot force one. This is more than the corrected B7 derived, which said of E only that
    `it does not show that route closed`[M2:docs/m2_verifier_repair_terminal_contact_report.md:139]; it is not an
    exclusion.
- **ρ ≥ 5: no exclusion.** The chain and the anchor statement are those of ρ = 4 (F2 at k = 3 < ρ). For odd ρ the
  witness is not a contact cell; for even ρ ≥ 6 this is OPEN.
- **One history** (NP; session, checked; the subagent extended the quantifier). Every curve of supp δ is anchor-free at
  the return where its label is 0, and for ρ ≥ 4 at both returns. So every terminal pair needs an odd blank return
  carrying an anchor-free curve. Anchor completeness, which is not established, would exclude every terminal pair.
- **Quantifiers.** At kind level, every node-7 E anchor and, for ρ ≥ 4, every node-11 E anchor. At class level, every
  common fossil half-edge, every pair of E instances from the two histories, and every curve of supp δ (for D and
  B1–C). These exclude configurations; no terminal pair or family is excluded.
- **What a successful argument would exclude.** Showing from (H) that one listed configuration is forced, or proving
  completeness, excludes every terminal pair for which it holds. Every collision with ρ ≤ 4 is terminal
  (`slide_requires_five`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Slide.lean:72]). Excluding a family of terminal pairs excludes every ordered odd collision whose terminal pair — the pair that
  terminal_sliding reaches — lies in that family. All cases together would settle odd blank-return data injectivity.

**B8 Circularity.**
- (E_K) is never assumed, and every exclusion is conditional on (H).
- Neither injectivity nor determination is used.
- Only the KT consequences of the base data are used, never the records at u + 2.
- By the u ↔ v symmetry, deriving a one-history value of h on K would give (E_K).
- No freely labelled configuration is presented (the session withdrew its own).

**B9 New deductions and candidate lemmas.**
- **New deductions.** The blind pass's NP1–NP31 (party in paper/review_of_session_note.txt), together with the
  session's checked items: persistence of K (whose link is KT), K as the fossil at ρ = 3, the one-history condition,
  the failure of recognition at x, and the node-11 witness at ρ = 3.
- **Candidate lemmas** (prose only; no Lean written):
  - G1: δ = 0 on lap-(u + k) companions, k < ρ (both).
  - G2: a half-edge with δ = 1 lies on neither Γ_{u+3} nor Γ_{v+3}, and, for ρ ≥ 4, on no lap-(u + 3) or lap-(v + 3)
    companion (session, checked; the subagent's CL2 is its corollary).
  - CL1: companion contact on supp δ (subagent).
  - CL3: δ q = 1 ⟹ ¬ MeetsLine q (subagent).
  - CL4: domain transfer (subagent).
  - CL5: label persistence on supp δ (subagent).
  - G3: at ρ = 3, not both histories carry a node-11 role side on K (both).

**B10 Not established.**
- Whether (H) forces any configuration of B7, and whether anchor completeness holds.
- Node11Domain transfer at ρ = 3.
- Whether node-11 E on K occurs at ρ = 3.
- Even ρ ≥ 6.
- Anchors at later returns.
- Whether one record and one oracle serve both returns.
- K beyond offset ρ.
- The reflection symmetry of δ.
- Whether an anchor-free curve exists at any odd blank return (the one-history condition): not examined; the
  commission forbids enumeration.
- Not a gap, settled by source reading: Parity.blank (Highways) and blank (TurmiteLean.Parity) are definitionally
  equal, since the kernel-checked MaskArcs.lean:140 type-checks only so (the session's reading, checked; three
  definitions are named blank, only one a SymbolField).

## Part C — provenance

**What was run, and by whom.** This text was frozen before the placement. The placement (by the session, by
script, from the two staged trees), the subagent's check of the placed tree and the commit are recorded in the
commit message and in the session's hand-back, not here.
- **The subagent:**
  - every control suite of the guard, in disposable replicas with shims first on PATH, on disposable CS and CI images
    attached under its scratch folder (runs r1–r8; r7 of record; the others in guard/controls/earlier_runs/);
  - the static checks of both candidates;
  - the placement of candidate v2;
  - the one production run, launched once in the background;
  - the blind pass, the review of the note and this text, all by source reading.
- **The session:**
  - its sample of the guard (v1 runs r1 (void) and r2, v2 run r1), on its scratch volume and a case-sensitive image;
  - its script audits of the subagent's record;
  - its note and its citation check of the pass;
  - its read-only checks: the state checks with the three hash lists, and the cmp of the five outputs;
  - by its own-commands check (02:25 GMT; process/session/session_commands_check_output.txt), 0 commands with lean
    or lake as a command word, 0 starting the verifier, 0 starting the focused driver, 6 starting its sample in
    replicas.
- **Not rerun.** The nanoda and full-verifier records stay prior evidence:
  `The five-file focused comparison suffices for this guard-only change.`[C:19]

**Credits.**
- **The session:** the specification G0–G9 and G3b, the acceptance of the design answers, the sample, the note with
  its own two corrections, and the audits.
- **The subagent:** candidates v1 and v2, the control harness and all control runs, the placement of candidate v2, the production run,
  the blind pass, the review and this text.

**Failures, reruns, breaches and harness displays.**

*The subagent, from its logs (UTC):*
- **Failures:**
  - F1, 23:59:17 (1 December): its static check misread an aligned insertion; corrected copy.
  - F2, 00:13:59: its harness required an unreachable fault (K16.S12b); rerun as r2.
  - F3, 00:21:11: case labels with the letters "report"; rerun as r4.
  - F4, 01:07:02: its positional output check was ill-posed; the aligned check holds.
  - F5, 02:08:12: its renumbering script stopped on its own assertion; rerun.
  - F6, 02:43:57 (Phase P2): an Edit whose target spanned a line break failed; redone alone.
  - F7, 02:46:01 (Phase P2): a display of its own log truncated by its cut; rerun.
  - F8, 03:08:57 (Phase P3): its controls README over the 450-word limit; rewritten and restaged.
  - F9, 03:19:03 (Phase P4): its display of two diffs printed nothing (not in unified form); rerun as a raw display.
  - F10, 03:21:34 (Phase P4): its final staging stopped at its own word-count check (controls README, 467 words
    against 450); shortened and rerun.
  - F11, 03:22:03 (Phase P4): the rerun stopped at the same check (455 words); one sentence shortened; rerun.
- **Breaches:**
  - B1, 23:59:38, and B2, 00:18:52: two tool calls in one message.
  - B3, 00:21:11: the scratch names of F3.
  - B4, 00:29:54: relative pathspecs.
  - B5, 00:29:54: a shim starting /bin/mkdir.
  - B6, 02:43:57 (Phase P2): two Edit calls in one message.
- **Displays:**
  - H1 at the start and H2 at 00:12:01;
  - the compaction of its context, 01:25:28;
  - HD1, 01:26:01: displays after it;
  - HD2, 02:03:01: a cut-off notice;
  - a note at 02:32:30 on a variable named cd_dummy (no cd);
  - HD3 (Phase P2): a reminder on the hand-back tool; logged late in P2, the P1 notice that blind_claims.txt had
    changed on disk after its own edit (02:10:50).
- **The session's script audits** (process/session/), per phase — tool calls; messages with two calls;
  error-flagged results: Phase 1: 60, 2 (B1, B2), 0; Phase 1b: 38, 0, 0; Phase 2: 11, 0, 0; P1: 52, 0, 1 (F5);
  P2: 41, 1 (B6), 1 (F6); P3: 28, 0, 0; P4: 21, 0, 2 (F10, F11). The Phase 1 figure was corrected from 58 after
  the session found that its audit window had begun after the subagent's first two Read calls (its item 7). The
  commands its relative-path pattern matched, looked at one by one: Phase 1, one true relative path (B4) and one
  status line inside a grep pattern; Phase 2, two status lines inside grep patterns; P1, four list-file patterns;
  P2, P3 and P4, none.

*The session, as it states them (items 0 to 7; later items, if any, are in process/session/my_failures.txt):*
- item 0: a zsh "bad substitution" while filling the input folder, 1 December about 23:29 GMT, repaired from the base
  commit's blobs;
- item 1: in the first writing of its closed note, a time and the cited line numbers typed from memory (fourteen line
  numbers wrong), corrected by script before anyone read it;
- item 2: the first run of its sample of v1 was void through its harness's PATH order (Apple's python3 3.9.6 found
  first);
- items 3 and 4: two errors in its note, found by itself and withdrawn;
- item 5: four of five output-file names typed from memory into its commit-verification script, corrected from a
  listing before use;
- item 6: the loose phrase on the anchor route in section 7 of its note, which R-1 corrects in this text; the note
  stays frozen;
- item 7: its script audit of Phase 1 began its window 23 seconds after its launch stamp and missed the subagent's
  first two tool calls (the Read calls of the brief and of the commission's copy): Phase 1 has 60 tool calls, not 58.

**Not claimed.**
- No theorem was added or changed.
- Part B is not kernel-checked.
- Whether a collision exists stays open.

