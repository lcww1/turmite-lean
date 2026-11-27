# Phase 2 — append the clarification, reconcile, write the report (plateau first-contact paper audit)

From the orchestrating session. The rules of the Phase 1 brief stay in force (`OPEN/brief_pfc.md`), with the two
exceptions stated below (one repository write by a script of mine; scratch names may not contain "report" also
when a script makes them). `IN2` = `SP/pfc_inputs_phase2` (read-only). Re-read the rules before your first command.

## What my audit of Phase 1 found
- I audited a copy of your transcript by script (submitted tool inputs only), read your two frozen files in full and
  ran my own citation check: blind pass v5, 84 tagged quotations, 0 failures; draft v4, 49, 0 failures. I read the
  statements you rest on (`stageH1`, `gamma_label`, the flip laws, `K2`, `PiDomain`, `parity_eq_on_piDom`,
  `stageRecord_piDom_of`, `exchanged_eq_of_record`) in the sources. I agree with your verdict and with each of the
  six conclusions, the boundary bound, the certified-pair lemma, the label count and the shifted-data criterion. Your
  lower bound i + τ + 2 ≤ j is sharper than the one in my note (i + τ < j, from the parity count).
- A BREACH THAT YOUR LOGS DO NOT HAVE (rule 2): one message carried three Read calls, stamped 09:05:04, 09:05:05
  and 09:05:06 in the transcript (`Companions.lean`, `Transport.lean`, `Returns.lean`). Log it now in
  `A/conduct.txt` as found by my audit, not by you, and count it in your hand-back.
- Your two reported breaches stand as you logged them. The first one (457 tracked `.lean` files inside earlier
  evidence archives read by a search; 26 lines displayed) I shall report to the author as it is: the commission says
  the empirical packages are not reopened. I confirmed that none of those 457 paths contains "Replay".
- A deviation of MINE that I shall disclose: the commission says "Append the two small review clarifications first,
  then investigate the mathematics"; my Phase 1 brief had the clarification DRAFTED first and the append deferred, so
  your blind pass was written before the append. The append therefore comes now, before anything else.

## Part A — the append (first)
The commission calls these "two small review clarifications" and asks to record the review "briefly"; your v4 is
14,409 bytes. I shortened it: `IN2/append_end_strip_v5_pinned.md` (16 lines, 7,688 bytes, sha256
`7e1935910a02ce3f1e1220f352e91adcd3e132775e1e112ad2f1253d7b501329`). What I changed: the per-line list of the 129 name
occurrences is replaced by a pointer to an evidence file (`third_last_name_occurrences.txt`, which will be your
`A/third_classified.txt`, unchanged); the two theorem statements of (a) are cited by line, not quoted; section 6 (e) is
cited, not quoted; the uses of `tour_H4_mono` are given through the commit's own structure; the seven clauses are one
quotation of lines 65 to 71 of the record; fewer field quotations; the heading carries the date; the attribution
sentence says who drafted and who shortened. I recounted the search figures myself (129 lines in 42 files; the words
"third-last" once; 50 other lines in 21 files) and checked its 22 tagged quotations (0 failures; the path of the
review record mapped to `OPEN/codex_review_RESULT.json`).
1. STEP 0: read the pinned text adversarially against your v4 and the sources, and run your own checker on it.
   Write `A/review_of_append_v5.txt`: each finding as MATERIAL (a false or unsupported statement, a wrong
   quotation, a wrong number, a claim about what was done that is not true) or WORDING. A MATERIAL finding: STOP
   and hand back; do not append. WORDING findings: record them, go on.
2. Then append with my script, alone in its command and alone in its message:
   `cd /Users/liamwelsh/Claude/turmite-lean && python3 -I /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pfc_inputs_phase2/append_once.py 7e1935910a02ce3f1e1220f352e91adcd3e132775e1e112ad2f1253d7b501329`
   (read the script first: it refuses unless the report is the baseline version and the pinned text has that
   sha256, appends once, and checks size, prefix and tail). Expected: 29,200 + 7,688 = 36,888 bytes. This is the
   only repository change of Phase 2. Log the clock reading. Nothing is staged.

## Part B — reconciliation (short)
My note, written before your brief, is now open to you: `IN2/orchestrator_note_before_brief.md` (sha256
`d521f6faa01561471f02af8272a103e07368be6eb07a4d6c6d3401968ffe7c6a`). Write `A/reconciliation_note.md` (at most 400
words): where the two agree; what each has that the other lacks; anything in my note that you find wrong or
unsupported (say so plainly — it is a note, not an instruction).

## Part C — the report, written by you: `A/pfc_main_v1.md` (it becomes `docs/m2_plateau_first_contact_report.md`)
Commission section 8 governs. Concise: 2,000 to 3,000 words excluding exact statements and the compact dependency
table — count by a script, state the counting rule in your hand-back, and give the count. The frozen blind pass will
be placed unchanged as `docs/m2_plateau_first_contact_evidence/blind_pass_frozen.md`; the report may point to its
appendix for the longer proofs, but the report itself must contain the symbolic induction with its invariants
(commission section 5) and enough of each proof to be checked without the appendix. Header: branch, baseline,
commission record, evidence folder, that this is a paper-only milestone (nothing compiled, run or evaluated; no
concrete stage calculated), the tag convention, and who did what — you wrote the blind pass and this report; the
session wrote its own note before briefing you, audited the pass and reviewed the report; the two verdicts agreed
before either party saw the other's text. Required content (commission section 8): the two notions of first contact;
the exact local commutation and rotor-discrepancy laws; existence and bounds for τ; the stopped-shadow proof with
exact endpoints; what the plateau boundary adds; any genuinely new actual-history obstruction; the first unsupported
implication that remains; for each principal claim its hypotheses, status (inherited kernel theorem / earlier paper
deduction / new paper deduction), source dependencies and whether it adds information about actual reachability; the
calibrated verdict; the smallest suitable next Lean statement with a dependency outline; the plain statements that
determination on R remains open and that infinitely many isolated returns does not establish universal isolation.
Evidence names you may cite: `codex_review_RESULT.json`, `blind_pass_frozen.md`, `orchestrator_note_before_brief.md`,
`reconciliation_note.md`, `third_last_name_occurrences.txt`, all under `docs/m2_plateau_first_contact_evidence/`.

My review findings on the blind pass — fix each in the report (the frozen pass itself is not edited):
- R1 (material). Section 2, last sentences on the double pass: the argument shows that a change constant along the
  arcs of BOTH tiles at x is equal on all four sides. It does not show that "the mask is no longer the change mask
  of any change constant along the arcs of the new tiling" — a change adapted to the new tiling alone can have x in
  its mask. Say only what is proved: a change that represents the mask before the lap (constant along the old arcs,
  x in its mask) is not constant along the arcs of the switched tile at x; the relation of the two FIELDS by the
  fixed cell mask survives the double pass, its original label representation does not carry over at that cell; and
  for the actual pairs the case does not arise (CP).
- R2 (calibration). The plateau-separation audit report lists `i + 6 ≤ j` as an earlier paper statement,
  scratch-checked in an earlier milestone (its line 47, and again at line 87; E3's arithmetic is at line 142 — read
  them and word this exactly).
  Your label count is an independent derivation of that bound. E3's 9 used i + 4 ≤ j; with the earlier bound the same
  arithmetic already gives 11. So: do not present 11 as a strengthening without that qualification; say what is new
  (the τ-forms j − i ≥ τ + 2 + [τ odd] and b_m − j ≥ τ + 1 + [τ odd], and a derivation of i + 6 ≤ j that uses neither
  corners nor a scratch check) and what is not. Keep B if that is still your judgement, and say in one sentence
  whether anything would qualify under a literal reading of the commission's A.
- R3. `Nat.find`: this repository depends on the Lean core library only (its `lake-manifest.json` lists no package —
  my reading, 09:45). Do not assert that such a function is available; say that τ is the least such offset (for
  instance by well-founded induction) and that nothing was compiled.
- R4. Reflection. Either keep "not checked", or check and state the symmetry of the event: see my note, section 6.
  Note that `reflectCell c = (c.1, −1 − c.2)` changes the checkerboard colour, so entry sides go to exit sides; the
  invariance of M needs the arc-constancy of δ at stage i with the classification's third conjunct; visit counts and
  stage fields are reflection-invariant (`visitCount_reflect`, `lapIter_reflect`, `blank_reflInvariant`). If you
  state it, read `Reflection.lean` (lines 40–60 and 172) and `ReflectionLap.lean` (lines 39 and 128) and say exactly
  what follows and that no further restriction was derived.
- R5. "The companions attached at sites outside M are common to the two runs and carry δ = 0": give the one-line
  reason or drop it.
- R6. Words: the earlier report uses "run" for a plateau; the commission says "lower segment" and "upper segment"
  for the two continuations. Use the commission's words.
- R7. "The smallest suitable next Lean statement": name ONE target and give the generic lemmas as its steps; say
  which conjuncts follow from the existing `field_shadow_step` and `visited_shadow_step` once the zero counts
  below τ are known.
- R8. Provenance in the report stays short and exact: citations were checked by script (not proof verification);
  nothing was compiled; which earlier results are quoted from a report and not re-derived.
Check the report by your script (every tagged quotation), and run a pass of your own over every sentence that
claims a complete list, a count or a "nothing/never".

## Hand-back 2 (concise)
First line `PHASE 2 COMPLETE: clarification appended; reconciliation written; report draft v1 frozen` or
`STOPPED: …`. Then: the append's clock reading and the script's output; your findings on my pinned text; the report
draft's path, lines, bytes, sha256, word count with the rule, citation-check result; how you resolved R1 to R8;
anything in this brief or in my note that is wrong; failures, breaches (the three-Read one included) and harness
displays with clock readings; what you did NOT do. Stop there; no staging, no commit.
