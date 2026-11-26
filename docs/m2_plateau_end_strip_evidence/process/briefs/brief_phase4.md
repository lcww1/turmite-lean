# Brief — M2 plateau end strip: Phase 4 (your adversarial reading of the session's texts; scratch only)

Phase 3 is accepted. `OPEN/brief_pes.md` stays in force (paths, rules 1–16), with this rule for Phase 4: **you
change NOTHING in the repository** — no placement, no staging, no commit, no build, no lean, no lake; you write under
`A` only. New read-only folders: `IN4` = `SP/pes_inputs_phase4` (this file; `texts/`, my five texts; `support/`, what
you need to check them) and `NAN` = `SP/pes_orch_evidence/nanoda` (my staged nanoda evidence, 94 files; its
`README.md` there is an earlier copy — the text under review is `IN4/texts/nanoda_README.md`).

## What my review of Phase 3 found
1. Conduct: my script audit of your Phase 3 (submitted tool inputs only): 82 tool calls (52 Bash, 12 Read, 17 Write,
   the hand-back); no message with two calls; one error-flagged result (the command stamped 22:21:55 UTC that ran
   your first correspondence generator); every Bash command with the leading `cd` and no other; no network; no git
   write; every command that wrote into the repository stood alone. Nothing that you had not reported.
2. State (my script, 22:29:21 GMT): HEAD the baseline; 23 porcelain entries; nothing staged; 93 new files, none
   outside the authorised set; 6,097 of the 6,099 baseline tracked files unchanged, the other two being the two
   authorised ones; the 5,452 archive files and the author's 1,514 untracked files unchanged.
3. My own comparison: the seven earlier outputs in `EV` are byte-identical (`cmp`) to those in
   `docs/m2_plateau_reduction_evidence`. I read the verifier's whole diff and `theorem_correspondence.md` (part 1 and
   parts 3 to 5 in full, part 2 in its first lines). The verifier edit, the run of record and the table are accepted.
4. My check after your run: the 101 export roots of my nanoda audit equal, as a set, the 101 names of the verifier's
   `plateau_separation_kernel_axiom_audit.txt` and my own inventory of the freshly built modules; the 173 files of
   my snapshot equal the working-tree files (`IN4/support/root_and_source_checks.txt`).

## Phase 4 — your adversarial reading of MY texts, first pass, in scratch only
The five texts in `IN4/texts/`:
- `m2_plateau_end_strip_report.md` — to be placed as `docs/m2_plateau_end_strip_report.md`;
- `completion_record.md` — to be placed as `docs/m2_plateau_end_strip_evidence/process/completion_record.md`;
- `evidence_README.md` — to be placed as `docs/m2_plateau_end_strip_evidence/README.md`;
- `nanoda_README.md` — to be placed as `docs/m2_plateau_end_strip_evidence/nanoda/README.md`;
- `commit_message.txt` — the message of the one commit.

`IN4/support/`: `planned_evidence_tree.txt` (every file that I intend to place, with its source, and the files that
you will add last); `orchestrator_clock.txt` (my clock log as it stands, entries 1–8);
`orchestrator_transcript_audits.txt` (my script audits of your transcript copies); `check_after_phase3_output.txt` (my
state check of 22:29:21); `root_and_source_checks.txt` and `olean_compare_lake_vs_fresh_out.txt` (my two checks beyond
the audit's eight steps); `conform_orch.lean.txt` and `conform_orch_out.txt` (my conformance run); my four
citation-check outputs. The step outputs, summaries and logs of my nanoda audit are in `NAN`.

Read them as an adversary of the text, not as its co-author. For each text:
(a) every statement of fact — a number, a time, a hash, a file name, who did what, what a declaration says, what
    the commission says — against a source that you open: the repository's working tree (the three modules, the
    verifier, `EV`), your own logs and files in `A`, `OPEN`, `IN2`, `IN2B`, `IN3`, `IN4/support`, `NAN`. A statement
    about MY conduct that you cannot check from those is to be marked "not checkable by me" — neither accepted nor
    rejected;
(b) every statement of the mathematics against the three modules as they stand: each hypothesis, each quantifier,
    each bound (field relation k ≤ 3, visit counts k ≤ 3, visited sets k ≤ 4; no field relation at offset 4); nothing
    called proved, kernel-checked, new, derived or excluded that is not; nothing that says or suggests that
    determination on R is decided, that every odd return is isolated, that a density, a frequency or an algorithm is
    given, that a collision exists or does not exist, that anything propagates or slides, or that Theorem E concerns
    observability;
(c) every sentence with "all", "every", "each", "only", "no", "none", "nothing", or a count: it is an exhaustive
    claim — check it as one (my own check found "Every statement of `Shadow` has the same three hypotheses", false
    for the two helpers, and I corrected it; look for more of that kind);
(d) conduct sentences: no blanket claim; each party named for its own steps; "read" against "reproduced" for the
    Codex review exactly as the commission distinguishes them; the nanoda audit not presented as independent; times
    given with their source;
(e) form: the commit message is ASCII; its last three non-blank lines — the Attribution line and the two
    Co-Authored-By lines — are the author's standing formula and stay verbatim (if you think the Attribution line
    misdescribes the division of work, record that as a finding; propose no other trailer); people are "they" or
    are named by role, never "he" or "she"; no commit hash and no commit date of THIS milestone inside any text (the
    texts are part of the commit); quotation marks only around a source's own words;
(f) the report against commission section 10, item by item: the exact shadow bounds and why visitedness extends one
    step further; all hypotheses of `end_strip_records_ne`; the global quantifiers of the isolation theorem; the
    full dependency chain for infinitude; inherited results versus newly kernel-checked results; verification
    reproduced versus evidence merely read; remaining limitations; and the four plain statements;
(g) the two READMEs and the completion record against `planned_evidence_tree.txt` and against `EV` as it stands:
    every file that they name is in the plan or in `EV` under that name, and nothing is described that neither
    contains.
Run your quotation check on the report (every text in backticks before an `[M2:path:n]` or `[M2:path:n-m]` tag must
stand at those lines, lines n to m joined by single spaces); output `A/cite_check_rep_final_out.txt`.

Write `A/review_of_session_texts_pass1.txt`: numbered findings, each with the text, the line, the words quoted, why
they are wrong or unsupported, the source, and a proposed replacement. Class each MATERIAL (false; unsupported; a
failing quotation; a wrong number, time, hash or name; a claim beyond the commission or beyond what the modules
prove; a wrong statement about a party) or WORDING. Add one short list of what you checked and found correct, and
one of what you could not check. Do not edit my texts and do not write corrected copies of them. Then STOP.

## Hand-back 4 (concise)
First line `PHASE 4 COMPLETE: first reading written; nothing placed, nothing staged` or `STOPPED: …`. Then: the
number of MATERIAL and of WORDING findings per text (counted from your file by a command); every MATERIAL finding
in full, with its proposed replacement; the WORDING findings in one line each; path, lines, bytes and sha256 of the
findings file; the result of your quotation check; failures, breaches and harness displays with clock readings;
whether your context was compacted at any point of this milestone, as far as you can tell; what you did NOT do.

What follows it: I apply what I accept and give you the second versions with a list of every change, for your
SECOND pass (limited to the changes); if that pass finds no MATERIAL fault, the placement of my pinned files
follows in the same phase, then your last files, the inventory, and — only on a further go-ahead — the one commit.
