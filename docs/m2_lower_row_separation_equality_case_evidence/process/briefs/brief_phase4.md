# Brief — M2: lower-row separation and the equality case — Phase 4 (your reading of my note; the report's first version; your staging tree; nothing placed)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) and the briefs of Phases 1b, 2 and 3 stay in force with the changes stated here. This brief is
`P4/brief_lrs_phase4.md`, `P4` = `/private/tmp/claude-501/s/287161708042/scratchpad/lrs_inputs_phase4` (read-only; it
also holds `session_figures.txt`, `my_failures.txt`, `session_note_lrs.md` and `findings_on_paper_v1.md`). The
commission wins over every brief. Nothing here authorises a push, a tag, an amend, a change of any file in the
repository, staging, a commit, a run of Lean, Lake, a verifier or a driver, or any network use. **In this phase you
write NOTHING into the repository and you start NO Lean, Lake, verifier or driver process**: every file you make lies
under `A` (`/private/tmp/claude-501/s/287161708042/scratchpad/lrs`). ONE tool call per message, as before.

## 1. What stands after Phase 3
- Phase 3 is accepted: the four runs of record stand as you made them. My own checks after your hand-back (my
  scripts; I ran none of the four scripts) are items F1 to F5 of `P4/session_figures.txt`: the fourteen, five and
  five outputs are identical to their baseline blobs by my comparison too, and the new driver's five files equal
  those of your development run.
- State by my check of 13:15:48 to 13:15:59 GMT: HEAD `487ffcd11f38bab625d25d65bd7c666d5d6701fd` on
  `lean/m2-lower-row-separation-equality-case-2026-12-06`; 21 status entries (the author's 17 and
  `?? TurmiteLean/Highways/PlateauLowerRowSeparation/`, `?? docs/m2_lower_row_separation_equality_case_evidence/`,
  `?? docs/m2_lower_row_separation_equality_case_instruction_verbatim.md`,
  `?? scripts/plateau_lower_row_separation/`); nothing staged; no baseline file modified.
- The six frozen files, hashed by me at 13:23:58 UTC — unchanged, and they stay FROZEN:
  `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean`
    `b22d39e34bb106c2319cf2d593f03914e8ced3af2d47efeabc820d6be6d857df`
  `scripts/plateau_lower_row_separation/KernelAudit.lean`
    `9da54d28c4c18aea6ca328f4a7cbd765deb85cd474b499ba1a95abcfa6a10f31`
  `scripts/plateau_lower_row_separation/TheoremStatements.lean`
    `e2276e17c5d08357d9dc9d995556130cee290e5d8f1ed9455cb77f8888f08305`
  `scripts/plateau_lower_row_separation/check_outputs.py`
    `fbaf252c42816e3a7daf3ceba1400fb11c8ffe9d8a426b8fc83c86f781ca939f`
  `scripts/plateau_lower_row_separation/expected_theorem_statements.txt`
    `4981a0b6644f0e9155545b2ead58384c76c7b293e08bbb1a86862904c2206db8`
  `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh`
    `aeb95456f14cd8c222e696bcbfe5f03beee11e8977074831d49841925bf5011a`
- `EV` (`REPO/docs/m2_lower_row_separation_equality_case_evidence`) holds the fourteen outputs of run 1 and nothing
  else; it is NOT touched in this phase. `REC` (`/private/tmp/claude-501/s/287161708042/scratchpad/lrs_record`)
  holds the three destinations of runs 2 to 4, five files each; it is read-only for you from now on.
- Decisions of mine that the report states as the session's (item B2 of `P4/session_figures.txt`): the new module
  directory; T1 for a prescribed top-right cell; a second public theorem; the generated auxiliary stays; a new
  focused driver directory.

## 2. Task 0 — the mutual reading (do this FIRST, before you touch your own text)
- `P4/session_note_lrs.md` is my own note on the corollary and on the two passages. Its file time is 11:57:40 GMT,
  before your Phase 1 hand-back existed; it is unchanged since (digest in my message). I wrote it blind, as you wrote
  `A/paper_v1.md`. Read it as an adversarial reviewer, against the sources it cites (each `path:line` displayed by
  you NOW): a wrong fact; a step whose citation does not carry it; a sentence stronger than its source; a clause of
  the commission's sections 2 and 3 that it misses; and every place where it and your text DIFFER — say which of the
  two the source supports, with the line. Write your findings, numbered, as
  `A/final/findings_on_session_note.md` (create `A/final/`). "No finding" on a part is a result too: then say which
  sources you displayed for it.
- `P4/findings_on_paper_v1.md` is my reading of your text: what agrees, four findings (F1 to F4) and three points
  that are not findings. A finding of mine is a CLAIM. Check each against the sources yourself, then either accept it
  and change your text, or do not accept it and give the source line that shows why. Record the decision per finding
  in `A/final/decisions_on_session_findings.md`.
- Reading for this task: the files your Phase 1b brief allowed, and in addition
  `REPO/docs/m2_rho_ge_four_audit_corrections_instruction_verbatim.md` (line 16 only: it is the record line that the
  corrections note's line 9 cites, and my finding F1 quotes it).

## 3. Task A — the report, first version (in scratch)
The commission's hand-back sentence: "Hand back the full commit and parent, added paths, theorem name and exact type,
verification and preservation results, the paper derivation with its dependencies, and the two replacement passages.
Identify any unmet obligation precisely." And its section 4: "Add a fresh sibling Lean module, the verbatim
commission, one report and focused verification evidence under new paths."

Write `A/final/main_text_v1.md`. It will be placed in a later phase as
`docs/m2_lower_row_separation_equality_case_report.md`. Plain Markdown; lines of at most 118 characters outside code
blocks, tables and block quotations. Length: sections 1 to 4 and 7 to 10 together aim for 2,400 to 3,000 words, hard
limit 3,400; sections 5 and 6 together at most 4,300 words (count each group with a script). Sections, in this order,
with these headings:

1. `## 1. Status` — five or six sentences: what is now kernel-checked by the pinned Lean (TWO public theorems, their
   names; the second supplies a support side from SinglePass); that, with the existing public
   `topRight_cell_ne_first_contact`, they prove the commission's contract, checked in a Lean example written
   independently by the session before the module existed; that the theorems are CONDITIONAL on their hypotheses and
   say nothing about whether a pair with those hypotheses exists; that the corollary of section 5 is a PAPER
   deduction, conditional on v = u + ρ + 2 and on the earlier paper premise δ(q★) = 1, and is not kernel-checked;
   what stays open, in the commission's words ("Existence of an actual pair, sharing for a prescribed upper contact,
   and the general same-side case remain open. The argument supplies no base anchor, terminal-pair exclusion or
   identification c★ = x."); that the parent audit is unchanged and two replacement passages are in section 6; that
   the work is one local commit on the branch (no hash: the report cannot hold the hash of the commit that adds it).
2. `## 2. Starting point` — the baseline commit and its sole parent, the toolchain, the branch (items A2 to A4 of
   `P4/session_figures.txt`); the commission's source, `docs/m2_top_right_first_contact_shared_base_curve_audit.md`
   ("the parent audit"); the verbatim record; the source snapshot: the six new files with lines, bytes and sha256
   (the module and the five driver files), as a table whose rows have the shape
   `` | `path` | lines | bytes | `sha256` | ``; no existing file changed.
3. `## 3. The theorems and the contract` — the two public names and their module; for each, the hypotheses exactly
   and in order and the conclusion in one line; then the elaborated statements VERBATIM in ONE code block, copied by
   script from `REC/focused_lower_row_separation/plateau_lower_row_separation_theorem_statements.txt` (say that this
   is Lean's own print, with fully qualified names and proof terms printed). Then, in prose: the commission's
   notation (t(i), F, Tᵢ, δ, TopRight) and how the statements write it out; the commission's contract, QUOTED from
   the commission by script (its displayed block), and how it follows: the existing theorem supplies c★ with its
   first three conjuncts, the new theorem the fourth for that same cell; the sentences of the commission's section 1
   one by one: "Choose c★ once, before y, b and s. A public theorem for a prescribed top-right cell is equally
   suitable." (the new theorem is for a PRESCRIBED top-right cell — a decision of the session, item B2); "Use every
   support side b at y and every side s at c★. Include rows y.2 = −1 and c★.2 = 0." (the quantifiers of the
   statement; the boundary rows, item C1 example (4)); "Show how SinglePass supplies some support side at y from its
   mask conjunct." (the second public theorem; that publishing it as a second theorem is a decision of the session,
   while the commission says "Publish a theorem" — say so plainly); "The proof applies uniformly in ρ, including
   ρ = 4, and requires no failed slide or support hypothesis at c★." (the first theorem has no ρ, no FirstSinglePass
   and no SinglePass hypothesis at all; items C1 examples (2) and (3)). Say which of the three conjuncts of TopRight
   the proof uses (the row maximum only) and that the statement keeps all three, as the contract has them.
4. `## 4. Proof` — the route against the commission's proof paragraph, sentence by sentence, each with the line of
   the module where it happens and the inherited declaration used (name, path, line, displayed by you now): "The
   fourth conjunct of blank_returns_classification (Parity/ReflectionReturns.lean) makes δ zero on every component
   meeting the mirror line. Apply this at ⟨y,b⟩."; "Use aboveLine_iff_of_connected_not_meetsLine
   (Parity/SymmetricPair.lean), orienting the connection from that half-edge."; "AboveLine reads 0 ≤ p.cell.2.";
   "Derive (0,0) ∈ F by taking the time t(u), using returnTime_lt_of_lt, atOrigin_W_returnTime and
   cell_mem_walkFootprint."; "The row maximum then gives 0 ≤ c★.2."; "The earlier paper identification of c★’s
   support arc is unnecessary here." (the module uses no support hypothesis at c★). Then the two private helpers in
   one line each, the one generated auxiliary and where it comes from, and the proof of the second theorem. Where
   your proof departs from the commission's route, say so plainly; if it does not, say that.
5. `## 5. The shared-curve corollary in the equality case v = u + ρ + 2 (paper only)` — Part A of your
   `A/paper_v1.md`, revised by Task 0. Keep its structure (statement; declarations read; numbered steps, each with
   what it concludes, what it rests on and its status KC / KT / EP / NP; what it gives and what not; which step uses
   which hypothesis). The commission's four bullets remain the obligations. The first paragraph of the section says
   in one sentence that NOTHING in it is kernel-checked except the two citations marked KC.
6. `## 6. Two replacement passages for the parent audit` — Part B of your `A/paper_v1.md`, revised by Task 0: for
   each passage (i) the affected clauses quoted with parent path and line, (ii) what the sources do not support,
   (iii) the replacement prose, (iv) the sentence-by-sentence check. The parent audit itself is NOT edited. Add one
   closing sentence: no other sentence of the parent audit was re-audited in this milestone.
7. `## 7. Verification` — five short subsections:
   `### 7.1 Builds` (your explicit build and compiles of the module, the repository build: commands, times, exit
   statuses, job counts from your logs; that the repository's default build target does not include the new module,
   which is why it is built explicitly — only what your logs show; warnings: none or which);
   `### 7.2 The statements against the contract` (items B1, C1 to C4: fixed before the brief; the contract in the
   commission's notation closed in an independently written Lean file; the printed types equal; the captured
   signatures equal the targets after the stated normalisation and are pinned byte for byte by the driver's W11; and
   your own conformance results, by your logs);
   `### 7.3 The focused driver` (the commission: "Follow the focused procedure of
   docs/m2_top_right_cell_first_contact_report.md. Inventory all new kernel declarations by defining module and exact
   kernel identity, including private and generated names."; what the five files are, one or two lines each, and
   that they were made from the five files of `scripts/plateau_top_right_cell/` by replacements; the run of record:
   start, end, exit, last line; the inventory: 5 = 2 public theorems + 2 private helpers + 1 generated auxiliary,
   with a table of all 5 — index, kind, defining module, name, dependencies — made by script from the run of
   record's files, and where the kernel identities are; "Check axiom dependencies against propext, Classical.choice
   and Quot.sound." — only these three occur; "Exclude sorry, admit, new axioms, native_decide and unsafe proof
   shortcuts." — the source scan and what it excludes; the controls: how many, and that each behaved as required,
   from your results file; items E1 to E3, with the limit of E2 stated as what it is);
   `### 7.4 The exporter and nanoda check` (the commission: "Reconcile export roots with an independently obtained
   inventory." and "Export the dependency closure from an isolated snapshot of the final sources and run the pinned
   nanoda checker and its controls."; items D1 to D6, in your own words but with the figures as given; say exactly
   what kind of independence it has and has not; which inventory was obtained independently of which);
   `### 7.5 The three inherited scripts` (the commission: "Run the inherited scripts/verify_parity.sh,
   scripts/plateau_slide_failure/verify_plateau_slide_failure.sh and
   scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh serially, each into a distinct fresh destination
   outside every prior archive."; the three runs, each once: start, end, exit, last line, line count; the fourteen,
   five and five outputs identical to their baseline blobs in `docs/m2_top_right_cell_first_contact_evidence/` at
   its root, `focused_f2_f3/` and `focused/`, by your comparison and by the session's, items F1 to F3; what else run
   1 wrote, item F4; how the runs were started and their times, item F5; the destinations: the verifier wrote
   into the new evidence folder, the three focused drivers
   into a scratch parent because each refuses a destination beneath a `docs/` directory whose name ends in
   `_evidence`, and copies are placed in the evidence folder with their digests; "Identify the independent evidence
   for the new theorem separately." — the new theorems' own evidence is `focused/` (the new driver's run of record)
   and `nanoda/` (the session's export-and-check), named apart from the three inherited runs).
8. `## 8. Preservation` — the three baseline lists and that every check found them unchanged (item G, and your own
   `shasum -c` runs): 9,510 inherited tracked paths, among them 819 Lean sources, the frozen M6 files, the parent
   audit and every prior report; 8,797 files in 112 archive directories; no path added inside an inherited archive;
   the author's 1,514 untracked files, count and digest only. What is new: the record, the module, the five driver
   files, the evidence folder, this report. The comparison of the COMMIT's tree with 487ffcd1 by path, mode and blob
   can only be made after the commit: say that it is the session's check after the commit, reported to the author,
   and that this report cannot contain it; the last recheck of the private baseline before the commit is recorded
   in the evidence folder (`orchestrator_checks/`), not here.
9. `## 9. Limits, failures and unverified claims` — by party and exhaustively from the logs: (a) "Identify any unmet
   obligation precisely.": go through the commission's sections 1 to 4 and say for each obligation whether it is
   met, and by what; where one is met in another form than the commission's words, say so (two public theorems
   where the commission says "a theorem"; a focused driver directory that the commission's list of additions does
   not name; the three focused runs of record in a scratch parent with copies placed); the open questions in the
   commission's words; (b) what the driver does not establish (your own list, and the limit of item E2); (c) the
   nanoda check's standing (the heading of item D); (d) your own breaches and failures of ALL phases with counts
   from your logs (item H gives the session's counts: compare, and report a difference instead of adjusting), and
   the session's own list by reference to `process/my_failures.txt` with its item count; (e) what nobody verified:
   the proofs of inherited theorems were not re-read (they are kernel-checked through the build and re-checked by
   nanoda as dependencies); the earlier reports' paper deductions cited in section 5 (EP) were not re-derived;
   executable behaviour; (f) no stage evaluation: say what was checked for that and by whom — only what a log shows.
10. `## 10. Evidence map` — the paths a reader needs, in a short list: the record, the module, the driver, the
   evidence folder's parts (section 4 below), and the commands that re-run the checks (the usage lines of the
   verifier and of the three focused drivers), each into a NEW destination.

Rules for the text (each sentence is checked against a log before it is written):
- A number, a time or a digest goes into the text only from an output you saw (yours) or from
  `P4/session_figures.txt` (the session's). Who did what is said by party ("the subagent", "the orchestrating
  session"); no blanket sentence about conduct ("no rule was broken", "everything was verified").
- "Kernel-checked by the pinned Lean" only of what `lake` or `lean` compiled without error in your own runs: the two
  public theorems, their two private helpers and the generated auxiliary. NEVER of section 5, of section 6, of the
  premise δ(q★) = 1, of c★'s mask membership or of its support arc.
- Never "proved" or "shown" for an EP or NP step. Never a sentence saying or implying that a pair with
  v = u + ρ + 2 exists, that a pair reachable from blank was exhibited or excluded, that sharing holds or fails at a
  pair with v > u + ρ + 2, or that anything follows for a base anchor, for the terminal ρ ≥ 4 question or for
  c★ = x; never say that a result is "nearer".
- Never call the nanoda check "independent" without saying of what; never present it as a third party's.
- Statements are quoted verbatim (by script) or described as "in words"; a paraphrase is never set as a statement.
  Extend your `A/quote_check_paper_v1.py` to the whole text (every tagged quotation of the commission, of a document
  or of a Lean file) and keep its output as `A/final/quote_check_main_text_v1_out.txt`.
- No commit hash of this milestone, no "pushed", no "tagged", no future tense about what the author will do. No
  path outside the repository (your Phase 1b header named a scratch log: not in the report), no agent id, no e-mail
  address, no file counts of the evidence folder (the README and the manifest carry those).
- In prose use c★ (the first theorem's `c`), y, b and s as the commission does; never use the letter x for a generic
  cell outside sections 5 and 6 and outside quoted Lean (in the earlier reports x is the selected offset-3 companion,
  about which this milestone states nothing); in sections 5 and 6, where a quoted Lean line binds a variable named
  `x`, say once that it is a bound variable.
- Reading: beyond the earlier briefs' permissions you may read, in this phase, sections 6 to 9 of
  `docs/m2_top_right_cell_first_contact_report.md` (its lines 273 to the end: the model for sections 7 to 10 here),
  `EV` and `REC`. Nothing else under
  `docs/` beyond the Phase 1b list and Task 0's one line. The six Replay modules stay closed; no wildcard or
  directory in a content command under `TurmiteLean/`.

## 4. Task B — your staging tree (in scratch; nothing placed)
Prepare the files of YOUR work for the evidence folder, as a tree `A/stage_1/place/` holding them at their
repository-relative paths, and a map `A/stage_map_1.tsv` (one line per file: repository-relative path, TAB, the
absolute scratch source; byte copies, mode 644). `EV` = `docs/m2_lower_row_separation_equality_case_evidence`.
Destinations:
- `EV/verify_parity_output.txt` (the byte copy of `A/record_parity_run.txt`); `EV/parity_run/` — `start.txt` and
  `end.txt` of run 1;
- `EV/focused_f2_f3/` — the five files of `REC/focused_f2_f3/`, under their names; `EV/focused_f2_f3_run/` —
  `start.txt`, `end.txt` (your exit file) and `focused_run_output.txt` (the byte copy of `A/record_f2f3_run.txt`);
- `EV/focused_top_right_cell/` — the five files of `REC/focused_top_right_cell/`, under their names;
  `EV/focused_top_right_cell_run/` — `start.txt`, `end.txt` and `focused_run_output.txt` (the byte copy of
  `A/record_trc_run.txt`);
- `EV/focused/` — the five files of `REC/focused_lower_row_separation/`, under their names (the new theorems'
  checks, recorded separately); `EV/focused_run/` — `start.txt`, `end.txt` and `focused_run_output.txt` (the byte
  copy of `A/record_lrs_run.txt`);
- `EV/subagent/phase1/inventory_out.txt` — the output of your Phase 1 inventory (`A/inventory_out.txt`), under
  exactly this path: the session's nanoda README cites it;
- everything else under `EV/subagent/`, in subfolders of your choice (`logs/`, `phase1/`, `phase1b_paper/`,
  `driver_development/`, `controls/`, `runs_of_record/`, `phase4/` or similar): your logs (clock, steps, conduct,
  failures); the preflight, status and baseline-check outputs of every phase; the build and compile logs; your
  conformance files and their outputs; your inventory file and its output; your scans and helper scripts;
  `paper_v1.md` as you handed it back, with its assembling script and quotation check; `make_driver.py`, the
  replacement table and the diffs against the model (the failed first diff file stays in, named as it is); the
  development run's output and ONE digest listing of `dev_evidence_1` in place of its files (the run of record
  holds the same bytes); the controls: the generator script, the manifest, commands and results files and ONE digest
  listing of the control inputs in place of the tampered copies themselves; the Phase 3 tables, listings, comparison
  outputs and scripts; this phase's two Task 0 files.
- Never staged: anything under `A/private/`; any file that holds a name of an untracked file of the author (if a
  status output of yours holds one, leave the file out and say so).
- Naming: only `[A-Za-z0-9_.-]` in names; no destination ends in `.lean`, `.olean`, `.ilean` or `.ndjson` (append
  `.txt`); no link; no empty file unless it is evidence that an output was empty (say which). The report's text
  versions and its checks are added in the placement phase, not now.
Then `A/stage_1/MANIFEST.txt`: sha256, size, repository-relative path, source, one line per file, the fields
separated by two spaces; and a listing of what you left out and why (`A/stage_1/left_out.txt`).

## Steps
0. Preflight, read-only: `date -u`; the digests of this brief and of the four other files of `P4` (given in my
   message; STOP if one differs); HEAD, branch, the status per rule 4 (21 lines); nothing staged; the six
   frozen digests; a listing of `EV` (the fourteen files) and of the three destinations under `REC` (five files
   each).
1. Task 0 (the two files under `A/final/`).
2. Task A. Count the words of the two groups of sections and the longest line outside code blocks, tables and block
   quotations.
3. Task B.
4. Check your text against your logs once more, sentence by sentence, and list in `A/final/claims_v1.txt` every
   number, time and digest of the text outside sections 5 and 6 with the file it comes from.
5. State check, read-only: status (21 lines, unchanged), nothing staged, `diff --stat` empty, the six
   digests.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A digest of step 0 differs. The status shows an
entry that this brief does not expect.

## Hand-back 4 (final message; short)
First line `PHASE 4 COMPLETE: first version written; staging tree prepared; nothing placed` or `STOPPED: ...`. Then:
the text's path, words (the two groups and in all), lines, sha256; YOUR FINDINGS ON MY NOTE, numbered and in full
(they are short), each with the line of the note and the source line it rests on; your decision on each of F1 to F4
in one line; any section where you could not say what the brief asks, and why; every figure of mine that you could
not reconcile with your own logs (do not adjust: report); the staging tree (files, bytes, the folders, what was left
out); the state check; every failure, breach and harness display with its clock reading, with your three counts
(messages with more than one tool call; commands with a relative repository path; commands with a second `cd`);
whether your context was compacted; what you did NOT do.
