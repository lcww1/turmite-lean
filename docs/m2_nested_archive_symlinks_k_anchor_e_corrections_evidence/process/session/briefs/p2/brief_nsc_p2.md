# Brief — M2: nested archive symlinks; corrections to the K and anchor E paper — Phase P2 (your reading of my source notes; the report's first version and your evidence tree, IN SCRATCH)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. Phase P1 is accepted: your
correction note is frozen and I have read it in full. All earlier briefs stay in force with the changes stated
here. This brief is `SP/nsc_inputs_p2/brief_nsc_p2.md` (read-only). The commission wins over every brief. Nothing
here authorises a staging in git, a commit, a push, a tag, an amend or any network use. Git stays READ-ONLY. THE
REPOSITORY IS NOT CHANGED IN THIS PHASE. No Lean, no Lake, no verifier, no control run, no evaluation.

New read-only inputs, `IN2` = `SP/nsc_inputs_p2`: this brief; `session_note_closed.md` (my source notes, frozen
before your note; sha256 `b08fbaaf4652d78e1c8ce35e4e02d156bba86a164842db277e3755368b5912ac`); `my_failures.txt`
(item 0); `session_cmp_of_five_outputs.txt` (my byte comparison of the five outputs); `session_sample/` (my own
sample of the guard: harness, two consoles, three result files); `01_harness_refusal_p1.txt` (my decision on your
R1); the four audit files of your record; `cite_check_correction_note_v1.txt`. You write only under `A/paper/`,
`A/text/` (new), `A/stage/` (new) and the log files of `A`. The paper rules of Phase P1 (rules 7, 8, 9 as that
brief changed them; the dropped search stays dropped) hold for every source reading of this phase.

## 1. What my review of Phase P1 found
1. My script audits of your record, each window from my send stamp taken from the record: the stopped part
   (from 19:23:34 UTC) 16 tool calls (6 Bash, 9 Read, the hand-back), one error-flagged result (19:26:46, the
   refused command); the resumed part (from 19:29:11 UTC) 20 tool calls (5 Bash, 7 Read, 5 Write, 2 Edit, the
   hand-back), none error-flagged; every message one tool call; no relative repository path in the resumed part;
   the seven Lean files of the resumed part read by name with the Read tool; no command of the resumed part redoes
   the dropped search. With Phases 1 and 2 (75 and 17) the windows sum to the 128 tool calls of your whole record.
2. State check at 19:44 UTC: 19 entries (the author's 17, the record, the modified script), nothing staged, the
   lists unchanged except the one script, the untracked digest unchanged.
3. Your note: sha256 `71d0227d…1252`; my citation check: 77 tagged quotations, 0 failures.
4. I found no error in the note. It and my frozen notes agree on all five corrections: (1) the common package and
   which premises of `E_recognised` it discharges; (2) the context at x, the role side and the off-arc relation
   in T_{i+3}, and that the premise which fails is the connectivity premise, not validity; (3) the third and
   fourth conjuncts of `blank_returns_classification`; (4) established / unproved / no witness supplied; (5) the
   three things a swap must show and the ρ = 3 example. Your table of twelve superseded sentences goes beyond my
   notes; I checked its B4 line 275 entry ("no valid context on K") against the report: right.
5. Where my notes say more — TO BE CHECKED BY YOU before it enters the report:
   - (V) Validity AT v, derived, not conditional (my notes, C2). The commission: "Give the domain, specified role
     side and off-arc relation in the correct tiling for each history claimed." Node 7, ρ = 3: Node7Domain blank v
     x from the equal counts and origin curves at offsets ≤ 3 = ρ (the field relation with `visitCount_toggleOn`
     and `onGamma_toggleOn`) and K2_v = K2_u (agreement at offsets 0 and 1 < ρ); the role side through
     OnGamma σ_{v+3} = OnGamma σ_{u+3}; OtherArc through tiling σ_{v+3} x = tiling σ_{u+3} x (`tiling_toggleOn`).
     Node 11, ρ ≥ 4: Node11Domain blank v x and OnCompanion σ_{v+3} ⟨x, s⟩ through `onCompanion_toggleOn` with
     `zero_below` at offset 3 < ρ. Check each clause with its declaration; say what stays EP.
   - (W) The swap, sharper (my notes, C5, and my reading of your item 1). (H) GIVES ρ and the terminal pair, so the
     two theorems that use u < v (`firstSinglePass_exists`, `terminal_sliding`) are not needed by a derivation
     that starts from (H); what a swapped derivation needs is FirstSinglePass v u ρ and the same x, s, b — which
     the report's B1 symmetry would supply for the selected witness IF it holds (EP) — and, above all, a
     derivation whose every premise holds in both histories. "Account for the ordered hypothesis u < v": say
     exactly where the order is used and where it is not. Your "may reach another cell and another curve" should
     become a statement of what must be shown, not a possibility.
   - (X) `meetsLine_iff_of_connected` (AxisIncidence.lean:52) for "the curve through q" in CL3; and read the
     declaration of `original_mask_avoids_K2` (ShiftedData.lean, by name) so that your §4 item goes.
6. The harness refusal: my decision is `IN2/01_harness_refusal_p1.txt`. It is reported to the author; Part C of the
   report states it.

## Step 1 — your reading of my notes → `A/paper/review_of_session_note.txt`
Read `IN2/session_note_closed.md` in full against the sources and your note. Findings N-1, … each MATERIAL (the step
is wrong or unsupported: it does not enter the report) or WORDING, counts at the end; every line number my notes
give checked. For (V), (W), (X) say CONFIRMED (with the declarations), CONFIRMED WITH A CHANGE or NOT CONFIRMED. A
step of mine that you cannot confirm is reported as mine and unconfirmed, or left out — never silently repaired.

## Step 2 — the report, in scratch: `A/text/main_text_v1.md`
(The repository file will be `docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report.md`; in `A` no file name
contains the letters of rule 13.) One document, at most 5,900 words by your counting script:

Title; a line naming the branch and the baseline commit; then
- **Summary** (at most 220 words): the guard first (the gap, the repair, the controls on both volumes, the one
  production run, five outputs identical), then the corrections (five, by name; the corrected verdict in one
  sentence; "paper results, not kernel-checked").
- **Part A — the nested archive symlink guard** (at most 1,800 words). A1 the gap, with the inherited control as
  the baseline record ("Keep the inherited control as the baseline record."): K17.N2 of the previous evidence
  (`docs/m2_focused_archive_guard_component_k_anchor_e_evidence/guard/controls/k17_table_r7.txt`; the copy in
  `OPEN/prior_controls/`) and the base's outcome in r10. A2 the repair: the discovery (what it lists, what it
  stats, what it never follows, what refuses), what is preserved byte for byte, the diff's numbers. A3 the
  acceptance evidence, bullet by bullet of the commission: the K18 cases (a table: route or property; cases; base
  → repaired; volume; ACTUAL / SIMULATED / TRACED), the seven reuse items with their case ids, the counts of the
  runs of record r10 per volume, the one changed outcome against r7, the run times of the cycle cases, and "the
  commands actually run" (where they are recorded; quote the two command lines of r10 and the production line).
  A4 the session's independent sample (take every number from `IN2/session_sample/`: the base dry run, 75 cases,
  66 met, the nine not met; v4, 75 cases on the scratch volume and on a case-sensitive image). A5 the ONE
  production run and the five comparisons — yours against the copies of the Git blobs, mine by `git cat-file`
  (`IN2/session_cmp_of_five_outputs.txt`) — the three public signatures, the 18 declarations, the captured
  output's differences. A6 limits and open points, each named exactly: the limits list as it stands for the placed
  script; THE READING QUESTION for the author (an archive name reachable only through a directory link — the
  plain-link case and the link inside a link's target — is recognised only by its marker; the session read
  "archives belonging to docs/" as bounding the walk to what physically lies under `docs/`; the cases that record
  it); the fail-closed consequence (any failed lookup under `docs/` refuses every destination; the session's
  read-only count of the real `docs/`: 569 directories, 10,487 entries, no link, 118 directories named
  `*_evidence`, no lookup error); refusal texts can name deep entries of `docs/`. Who decided what: the design H0
  to H6 and the sample are the session's; the implementation, the harness changes and every run are yours.
- **Part B — the correction note** (at most 2,900 words): your note, revised: with (V), (W), (X) as far as Step 1
  confirmed them; every correction with superseded claim, corrected statement, reason, exact source declaration;
  the table of superseded sentences; the corrected verdict in the commission's words; what is not established.
  For every NP say whose it is: "both" (your note and my notes, independently), "subagent", or "session, checked
  by the subagent in Phase P2". The report at `c03ea00f` stays as it is: this note supersedes its sentences, it
  does not edit them.
- **Part C — provenance** (at most 850 words): what was actually run and by whom (the control runs r9 and r10 in
  replicas on disposable images; the session's sample; the ONE production run) against earlier evidence not rerun
  ("The prior full-verifier and independent kernel records are sufficient for this driver-only change."); THE
  HARNESS REFUSAL of Phase P1 and what was done about it; credits by party; failures, breaches and harness displays
  BY PARTY — yours from your logs with their logged clock readings, mine quoted from `IN2/my_failures.txt` and from
  this brief (my audit figures per phase; that your Phase 1 hand-back counted one message with more than one tool
  call where the record has two); what is NOT claimed (no theorem added or changed; Part B is not kernel-checked;
  whether a collision exists stays open; the later ρ ≥ 4 reachability audit is not started). One sentence that the
  text was frozen before the placement, which the session does by script, and that the placement, your check of
  the placed tree and the commit are recorded in the commit message and in the session's hand-back.

Rules for the text: citations as in your note, every tagged quotation verified by your checker; every number from
an output or a file you name; no blanket conduct sentence; no untracked file name of the author anywhere; where the
text points to evidence use the path it WILL have under
`docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/` (Step 3's layout). `A/text/main_text_v1.md` is
frozen when you hand back.

## Step 3 — your evidence tree, staged in scratch: `A/stage/`
Build `A/stage/place/docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/…` (plain copies; files mode
644, directories 755; no link) and `A/stage/last_map.tsv` (one line per staged file: repository-relative
path<TAB>absolute scratch source; plus ONE line for the report, whose source is the absolute path of
`A/text/main_text_v1.md` for now). Layout (E = the evidence folder):
- `E/guard/guard_change.diff`; `E/guard/spec_check_v4.txt`.
- `E/guard/candidates/`: v3 and v4 stored as `…_candidate_v3.sh.txt`, `…_candidate_v4.sh.txt`; the diffs; the
  static checks with their scripts; the scripts, parts files and logs that built the candidates.
- `E/guard/controls/`: the harness of record `nsc_guard_controls_b.py`; how it was made from the inherited one
  (the copy, both patch-parts files, both make scripts with their logs, the diffs); `derive_nsc.py`,
  `k18_compact.py`; `results_cs_r10.tsv`, `results_ci_r10.tsv`; both consoles of r10; `k18_table_r10.txt`,
  `k18_compact_r10.txt`, `cross_mode_r10.txt`, `compare_r7cand_r10.txt`, `summary_r10.txt`; `commands_run.txt`;
  the `out/` files of the two r10 run folders under `run_cs_r10/` and `run_ci_r10/` (their `invocation.txt`
  among them); a NEW `README.md` of yours (at most 450 words): what the harness needs, what it creates and
  removes, THE COMMAND LINES AS RECORDED (not reconstructed), what a row and each column mean, ACTUAL, SIMULATED
  and TRACED, the met rule, why r9 was followed by r10; `earlier_runs/` for r9 (console, summary, invocation; its
  per-case logs left out).
- `E/focused/`: exactly the five files of `A/run/packaged/`, compared once more with `SP/nsc_run/focused_out`.
- `E/focused_run/`: `focused_run_output.txt`, `start.txt`, `end.txt`, `output_vs_record.diff`, `placement.txt`.
- `E/paper/`: `correction_note_v1.md`, `correction_claims_v1.txt`, `review_of_session_note.txt`, your checker
  and its outputs.
- `E/process/subagent/`: your log files (a snapshot now, with a `README.txt` giving the time; the logs go on),
  the two `hdiutil` listings, `text/` with the versions of the
  report, the word-count and tag-check outputs.
Rules: nothing of `A/private/`; no image, no mounted tree, no replica tree; every `.sh` file gets the added suffix
`.txt`; no file ending in `.lean`, `.olean`, `.ilean`, `.ndjson`, `.dmg`; no `.DS_Store`; no empty file unless its
emptiness is the evidence (list them); no path with a space. PRIVACY CHECK, mandatory, on every staged file and on
the report's text: occurrences of the exact path of a file of `B/untracked.sha256`: 0; lines beginning with `?? `:
0 — report counts and the script, never a name; if a count is not 0: STOP. Report files and bytes in total and per
top-level folder and the five largest files. If the tree exceeds 12 MB, say what you propose to leave out before
leaving anything out.

## STOP conditions
Rule 12 (a harness refusal). The privacy check is not 0 and 0. A MATERIAL finding on my notes that changes a
correction: finish the other steps and say so in the first lines of the hand-back.

## Hand-back P2 (final message; concise)
First line `PHASE P2 COMPLETE: reading of the notes done; first version of the report and the staged tree in
scratch; nothing placed` or `STOPPED: ...`. Then: the reading (counts; each finding in one line; (V), (W), (X) with
their verdicts); the text (path, sha256, lines, words in all and per part, tag check); the tree (files, bytes, per
folder, the five largest, privacy counts, the map's digest and line count); every failure, breach and harness
display with its clock reading taken from a display of your log — count your messages with more than one tool call
from your record of this phase's messages, your commands with a relative repository path and your commands with a
second `cd` before you write "none"; whether your context was compacted; what you did NOT do.
