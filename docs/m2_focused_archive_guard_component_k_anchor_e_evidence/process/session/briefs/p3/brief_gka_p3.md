# Brief — M2: focused archive guard; component K and anchor E — Phase P3 (the report's second version; your reading of my two texts; your evidence tree, STAGED IN SCRATCH)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. Phase P2 is accepted. The first
brief (paths, rules 1 to 16), the P1 brief (rules 7, 8, 9) and the P2 brief stay in force with the changes stated
here. This brief is `SP/gka_inputs_p3/brief_gka_p3.md` (read-only). The commission wins over every brief. Nothing
here authorises a staging in git, a commit, a push, a tag, an amend or any network use. Git stays READ-ONLY. THE
REPOSITORY IS NOT CHANGED IN THIS PHASE: nothing is written under `REPO`, and nothing is placed under `REPO/docs`. No
Lean, no Lake, no verifier, no control run, no evaluation.

New read-only inputs, `IN3` = `SP/gka_inputs_p3`: this brief; `session_review_of_main_text_v1.txt` (my findings);
`session_cmp_of_five_outputs.txt` (my byte comparison, which your A5 missed); `my_failures.txt` (items 0 to 6);
`audits_phase1.txt`, `audits_phase1b.txt`, `audits_phase2.txt`, `audits_phaseP1.txt`, `audits_phaseP2.txt`;
`texts/evidence_README_v1.md` and `texts/commit_message_v1.txt` (my two texts, first versions). You write only under
`A/text/`, `A/paper/`, `A/stage/` (new) and the log files of `A`.

## 1. What my review of Phase P2 found
1. My script audit of your record (window from my send stamp 02:22:36 UTC): 41 tool calls (25 Bash, 8 Read, 4 Edit,
   3 Write, the hand-back); one message with two tool calls (two Edit calls, the record's stamp 02:43:31 — your B6);
   one error-flagged result (02:43:35 — your F6); no command without the leading `cd`, none with a second `cd`
   (the `cd_dummy` variable is no `cd`); no `lean` or `lake` command word; no network command; no git mutation; no
   relative repository path. I read all 25 submitted commands: your two searches over the Lean sources name every
   file from the permitted list through `xargs` (no wildcard, no directory, no closed module); no evidence folder
   and nothing of my folders was opened.
2. State check at 02:47:40 UTC: 19 entries, nothing staged, the lists unchanged except the one script, the
   untracked digest unchanged. Your two files have the digests you report; my citation check: the text 47 tagged
   quotations and 0 failures, the review 23 and 0.
3. Your review of my note: I accept every verdict — point 7 with your change (three definitions named `blank`,
   one a SymbolField); (S1) with the two links you supply (`arcEntry_pair`/`arcEntry_mem` for the converse, and
   `connected_iff_of_untouchedDuring` for locality); (S2) with your sharpening; (S3) with your extended quantifier;
   (S4); (S5). N-3 to N-9 are recorded as wording findings on my note; the note stays frozen as written.
4. Your Part A table agrees with my own recount of the two result files, cell for cell; the other figures I
   re-derived are listed at the head of `IN3/session_review_of_main_text_v1.txt`.

## Step 1 — the report's second version: `A/text/main_text_v2.md`
Apply `IN3/session_review_of_main_text_v1.txt` (R-1 to R-20; six MATERIAL, fourteen WORDING) to a COPY of v1 (v1
stays frozen). R-1 matters most: read it twice, and read lines 129 to 139 of
`docs/m2_verifier_repair_terminal_contact_report.md` and lines 86 to 96 of
`docs/m2_audit_names_guard_identity_anchor_e_report.md` again before you rewrite the sentence. Write
`A/text/changes_v1_to_v2.txt`: per finding, APPLIED (where, in one line) or NOT APPLIED (with the source that shows
my finding wrong). Any other change of yours is listed there too; make none silently. Then your word count
(limits: Summary 230, Part A 1,900, Part B 3,800, Part C 800, the whole 6,700) and your tag check
(`A/text/cite_check_main_v2_out.txt`). v2 is frozen when you hand back.

## Step 2 — your adversarial reading of my two texts: `A/text/reading_of_session_texts_v1.txt`
Read `IN3/texts/evidence_README_v1.md` and `IN3/texts/commit_message_v1.txt` against the files (every number, every
path, every statement about who did what and what was run; the README's paths against the layout of Step 3; its
`awk | shasum` line — you may try it on a manifest that you write for your stage tree IN SCRATCH). Findings M-1, …
each MATERIAL or WORDING, with the exact replacement you propose; counts at the end. The commit message's last four
lines (the attribution line, the blank line, the two Co-Authored-By lines) are a standing formula of the author:
leave them.

## Step 3 — your evidence tree, staged in scratch: `A/stage/`
Build `A/stage/place/docs/m2_focused_archive_guard_component_k_anchor_e_evidence/…` (plain copies; files mode 644,
directories 755; no link) and `A/stage/last_map.tsv`: one line per staged file, `repository-relative path<TAB>absolute
scratch source`, plus ONE line for the report (`docs/m2_focused_archive_guard_component_k_anchor_e_report.md<TAB>` the
absolute path of `A/text/main_text_v2.md`). Layout (E = the evidence folder):
- `E/guard/guard_change.diff` (from `A/run/`); `E/guard/spec_check_v2.txt`.
- `E/guard/candidates/`: both candidates, stored as `…_candidate_v1.sh.txt` and `…_candidate_v2.sh.txt`;
  `diff_v1_v2.txt`; `spec_check.txt` (v1's); the static checks and their scripts; the scripts, parts files and
  outputs that built the candidates.
- `E/guard/controls/`: `gka_guard_controls_v2.py`; `results_cs_r7.tsv`; `results_ci_r7.tsv`; `console_cs_r7.txt`;
  `console_ci_r7.txt`; `k17_table_r7.txt`; `cross_mode_r7.txt`; `compare_v1_r4_v2_r7.txt`; `derive_r7.py`; the
  text outputs of the two r7 run folders (their `out/` files, under `run_cs_r7/` and `run_ci_r7/`); and a NEW
  `README.md` of yours (at most 450 words): what the harness needs (macOS `hdiutil`, python3 3.10 or later), what it
  creates and removes, the exact command lines of the runs of record, what a row and each column of the result
  files mean, ACTUAL and SIMULATED, the met/not-met rule, and why each earlier run was repeated.
- `E/guard/controls/earlier_runs/`: the first harness, the consoles, result files, derived tables and `out/` files
  of the other runs.
- `E/focused/`: exactly the five files of `A/run/packaged/`, compared once more with `SP/gka_run/focused_out`.
- `E/focused_run/`: `focused_run_output.txt`, `start.txt`, `end.txt`, `output_vs_record.diff`. (My
  `session_cmp_of_five_outputs.txt` comes with MY tree, to this folder.)
- `E/paper/`: `blind_pass.md`, `blind_claims.txt`, `cited_paths.txt`, `review_of_session_note.txt`,
  `cite_check_review_out.txt`.
- `E/process/subagent/`: your four log files (a snapshot now; say so in a first line of a small `README.txt`
  there — the logs go on after the snapshot), `inputs_lsfiles.txt`, `text/` with `main_text_v1.md`,
  `changes_v1_to_v2.txt`, `check_tags.py`, the word-count and tag-check outputs of v1 and v2, and your reading of my
  texts.
Rules: nothing of `A/private/`; no image, no mounted tree, no replica tree; every `.sh` file gets the added suffix
`.txt`; no file ending in `.lean`, `.olean`, `.ilean`, `.ndjson`, `.dmg`; no `.DS_Store`; an empty file only if its
emptiness is the evidence (list them). PRIVACY CHECK, mandatory, on every staged file: count the occurrences of
the exact path of any file of `B/untracked.sha256` and the lines beginning with `?? ` — both counts must be 0;
report the counts and the script (`A/stage/privacy_check.py`), never a name. If a count is not 0: STOP, say which
staged file, and do not print the match. Report: files and bytes of the tree in total and per top-level folder, and
the ten largest files. If the tree exceeds 12 MB, say what you propose to leave out before leaving anything out.

My own files (the session's tree: `README.md`, `guard/session_sample/`, `paper/session_note_closed.md` and my
citation check, `process/session/`, `focused_run/session_cmp_of_five_outputs.txt`) and `MANIFEST.sha256` are NOT in
your tree; the placement of both trees, of the report and of the manifest is the next phase.

## STOP conditions
Rule 12 (a harness refusal). The privacy check is not 0 and 0. A finding of mine that you cannot apply without
changing a deduction's status: say so, do not soften it silently.

## Hand-back P3 (final message; concise)
First line `PHASE P3 COMPLETE: second version of the report, reading of the session's texts and the staged evidence
tree in scratch; nothing placed` or `STOPPED: ...`. Then: v2 (path, sha256, lines, words in all and per part, tag
check; R-1 to R-20 each APPLIED or NOT APPLIED in one line; the new R-1 sentence quoted in full); the reading of my
texts (counts; each finding in one line with its replacement); the stage tree (files, bytes, per folder, the ten
largest; the privacy counts; the empty files; what you left out and why; the digest of `last_map.tsv`); every
failure, rerun, breach and harness display with its clock reading — count your messages with more than one tool
call, your commands with a relative repository path and your commands with a second `cd` before you write "none";
whether your context was compacted; what you did NOT do.
