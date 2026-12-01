# Brief — M2: F2 and F3 in Lean — Phase 6 (last reading of the session's texts; then the placement; NO commit)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) and the briefs of Phases 2 to 5 stay in force with the changes stated here. This brief is
`SP/psf_inputs_phase6/brief_psf_phase6.md` (read-only). The commission wins over every brief. Nothing here authorises
a push, a tag, an amend, a change or deletion of an existing file, `git add`, a commit, or any network use. In this
phase git stays READ-ONLY (rule 4): the index stays empty.

## 1. What stands after Phase 5
- Phase 5 is accepted. My script audit of your record (68 tool calls) confirms your counts: one message with two
  tool calls, one command with relative repository paths, no command without the leading `cd`, none with a second
  `cd`, no git mutation, no network command, one compaction record (21:34:49). Its pattern for protected locations
  matches two of your commands, both in text only (your log entry about the harness display; your search pattern
  over your own logs). My state check: 21 entries, nothing staged, all baseline files unchanged.
- **The report's second version is the FINAL text** (`A/final/main_text_v2.md`, 2,845 words, sha256
  `90fbe2efffda342aac1bbcb22d5ed27fa8464d5ec855816fcfd4a54373c90e53`): I read every changed line and my script
  confirms its quoted blocks and tables; I have no further finding. Your narrower wording for R4 is right (my "every
  file" was not exact). It is placed unchanged.
- Your reading of my two texts: nineteen of your twenty findings are adopted; finding 15 (the attribution line) is
  not adopted for the line itself — it is this programme's standing formula, fixed word for word by the author's
  standing instruction to the session — and is adopted in the message's body (a paragraph on who made what). My
  decisions, finding by finding: `SP/psf_final/decisions/01_decisions_on_the_subagent_reading_v1.txt`.
- I had found your staging defect of finding 5 independently, in my own check of your scratch tree (the author's
  untracked file names). Part B below removes it.

## 2. Part A — the last reading (if you find ANYTHING, you stop before the placement)
My staging tree is `SP/psf_stage_1/` (`MANIFEST.txt`: sha256, size, repository-relative path, source; `place/`: the
files at their repository-relative paths). Its two texts are the exact bytes to be placed:
`SP/psf_stage_1/place/docs/m2_plateau_mask_arcs_slide_failure_evidence/README.md` (the README, second version) and
`.../process/commit_message.txt` (the commit message, second version; no placeholders any more: it gives no file
counts). The diffs against the first versions are `SP/psf_final/earlier_versions/changes_first_to_second_README.diff.txt`
and `changes_first_to_second_commit_message.diff.txt`.
Read both texts in full as an adversary, as in Phase 5 (every sentence about your work against your logs; every
number against a file; every name between backticks against my `MANIFEST.txt`, your new map of Part B and the files
already in the evidence folder; what the commission's last section asks for). Things that are true only once Part B
is done as written (your filtered files; `process/inventory.txt`; `subagent/` holding the report's text versions and
your reading) are to be judged against Part B, not against the tree as it is now.
Write `A/final/reading_of_session_texts_v2.txt` (findings numbered, with class and the correct sentence; what you
checked and found right; what you could not check).
**If you have ANY finding, material or minor, other than the attribution line: STOP. Place nothing; hand back with
the first line `STOPPED: findings on the session's texts`.** Only if you have none do you go on to Part B.

## 3. Part B — the placement
All copying is done by scripts of yours (`python3 -I`; `open(dst, 'xb')`, never overwriting; mode 644; directories
755; sha256 of every placed file compared with its source afterwards); no file of the repository is changed or
deleted; the evidence folder's nineteen existing files (the fourteen outputs and `focused/`) are not touched.

B1. Your staging tree, new: `A/stage_2/place/` with `A/stage_map_2.tsv` (repository-relative destination, TAB,
    ABSOLUTE source path) and `A/stage_2/MANIFEST.txt`. Against `stage_1`:
    - **The author's untracked file names are not placed.** `p3_untracked_check.txt` is NOT staged; in its place a
      summary `subagent/runs_of_record/p3_untracked_check_summary.txt` (its line count, the count of `: OK` lines,
      the exit status you logged, and the size and sha256 of the full output, which stays in scratch). Every status
      and preflight file is staged as a FILTERED copy made by one script of yours: each line that names one of the
      author's untracked entries (the `?? ` lines of a status output other than this milestone's own new entries)
      is removed and one line is put in their place saying how many were removed and that they are the author's
      untracked entries, not reproduced; the script and a table of the sources (name, size and sha256 of the
      unfiltered file, lines removed) are staged as `subagent/logs/filter_untracked_names.py` and
      `subagent/logs/filtered_files.txt`. Afterwards a check of yours over the WHOLE of `stage_2` must find no line
      that begins `?? backups/` or `?? docs/postrelease_`, and no file that lists untracked paths otherwise; report
      its counts. (Tracked paths under `docs/postrelease_*` in lists of tracked files are public and may appear.)
    - The four outputs of `shasum -c` over the tracked list (663,944 bytes each) are replaced by summaries of the
      same kind (they repeat 8,136 tracked names each).
    - Added: the report's text versions and their companions under `subagent/text/` (`main_text_v1.md`,
      `main_text_v2.md`, `changes_v1_to_v2.txt`, `claims_v1.txt`, `claims_v2.txt`, `reading_of_session_texts_v1.txt`,
      `reading_of_session_texts_v2.txt`, and the scripts that built and checked them); your files of Phases 4, 5
      and 6 (preflights, state checks, staging helpers); your four logs as they stand when you copy them, each with
      a last line appended first that says it is the snapshot for the placement and gives `date -u`.
    - Added: one line in the map for the report, `docs/m2_plateau_mask_arcs_slide_failure_report.md`, with the
      source `A/final/main_text_v2.md` (absolute).
B2. Place the report (`cp -n` or your script): `docs/m2_plateau_mask_arcs_slide_failure_report.md`, byte-identical to
    `A/final/main_text_v2.md` (sha256 above).
B3. Place MY files: every line of `SP/psf_stage_1/MANIFEST.txt`, from `SP/psf_stage_1/place/<path>` to
    `REPO/<path>`; compare each with the manifest's sha256 and size after copying. Do not edit them.
B4. Place YOUR files from `A/stage_2/place/`.
B5. The manifest of the folder: `docs/m2_plateau_mask_arcs_slide_failure_evidence/process/inventory.txt`, made LAST:
    one line per file of the evidence folder except itself — sha256, two spaces, size in bytes, two spaces, the path
    relative to the evidence folder — sorted by path (plain byte order), LF-terminated.
B6. The commit's path list `A/commit_paths.txt` (repository-relative, one per line, sorted): the verbatim record,
    the report, the two modules, the five driver files, and every file of the evidence folder (the inventory
    included). Count it and count by group.
B7. Checks, by script, reported with numbers: every file of the evidence folder — no link, mode 644 (directories
    755), no name ending in `.lean`, `.olean`, `.ilean`, `.ndjson` or `.DS_Store`, empty files listed; the nineteen
    earlier files unchanged (compare with the digests you recorded in Phase 3); every file of my manifest and of
    your map identical to its source; the inventory covers exactly the other files and every line matches; the
    whole evidence folder holds no line beginning `?? backups/` or `?? docs/postrelease_`.
B8. State check, read-only: unfiltered status (expected 22 entries: the 21 and
    `?? docs/m2_plateau_mask_arcs_slide_failure_report.md`); nothing staged; `git -C ... diff --stat` empty; the
    seven frozen digests; `shasum -a 256 -c` of `B/tracked.sha256` and of `B/untracked.sha256` with the repository
    as working directory (count OK lines; keep the full outputs in scratch only).

## STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). Any finding in Part A. A destination that already
exists (never overwrite: report it). A frozen digest differs. The status shows an entry this brief does not expect.

## Hand-back 6 (final message; short)
First line `PHASE 6 COMPLETE: texts read with no finding; everything placed; nothing staged in git` or
`STOPPED: ...`. Then: Part A (what you checked; that you have no finding, or the findings); B1 (files and bytes of
`stage_2`, what changed against `stage_1`, the filter's table in summary, the check for untracked names with its
counts); B2 to B4 (files placed per source, each identical: counts); B5 (lines, sha256); B6 (the count, by group, and
the list's sha256); B7 (each check with its number); B8; every failure, breach and harness display with its clock
reading, with your three counts; whether your context was compacted; what you did NOT do.
