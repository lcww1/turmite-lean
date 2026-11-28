# Brief — M2: audit names, guard identity, anchor E: Phase 2 (second version of the script; the controls again; placement; THE ONE production run; the report edit; drafts)

Phase 1 is accepted. This brief continues the first one: its paths, rules and the commission stay in force, with
the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY.

## What my review of Phase 1 found
1. My script audits (from a copy of your record made at 18:26:13 GMT on 2026-11-28): 62 tool calls (35 Bash, 15
   Read, 8 Write, 3 Edit, the hand-back); every message with exactly one tool call; no error-flagged result; no git
   write; no second `cd`; nothing written outside `A`; nothing created in the repository. State check identical to
   the one at the launch.
2. I read your diff in full (my own `diff -u`: 62 lines added, 16 removed, v1 sha256 `2c10dd6c…5590`). The two
   repairs are accepted as you wrote them, with ONE change, which is your own intention: the name pattern must not
   carry the two guillemet characters literally. Line 439 becomes exactly
   `tname = re.compile(r"(?:«[^»]*»|[^\s«])+")` — the six-character escapes inside the raw string,
   which `re` itself interprets — so that the script's two Python here-documents are ASCII-only again (the file's
   one other non-ASCII line is the dash of the usage comment, line 20, as at the baseline).
3. Your review of my proposed B5/B7 text: all eight findings adopted (T-6: your option (i), nothing added). The
   FINAL text is `IN2/final_B5_B7.md`: four exact OLD → NEW pairs; applied to the report they change exactly its
   lines 129, 137 and 139, keep its 171 lines, and give a file of 36,906 bytes with sha256
   `01be4fec92fb3b4ecfd851a1300e41ac1c97de072c37f048ab76c814924444b0` (my own application in scratch; my citation
   check of that result: 70 tagged quotations, 0 failures).
4. Your flaws of N and I are noted for the report (the over-protection assumption of the folding comparison beyond
   ASCII; the unreachable refusal branch of I1; the probe reached only when a reserved directory is absent; the
   opening guillemet without an escape). Your note on the old report's Summary, A2, A3 and A6: they stay as the
   record of `6a1e91bf`; this milestone's own report says so.
5. My own failures so far are in `IN2/my_failures.txt`.

## New paths
- `IN2` = `SP/nfa_inputs_phase2` (read-only): this brief; `final_B5_B7.md`; `my_failures.txt`.
- `EV` = `REPO/docs/m2_audit_names_guard_identity_anchor_e_evidence` — it does NOT exist and you do not create it: the
  verifier creates it in its one run (step 5).
- `REP` = `REPO/docs/m2_verifier_repair_terminal_contact_report.md` (the previous milestone's report; edited once, in
  step 6).

## Rule changes for Phase 2
- Rule 11 becomes: the repository is changed in this phase by at most THREE commands of yours, each ALONE in its
  command apart from the leading `cd`, each the only tool call of its message, every path absolute: the placement of
  the verifier (step 4), the production run (step 5) and the placement of the edited report (step 6). What the run
  itself writes — `EV` with the thirteen outputs, Lake's build products, the regenerated
  `scripts/*/TheoremStatements.lean` files — is the verifier's doing. Nothing else: nothing staged, nothing placed in
  `EV` by you (the other evidence files are placed in a later phase, through staging trees).
- Rule 9 for step 5 only: the verifier runs with `REPO` as the project, ONCE, `nice -n 19`, nothing else compiling.
- In `A`: results of Phase 1 stay as they are; the second run of the suites writes into new folders.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the same 18 lines); nothing staged;
   `shasum -a 256` of `REPO/scripts/verify_parity.sh` (the baseline `c01c5d65…2c8e`) and of `REP`
   (`9a06366dec3568fe748338f6f91fbd640f514a2d1c617d53c8d633b9947e4c86`); `test ! -e` on `EV`.
1. `A/verify_parity_repaired_v2.sh` = your v1 with exactly ONE replacement (the `tname` line, point 2 above), by a
   script; its diff against v1 and against the baseline (`A/verifier_diff_v2.txt`); a check that no byte outside
   ASCII remains between the two `python3 - <<'PY'` lines and their closing `PY` lines; `sh -n`; both here-documents
   compile. THIS is the final script.
2. BOTH suites again on v2, logs of record in new folders: the guard controls in mode CI and in mode CS (the image
   created, attached and detached by your script as before), the comparison of the modes, and the audit controls
   with their two full runs (R-both, R-forbidden) and the labelled copies. One process at a time. If any expectation
   is not met: STOP and hand back; nothing is placed.
3. SECOND READING of the report text (scratch): read `IN2/final_B5_B7.md` against your findings T-1 to T-8, the
   commission's section 4 and the sources. Write `A/review_of_final_B5_B7.txt`: is each finding answered; findings
   F-1, … (MATERIAL or WORDING) on the final text, if any. IF THERE IS ANY FINDING, of either class: do NOT carry out
   step 6 — the report stays untouched in this phase, and I decide; steps 4 and 5 do not depend on it and go ahead.
4. PLACEMENT of the verifier — one command, alone:
   `cp <A>/verify_parity_repaired_v2.sh /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh` (write `<A>`
   out in full). Then, read-only (a separate command): its sha256 equals v2's; mode 644;
   `git -C … diff --numstat -- /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh`; the status of rule 4
   shows exactly one more line; `test ! -e` on `EV`.
5. THE ONE PRODUCTION RUN (the commission: "Run the repaired production verifier once on the final verifier and
   existing Lean sources into a genuinely fresh docs/ evidence destination."). One command, alone, in the
   background, its output redirected by you into `A`:
   `EVIDENCE=/Users/liamwelsh/Claude/turmite-lean/docs/m2_audit_names_guard_identity_anchor_e_evidence nice -n 19 sh /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh > <A>/production_run_output.txt 2>&1`
   `date -u` before and after. IF IT DOES NOT END WITH `verify_parity: PASS`: do NOT run it again, do not touch `EV`;
   record the exit status and the last 40 lines and STOP. After it, read-only, by a script whose output you keep
   (`A/after_run_checks.py`): exit status and last line; the number of `Compiled …` lines and of lines containing
   `warning` or `error`; `EV` holds exactly thirteen files; EACH compared byte for byte (`cmp`, both sha256) with its
   namesake in `OLD` (the commission: "Compare all 13 standard outputs byte for byte with
   docs/m2_verifier_repair_terminal_contact_evidence/ at 6a1e91bf"); the 36 signature blocks and 96 records "from the
   files"; the run's output against `OLD/verify_parity_output.txt`; the status; nothing staged;
   `shasum -a 256 -c` of `B/tracked.sha256` (expected: every line OK but the verifier's).
6. THE REPORT EDIT (only if step 3 found nothing). A script of yours applies the four pairs of
   `IN2/final_B5_B7.md` to a COPY of `REP` in `A` (`A/rep_after_edit.md`): each OLD exactly once; the result has the
   sha256 of point 3 above, 171 lines, and differs from `REP` in exactly lines 129, 137 and 139; your citation
   checker passes on the whole result (say the count). If any of this fails: STOP before the placement. Then ONE
   command, alone: `cp <A>/rep_after_edit.md /Users/liamwelsh/Claude/turmite-lean/docs/m2_verifier_repair_terminal_contact_report.md`.
   Then read-only: sha256; mode 644; `git -C … diff --numstat` for that path (expected `3 3`); the status (one more
   ` M` line).
7. Drafts in scratch (nothing placed):
   - `A/main_text_v1.md` — this milestone's own short report (it will be
     `docs/m2_audit_names_guard_identity_anchor_e_report.md`; no name in `A` contains the letters `report`), at most
     1,700 words by a counting script: Summary (at most 130 words); 1 the record names (the two reviewed failures
     reproduced at `6a1e91bf`, with the records as Lean printed them; the repair N; the controls, one line each with
     the result); 2 the destination guard (the reviewed defect reproduced on a case-sensitive volume; the rule I;
     ONE table of the cases a–e with baseline → repaired outcome PER FILE-SYSTEM MODE, the file systems as recorded
     and the lookup observation of each; the totals per mode); 3 the correction of B5 and B7 (what was wrong, the
     four replacements by their first words, what is kept; that the previous report's Summary, A2, A3 and A6 still
     describe the guard and the validation of `6a1e91bf` and are not edited, as the commission limits the edit to B5
     and B7); 4 the production run and the thirteen comparisons, the 36 and 96; 5 limits (your flaws of N and I,
     named exactly; what could not be run, if anything); 6 provenance: who decided and wrote what (the
     specifications N and I and the final B5/B7 text are the session's; the script lines, the control scripts and
     every run are yours), failures BY PARTY (yours from your logs, with times; mine quoted from
     `IN2/my_failures.txt`), and what is not claimed. Every number from an output you name; evidence cited by the
     path it WILL have under `EV` (see the plan). Frozen when you hand back.
   - `A/regression/README_regression.md` — the "short reproduction note" the commission asks for: what each script
     runs, what it needs (the pinned toolchain; `hdiutil`; a current `.lake/build`), how long it takes, how to rerun
     it, and what it leaves behind; written for the EVIDENCE layout below, not for your scratch layout.
   - `A/last_map_draft.tsv` (`<repository-relative destination><TAB><source path relative to SP>`) for every file
     YOU will place, and `A/last_map_pending.txt` for those that exist only later; checked by a script (sources
     exist, no destination twice, no forbidden suffix `.lean` `.olean` `.ilean` `.ndjson`, nothing outside `EV` and
     the report file, sizes).
   THE PLAN for `EV` (placed in a later phase): from YOUR tree — the report file
   `docs/m2_audit_names_guard_identity_anchor_e_report.md` (your final text); `EV/verify_parity_output.txt`;
   `EV/verifier_diff.txt` (baseline → final script); `EV/after_run_checks.py` and its output; `EV/regression/` (the
   four control scripts in their final form, the reproduction note, the logs of record of the v2 runs — per mode,
   with the `hdiutil` log and the file-system record — the comparison of the modes, the audit log, the fixture
   states as diffs, results files); `EV/regression/first_version/` (the logs of the Phase 1 runs on v1);
   `EV/report_edit/` (your two reviews of my text, the applying script and its output, a unified diff of the report
   before and after, the citation-check output); `EV/process/subagent/` (your logs as snapshots, `spec_check.txt`,
   the scripts that made v1 and v2, both versions as inert `.sh.txt`, their diffs, your state captures);
   `EV/process/text_versions/` (the versions of this milestone's report with hashes, word counts, checks);
   `EV/process/` itself: your readings of my texts and `failures_and_reruns.txt` with its generator; LAST the
   inventory. From MY tree: `EV/README.md`, `EV/orchestrator_checks/`, my files of `EV/process/` (briefs, my proposed
   and final B5/B7 texts, my failure lists, the commit message, my clock, my audits). NOT placed: replicas, isolated
   copies, the disk image, shims, derived working folders.
8. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged; no process of yours left
   running; the image detached.

## Hand-back 2 (concise; I re-check everything myself)
First line `PHASE 2 COMPLETE: verifier placed; one production run, PASS; thirteen outputs identical; report edited`
(or `… report NOT edited: findings` if step 3 found something) or `STOPPED: …`. Then: v2 (sha256, lines, the diff
counts against the baseline; the ASCII check); the suites on v2 per mode and for the audit (runs, expectations met /
not met, times; anything that differs from the Phase 1 results); the second reading (counts; each finding in one
line); the three repository writes with their clock readings; the production run (start, end, exit status, last
line, counts); the thirteen comparisons; the 36 and 96; the report edit (sha256 of the result, numstat, citation
count); the drafts (paths, sha256, words; the map: files, bytes, by folder; what is pending; anything of the plan
that cannot be done); every failure, rerun, breach and harness display with its clock reading — count your messages
with more than one tool call, your commands with a relative repository path and your commands with a second `cd`
before you write "none"; what you did not do.
