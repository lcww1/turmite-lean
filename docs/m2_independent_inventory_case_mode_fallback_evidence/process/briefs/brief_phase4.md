# Brief — M2: independent kernel inventory and the case-mode fallback: Phase 4 (the report; nothing is placed)

Phase 3 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force, with
the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY. No Lean, Lake or verifier run in this phase (the one production run is made). THE REPOSITORY IS NOT
CHANGED IN THIS PHASE: no command of yours creates, changes, moves or deletes anything under `REPO`.

## What my review of Phase 3 found
1. My script audits (from a copy of your record made at 18:10:14 GMT on 2026-11-29; `IN4/session_checks/audits_P3.txt`,
   `timeline_P3.txt`): 41 tool calls (21 Bash, 10 Edit, 4 Read, 5 Write, the hand-back); one message with two tool
   calls (18:08:46, two Edits of your hand-back file: your B3-1); no error-flagged result; no git write; no second
   `cd`. Exactly THREE repository-changing commands: 17:58:30 and 17:58:43 (the two placements, each alone) and
   17:59:37 (the run: the brief's command line character for character); no Bash command between that launch and its
   notice (18:03:18).
2. My own checks after the run (all in `IN4/session_checks/`; the figures are in `IN4/session_figures.txt`): the
   state check (21 status entries; 7,681 of 7,682 tracked files as at the baseline, the other the placed verifier;
   all 7,001 archive files and all 1,514 of the author's untracked files unchanged); the fourteen outputs identical
   to the blobs at `ccf81af0` and to the working tree, 14 of 14; the stream by my own decoder: 96 records, 96
   distinct identities, the trailer true, the transcript the records' texts; 36 signature blocks; the driver's line
   once, with 96; the placed files equal your final versions; the captured output against the previous one: the one
   differing place you report; by modification time the run wrote the fourteen files and rewrote the six statement
   files, nothing else outside `.git` and `.lake`, and nothing under `.lake`.
3. My fault sample again, on the PLACED verifier (88 runs on my own two images, 18:11:19 GMT): 0 mismatches.
4. Your map and what it leaves out: accepted as you describe it (no separate `hdiutil` file; the script copies, the
   non-driver process outputs, the empty `.err` files, `KernelReference_src.lean`, the development material and the
   after-run console captures are NOT placed). Both versions of `after_run_checks.py` with their outputs belong in
   the map (your F3-1 is part of the record).
5. My failure list is `IN4/my_failures.txt` (item 7 is new).

## New paths
- `IN4` = `SP/iif_inputs_phase4` (read-only): this brief; `session_figures.txt` (MY figures and decisions, each with
  the path its output will have in the evidence folder: cite them as the session's); `my_failures.txt`;
  `session_checks/` (my outputs as they stand, for your reading).
- `EV`, `OLD`, `VER`, `KR`, `KA` as before. In the report: `OC` = `EV/orchestrator_checks`, `PR` = `EV/process`.

## Rules for Phase 4
- NO repository-changing command; ONE tool call per message, Edits of your own scratch files included (B3-1 was
  this: count before you send); nothing here needs a background run.
- Your frozen files of Phases 1 to 3 stay as they are; new work goes into new files.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the 21 lines of your last state); nothing
   staged; `shasum -a 256` of `VER` and `KR` (the final hashes); the number of files in `EV` (14).
1. `A/main_text_v1.md` — this milestone's report (it will be
   `docs/m2_independent_inventory_case_mode_fallback_report.md`; no name in `A` contains the letters `report`). At
   most 2,400 words by a counting script whose output you keep, the Summary at most 140. Write for a reader who has
   the commission and none of our briefs: say what was defective, what was done, what was shown and by which kind of
   control, and what is not shown. Sections:
   - Summary.
   - 1 The independent inventory (the commission's sections 2 and 3). The defect, reproduced at `ccf81af0`: the
     parent's acceptance of the one-byte change and of the coordinated omission, at stage level (its final block)
     and at the ENTRY POINT (the two labelled faulty producers). The repair: the driver, what it derives and from
     what, the comparison in memory, V7, the one stage line, what stays (V1 to V6, the 28 targets, the allowlist,
     the producer's abort, the other five stages), and in one sentence the limit of its independence. The controls,
     one line each with the result and the part of the diagnostic that identifies the discrepancy: the commission's
     five bullets (M1, M2, M3 and M4, M5a to M5c, M6 and M7 with both genuine pairs passing against their own
     environments); the forbidden dependency, the target-module axiom and the missing target; the good fixture at the
     entry point; the damaged copies. Say for each whether it exercised the ENTRY POINT or the production comparison
     DIRECTLY (the commission asks for exactly this record), and name the fixture's retained features (the
     multiline, U+2028 and raw-guillemet names, the three same-display pairs, numeric against string).
   - 2 The case-mode fallback (section 4). The defect reproduced (the parent's misclassification under EIO, and what
     else the parent misreads). The rule as placed (L1, L2, E2 as repaired, E3) in a few sentences. ONE table of the
     scenarios with parent -> repaired outcome and refusal class PER FILE-SYSTEM MODE, every injected fault marked
     SIMULATED; the unrelated sibling; exit 2, zero tool calls and the unchanged replica on refusal, the destination
     and the tool shim on acceptance. The real APFS controls reused (populated, empty, digit-only), with totals per
     mode and how each mode was established independently; the 80 reservations, archive and alias checks, first-run
     and child-refusal behaviour.
   - 3 The production run: once, on the final sources; the fourteen comparisons; the 36; the 96 from the driver's own
     line and, separately, from the stream; the fixture count (112) with its source; the two lines of the captured
     output that differ from the previous milestone's.
   - 4 Preservation: what was compared with what, by whom (mine from `IN4/session_figures.txt` with their `OC` paths;
     yours from your state captures).
   - 5 Limits and unverified claims, each named exactly: the inventory's independence (your R-1 and R-10; what was
     not established); the guard's earlier predicates (F-1, with the accepted unrelated destination whose own lookup
     fails); F-2, F-3, F-5; G-2 and the two combinations that no control covers; everything that was only SIMULATED;
     one host, one Python, one toolchain; that M1 is your instance of "the reviewed one-byte change"; the panic path;
     what the session did not run (see `IN4/session_figures.txt`, D).
   - 6 Provenance: who decided and wrote what (the specifications R and F and the changes G1 to D2 are the session's
     — `IN4/session_figures.txt`, E; every line of both files, the control scripts and every run are yours; the
     session's own checks are the session's), the failures BY PARTY (yours from your logs, with times; mine quoted
     from `IN4/my_failures.txt` by item), and what is not claimed.
   Every number from an output you name; evidence cited by the path it WILL have under `EV` (your map; my `OC` and
   `PR` paths as `IN4/session_figures.txt` gives them). No commit hash of this milestone. Statements about conduct
   say which party did what. Frozen when you hand back; keep the word and character counts and the sha256.
2. Your map: `A/last_map_p4.tsv`, the draft brought up to date (the report file; its version record under
   `EV/process/text_versions/`; both versions of the after-run checks; what this phase adds to
   `EV/process/subagent/`), with a new pending list; checked by your script as before.
3. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged.

## Hand-back 4 (concise; I read the report myself)
First line `PHASE 4 COMPLETE: the report drafted; nothing placed` or `STOPPED: ...`. Then: the report (sha256, words,
Summary words); anything the brief asks for that the report does not carry, and why; any figure of mine that you
could not reconcile with your own outputs; the map (files, bytes; what is pending); every failure, rerun, breach and
harness display with its clock reading — count your messages with more than one tool call, your commands with a
relative repository path and your commands with a second `cd` before you write "none"; what you did not do.
