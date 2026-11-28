# Brief — M2 verifier repairs and terminal companion contact: Phase 2 (my second version of the script; the controls again; placement; THE ONE production run)

Phase 1 is accepted. This brief continues the first one: its paths, rules and the commission stay in force, with
the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY. The paper question is still not started.

## What my review of Phase 1 found
1. My script audits (from a copy of your record made at 14:00:38 GMT on 2026-11-28): 63 tool calls (35 Bash, 12
   Read, 10 Edit, 5 Write, the hand-back); every message with exactly one tool call; no error-flagged result; no git
   write; no Write or Edit outside `A`; nothing created in the repository. Three Bash commands name a repository path
   in relative form by my script's pattern (13:17:32, 13:18:45, 13:35:26); you reported four, with the reasons. Two
   commands (13:45:25, 13:54:37) displayed, by `cat`, the output files that the harness keeps for your own two
   background commands under its `tasks/` folder. Rule 8 says "no task file"; I meant transcripts and other
   sessions' files, so I do not count these — but from now on redirect a background command's output into a file
   under `A` yourself and read THAT file; do not open anything under the harness's `tasks/` folder.
2. I read your diff in full (my own `diff -u` of `OPEN/verify_parity_baseline.sh` against your v1: 55 lines added, 6
   removed, the same body as your `verifier_diff_v1.txt`) and both logs of record. The two repairs are accepted as
   you wrote them.
3. Your flaw G1 (a reserved name whose directory is absent is refused by spelling only, so its letter-case variants
   pass both versions — your x08): in the repository all 80 reserved directories exist (my check), so the gap is not
   open today; but the header now says that the reserved names "stay refused even where the directory does not
   exist", and on this volume another letter case is the same name. I DECIDED TO CLOSE IT, with eight lines of my
   own: `IN2/verify_parity_repaired_v2.sh` = your v1 + one header line + a comment and five code lines placed AFTER
   the "already exists" check, immediately before `print(resolved)` — there, so that no outcome and no message of
   any case you have already run changes. The diff is `IN2/diff_v1_to_v2.txt` (8 lines added, none removed). I made
   it by exact replacements and compiled the two Python blocks for syntax; I did not run it. YOU are its reviewer
   (step 1) and its tester (step 3).
4. Your flaw V2 (no control covers a generated auxiliary of a private declaration): one more control, PA (step 2).
5. Your other points — G2 (the wording of the refusal for g06f), G3 (an existing ancestor that is a file), V1 (a
   public record outside the stage's namespace), V3 (the first-contact stage's pattern, line 320), the Parity stage's
   inventory by name prefix — are recorded for the author and change nothing here.

## New paths
- `IN2` = `SP/vrc_inputs_phase2` (read-only): this brief; `verify_parity_repaired_v2.sh` (432 lines, sha256
  `c01c5d6543ecc687d1cf3a8600c22b6aa51c6e0f0da570bb448a459f8e532c8e`); `diff_v1_to_v2.txt`.
- `EV` = `REPO/docs/m2_verifier_repair_terminal_contact_evidence` — it does NOT exist yet and you do not create it:
  the verifier creates it in its one run (step 5).

## Rule changes for Phase 2
- Rule 11 becomes: the repository is changed in this phase by exactly TWO commands of yours, each ALONE in its
  command apart from the leading `cd`, each the only tool call of its message, every path absolute: the placement of
  step 4 and the run of step 5. What the run itself writes — `EV` with the thirteen outputs, Lake's build products,
  the regenerated `scripts/*/TheoremStatements.lean` files — is the verifier's doing. Nothing else: no file created,
  moved or deleted under `REPO`, nothing staged, nothing placed in `EV` by you (the other evidence files are placed
  in the last phase, through staging trees).
- Rule 9 for step 5 only: the verifier runs with `REPO` as the project, ONCE, `nice -n 19`, no other build or run in
  parallel. Everywhere else Lean and Lake still run only inside your isolated copies.
- In `A`: results and scripts of Phase 1 stay as they are. Work on COPIES of the two regression scripts in a new
  folder `A/regression_v2/`; its logs of record come from the FINAL state of those copies (if you edit a script
  after a run of record, rerun and say so).

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (expected: the same 18 lines); nothing
   staged; `shasum -a 256` of `REPO/scripts/verify_parity.sh` (still the baseline `09056f04…86ac`) and of
   `IN2/verify_parity_repaired_v2.sh`; `test ! -e` on `EV`.
1. ADVERSARIAL REVIEW of my eight lines (scratch only): read `IN2/diff_v1_to_v2.txt` and the guard block of v2 as a
   whole. Look for: a destination the commission wants accepted that the new lines refuse (the commission: "A new
   run must still be able to create its own genuinely fresh evidence directory under docs/ for the first time.";
   "Preserve legitimate fresh destinations in ordinary, unprotected parents."); a case whose outcome or message
   changes against v1; a wrong claim in my two comments or in the message; an error of the code (`relpath`,
   `casefold`, the separator, a name that is a prefix of another name). Write `A/review_of_v2_lines.txt`: findings
   V2L-1, … each MATERIAL (stops the placement) or WORDING, with the counts at the end; if there is none, say so. A
   MATERIAL finding: STOP and hand back; nothing is placed.
2. The regression scripts, final versions in `A/regression_v2/` (copies of the Phase 1 scripts, then edited):
   - guard: your informational x08 becomes an expectation, g14 — a reserved name whose stand-in is REMOVED, in
     another letter case, as root and as `…/child`: baseline A → repaired R (the baseline log shows what it
     created); add g15 — an EXISTING reserved root in another letter case (`docs/PARITY_CERTIFICATE_EVIDENCE`):
     R → R, refused as existing by both, with the same standard error; and g16 — a fresh name that merely CONTAINS a
     reserved name in another letter case as a proper prefix without a separator
     (`docs/PARITY_CERTIFICATE_EVIDENCE_2`): A → A. Everything else as in Phase 1. In addition the script (or a
     small companion script) shows, from the recorded standard-error texts, that for every case of the Phase 1
     matrix the outcome and the complete standard error of v2 equal those of v1, x08 excepted.
   - private audit: one more control, PA (stage level, after P+U): a PRIVATE declaration of the copy's
     `Terminal.lean` for which Lean generates an auxiliary constant under the private name. First fixture:
     `private def vrc_fixture_private_def (n : Nat) : Fin (n + 1) := ⟨0, by omega⟩` with
     `theorem vrc_fixture_public_def (n : Nat) : (vrc_fixture_private_def n).val = 0 := rfl`. Build, run the
     command of line 210, list EVERY record that the baseline's 96 do not contain, exactly as Lean printed it, and
     run the repaired final block against the P+U run's other twelve outputs and this audit. Expected: at least one
     record whose name extends a private fixture name by a generated suffix; every record matches; the block
     accepts. If Lean generates no such constant for this fixture, try ONE other fixture of your choice, then stop
     and report what was printed. (No `sorry`, `admit`, `native_decide`, `#eval`, `#reduce`.)
3. Run both suites with `--under-test IN2/verify_parity_repaired_v2.sh` (the guard suite first; then the private
   audit with its two full runs, one process at a time). Logs of record in `A/regression_v2/`. If any expectation
   is not met: STOP and hand back; nothing is placed.
4. PLACEMENT — one command, alone:
   `cp /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/vrc_inputs_phase2/verify_parity_repaired_v2.sh /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh`
   Then, read-only (a separate command): the repository file's sha256 is `c01c5d65…2c8e`; its mode is still 644;
   `git -C … diff --numstat -- /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh` gives `63  6`; the
   status of rule 4 shows exactly one more line (` M scripts/verify_parity.sh`); `test ! -e` on `EV`.
5. THE ONE PRODUCTION RUN (the commission: "Run the repaired repository verifier once on the final production
   sources into a genuinely fresh evidence destination."). One command, alone, in the background, its output
   redirected by you into `A`:
   `EVIDENCE=/Users/liamwelsh/Claude/turmite-lean/docs/m2_verifier_repair_terminal_contact_evidence nice -n 19 sh /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh > <A>/production_run_output.txt 2>&1`
   (write `<A>` out in full). Note `date -u` before and after. Wait for the completion notice; no polling, no other
   command that compiles while it runs. IF IT DOES NOT END WITH `verify_parity: PASS`: do NOT run it again, do not
   touch `EV`; record the exit status and the last 40 lines and STOP.
6. After the run, read-only (a script of yours, `A/after_run_checks.py`, output kept): the exit status and the last
   line; the number of `Compiled …` lines (258 at the baseline) and of lines containing `warning` or `error`; `EV`
   holds exactly thirteen files, the thirteen outputs; EACH compared byte for byte (`cmp`, with both sha256) with
   its namesake in `REPO/docs/m2_plateau_terminal_sliding_evidence/` (the commission: "Compare all 13 baseline
   outputs byte for byte"); the terminal-sliding pair holds 36 signature blocks and 96 records, counted from the
   files, none beginning `'_private.`; the run's standard output compared with
   `REPO/docs/m2_plateau_terminal_sliding_evidence/verify_parity_output.txt` (say exactly where they differ, if they
   do); the status of rule 4 (expected: ` M scripts/verify_parity.sh`, `?? docs/m2_verifier_repair_terminal_contact_evidence/`,
   the record, the author's 17); nothing staged; `shasum -a 256 -c` of `B/tracked.sha256` (expected 6,953 OK and one
   FAILED, the verifier — which also shows that the regenerated `TheoremStatements.lean` files are unchanged); no
   process of yours left running (list only your own, by pid).
7. `A/verifier_diff_final.txt`: `diff -u` of `OPEN/verify_parity_baseline.sh` against the placed file, with its
   line counts. `A/regression_v2/README_regression.md` updated for the final scripts (cases, counts, times).

## Hand-back 2 (concise; I re-check everything myself)
First line `PHASE 2 COMPLETE: repaired verifier placed; one production run, PASS; thirteen outputs identical` or
`STOPPED: …`. Then: your review of my lines (counts; each finding in one line); the two suites on v2 (cases,
expectations met / not met; g14–g16; the v1-against-v2 comparison; PA with the records as printed; times); the
placement (time; sha256; numstat); the production run (start and end by `date -u`; duration; exit status; last
line; counts); the thirteen comparisons (identical / not, one line); the 36 and 96; the status; every failure,
rerun, breach and harness display with its clock reading — count your messages with more than one tool call and
your commands with a relative repository path before you write "none"; what you did not do. Do NOT place anything
else in the repository and do NOT start the paper question.
