# Brief — M2: F2 and F3 in Lean — Phase 2c (one further change to the module scan)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16), the Phase 2 brief and the Phase 2b brief stay in force with the change stated here. This brief is
`SP/psf_inputs_phase2c/brief_psf_phase2c.md` (read-only). The commission wins over every brief. Nothing here
authorises a push, a tag, an amend, a change of a tracked file, a run of `scripts/verify_parity.sh`, a file under
`docs/`, staging, a commit, or any network use.

## 1. What I did with your Phase 2b hand-back
- My script audit of your record (42 tool calls from my send stamp, your Read of the brief included) confirms your
  counts: two messages with two tool calls (the two Reads at 20:33:09; the two Edits of the shell script at
  20:38:43), one error-flagged result (the Edit at 20:36:31), no command without the leading `cd`, none with a
  second `cd`, no relative repository path, no git mutation, no network command, no Read of a closed module. My
  state check: 20 entries, nothing staged, all baseline files unchanged; the five driver files have the digests you
  gave; the five outputs of development run 2 are byte-identical to run 1's (my own `cmp`).
- I read the diff of `check_outputs.py` in full: E1 to E5 are made as specified, and your five interpretations are
  accepted.
- The second version of my own sample, written before I saw your result (27 cases, the 16 of the first version with
  what the tightened rules should do and 11 further ones): 27 of 27 as wanted.

## 2. The one change (E6), and why
A fault of my specification again, found on reading the result: the module scan forbids `run_cmd`, `#eval` and
`#reduce`, but not the sibling commands that also run code while a module is elaborated. The source test of my own
nanoda driver (step 1; modelled on the reviewed audit's) lists `#eval`, `#reduce`, `#compile`, `run_cmd`,
`initialize` and `builtin_initialize`; the scan's
whole-word test for `initialize` does not see `builtin_initialize`, and `#compile`, `run_elab` and `run_meta` are on
no list.

- **E6.** For a file given as a module, the token test on the whole text (comments included) additionally forbids
  `#compile`, `run_elab`, `run_meta` and `builtin_initialize` (plain substrings, like `run_cmd`). Nothing else in
  the code changes. In the docstring: add the four to the list, and add this sentence where the scan is described:
  "The scan is a lexical test against these lists, not a Lean parser: a command that is on none of them is not
  recognised by it. A constant declared by such a command would still be audited by defining module and would have
  to fit W9's shapes."
- `KernelAudit.lean`, `TheoremStatements.lean`, `expected_theorem_statements.txt` and
  `verify_plateau_slide_failure.sh` (sha256 `ff12019903c3978b43c563b3f50eafd6a8d60083483ddc4ecebdb6ca74563784`) stay
  byte-identical; so do the two modules. If a genuine module trips the new tokens: STOP and report the line.

### Steps
0. Preflight, read-only: `date -u`; the digest of this brief (given in my message); HEAD, branch, unfiltered status
   (20 entries); the digests of the two modules and of the five driver files as you handed them back
   (`check_outputs.py` `bd0a4ae2a2bdbb3d8962ff8c0aa6d64d9e89e6f8c3a7cc93eff8c0f08d9884d6`). Keep a copy of
   `check_outputs.py` as handed back in `A/phase2b_versions/` before you edit.
1. Make E6 (read the file before the first Edit). Save the diff against the kept copy in
   `A/p2c_diff_check_outputs.txt`.
2. ONE development run into `A/dev_evidence_3` (as before: absolute paths, `nice -n 19`, output to
   `A/dev_run_3.txt`, exit status and `date -u` appended). It must end `verify_plateau_slide_failure: PASS`; its five
   outputs must be byte-identical to those of `A/dev_evidence_1` (`cmp`, per file).
3. Controls in a NEW folder `A/controls_3/`: every control of the second round (C1 to C34, the shell controls
   against a destination of their own) against the changed checker, and one new one:
   - C35 scan, four scratch copies of `MaskArcs.lean`, each with one inserted line before its last `#print` line:
     `run_elab pure ()`; `run_meta pure ()`; `builtin_initialize pure ()`; `#compile extra` — each must fail.
   Record exit status and first diagnostic line; name every control whose outcome class or label differs from the
   second round (none is expected).
4. State check, read-only, as before: 20 status entries; `diff --stat` empty; nothing staged; `shasum -a 256 -c` of
   `B/tracked.sha256` (count OK lines); the module digests; a listing of `scripts/plateau_slide_failure/` (five
   files) with lines, bytes, modes and sha256.

ONE tool call per message — you broke this rule twice in each of two phases; before every send, count the tool calls
in the message you are about to send.

## Hand-back 2c (final message; short)
First line `PHASE 2C COMPLETE: scan tokens extended; all controls run; nothing under docs; nothing staged` or
`STOPPED: ...`. Then: the five files (lines, bytes, sha256; which changed); the diff in full (it is short); the
development run (times, exit, last line, the five `cmp` results); the controls (how many, how many as required, every
control that differs from the second round, C35's four results); the state check; every failure, rerun, breach and
harness display with its clock reading, with your three counts; whether your context was compacted; what you did NOT
do.
