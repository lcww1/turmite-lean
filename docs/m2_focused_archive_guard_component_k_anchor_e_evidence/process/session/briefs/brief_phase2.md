# Brief — M2: the focused driver's archive guard — Phase 2 (placement of the accepted version; the ONE production run; the five-file comparison)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) and the Phase 1b brief stay in force with the changes stated here. This brief is
`SP/gka_inputs_phase2/brief_gka_phase2.md` (read-only). The commission wins over every brief. Nothing here authorises
a push, a tag, an amend, `git add`, a commit, a change of any repository file other than the ONE named in step 2,
or any network use. Git stays READ-ONLY.

## 1. What stands after Phase 1b
- Phase 1b is accepted, and candidate v2 is THE ACCEPTED VERSION. I read the whole difference v1 -> v2 (the header
  comment; the G3b collection; the identity test in the walk; v1's R1 lookups and `reserved_failed` removed) against
  section 2 of the Phase 1b brief and found no departure. Your additions to K17 (N1 to N3, UP1, UP2, L1, L2, T1) and
  the reruns r5 -> r7, r6 -> r8 are accepted; so is your wording of the limits L1 to L10.
- My script audit of your Phase 1b record (38 tool calls) confirms your counts: no message with more than one tool
  call, no command without the leading `cd`, none with a second `cd`, no `lean` or `lake` command, no network
  command, no git mutation, no `rm`.
- My state check at 01:00:53 GMT: 18 entries, nothing staged, all three baseline lists unchanged.
- My own sample of v2 (54 cases: the 39 of my v1 sample and 15 new ones that I had not disclosed — archive names
  that are links, spelled through the link and directly in the target; a link to a link; dangling links; a link to
  the replica root; an unlistable and an unsearchable docs, both ACTUAL faults; a self-looping reserved name): all
  54 met my expectation on the scratch volume (case-insensitive); on a disposable case-sensitive image 52 met it,
  and the other two are the cases whose note already says that the case-sensitive outcome is the opposite one (a
  marker spelled TOOLCHAIN.TXT is another name there; a case variant of an archive as the leaf is a fresh sibling
  there). No finding.
- Your remark that a refusal names the entry of `docs/` and that such a name may be private is right and is taken
  into this brief: should the production run be REFUSED, its output is kept in `A/private/` only and you report
  the class and the status, not the text.

## 2. The accepted version
`A/guard/verify_plateau_slide_failure_candidate_v2.sh` — 475 lines, 31,527 bytes, sha256
`f593776f6af0877053b3d47bfbd3232c676047216df55d0ba6bf9d6d95deb39c`. It is FROZEN: from now on it is not edited. If anything in this phase suggests it should change: STOP and
hand back (the commission: "Run the repaired focused driver once on the final production sources").

## 3. Changes to the rules for this phase
- Rule 11: ONE existing repository file is replaced, once: `REPO/scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`
  receives the bytes of the accepted version (step 2). Nothing else in the repository is created, changed or
  deleted by you. (The run writes under `REPO/.lake/`, which git ignores; that is the driver's own doing.)
- Rule 9: Lean and Lake run ONLY inside the one production run of step 3, started ONCE, as
  `nice -n 19`, with the repository as working directory, as a BACKGROUND command whose own command line redirects
  the output into a file under `A/run/` and appends a line with the exit status and `date -u` when it ends. Between
  the launch and the harness's completion notice: NO Bash command at all. No other `lake`, `lean`, build, checker or
  verifier command in this phase — not before the run "to warm up", not after it "to double-check". If the run
  fails, you do NOT rerun it: you hand back with the output.
- The destination of the run: `SP/gka_run/focused_out` — it does not exist; its parent `SP/gka_run` is an ordinary
  empty scratch folder that I created (no directory from it up to `/` holds `toolchain.txt`; I checked). You pass
  it as the absolute path. You create nothing in `SP/gka_run` yourself.
- "Do all guard controls away from real archives.": you do NOT try a refusal of the placed script in the
  repository (no destination under `REPO/docs`, no repeated run, no child of the finished run). The controls of
  record are those of Phase 1b, made with the same bytes.

## 4. Steps
1. Preflight, read-only: `date -u`; HEAD and branch; status (into `A/private/`; expected 18 entries), nothing
   staged; the accepted version's sha256; `SP/gka_run` exists and is empty; `SP/gka_run/focused_out` does not
   exist; `lean-toolchain` reads `leanprover/lean4:v4.34.1`; `command -v python3` and `python3 -I --version` as
   the driver will find it (3.10 or newer is needed by the guard).
2. Placement, by ONE Python command of yours: read the accepted version's bytes, check their sha256, write them to
   `REPO/scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` (the file's mode stays 644), read the file
   back and compare. Then, read-only: `git -C ... diff --stat` (exactly one file), `git -C ... diff --numstat`
   for it, the status (expected 19 entries: the 18 and ` M scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`),
   nothing staged. Save `git -C ... diff -- <the file by its absolute path>` as `A/run/guard_change.diff` (this is
   the commission's "guard diff").
3. THE ONE RUN (background; rule 9):
   `cd /Users/liamwelsh/Claude/turmite-lean && { date -u > A/run/start.txt; EVIDENCE=SP/gka_run/focused_out nice -n 19 sh /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_slide_failure/verify_plateau_slide_failure.sh > A/run/focused_run_output.txt 2>&1; echo "exit $? $(date -u)" > A/run/end.txt; }`
   with `A` and `SP` written out as absolute paths. Require exit 0 and the last line
   `verify_plateau_slide_failure: PASS`. (Should the guard REFUSE the destination, status 2: copy the captured
   output into `A/private/`, replace `A/run/focused_run_output.txt`'s role in your hand-back by the class and the
   status, and STOP.)
4. After the notice, read-only: the destination holds exactly five files (names, sizes, sha256); compare each byte
   for byte (`cmp` and sha256) with its namesake in `OPEN/base_focused/` — the five outputs of the run of record at
   `b6363a65`; count the signatures in the statements file and the rows of the declarations table (the
   commission: "Record the three signatures, 18 audited declarations and comparison results."); compare the
   captured output with `OPEN/base_focused_verify_output.txt` and report every differing line (identity is not
   required there; say what differs and why).
5. Copy the five files of the destination, the captured output and `start.txt`/`end.txt` into
   `A/run/packaged/` (new; plain copies, compared after copying). They are packaged into the milestone's evidence
   in a later phase ("Package those five checked files with this milestone's new evidence after the run.");
   nothing goes under `REPO/docs` now.
6. State check, read-only: status (19 entries as in step 2), `diff --stat` (the one file), nothing staged;
   `shasum -a 256 -c` of `B/tracked.sha256` with the repository as working directory (output into `A/private/`;
   expected: every line OK except the one replaced script — report both counts and the name of every line that is
   not OK); `shasum -a 256 -c` of `B/archives_tracked.sha256` (every line OK) and of `B/untracked.sha256` (output
   into `A/private/` only; counts); the five files of `REPO/docs/m2_plateau_mask_arcs_slide_failure_evidence/focused/`
   are NOT opened by you (the comparison base is `OPEN/base_focused/`, blobs of the base commit).

## STOP conditions
Rule 12 (a harness refusal). The preflight differs from what this brief expects. The placed file differs from the
accepted version. The run does not end with exit 0 and PASS (no rerun). A file of the destination differs from its
namesake.

## Hand-back 2 (final message; concise)
First line `PHASE 2 COMPLETE: accepted version placed; one run, PASS; five outputs byte-identical; nothing staged`
or `STOPPED: ...`. Then: the preflight; the placement (sha256 before and after, `diff --numstat`); the run (start,
end, duration, exit status, last line, lines of output, which `python3` and which `lake` it used); the five files
with size, sha256 and the result of each comparison; the two counts; the differences of the captured output; the
state check with every count; every failure, breach and harness display with its clock reading — count your
messages with more than one tool call, your commands with a relative repository path and your commands with a
second `cd` before you write "none"; whether your context was compacted; what you did NOT do.
