# Brief — M2: independent kernel inventory and the case-mode fallback (branch `lean/m2-independent-inventory-case-mode-fallback-2026-11-29`): Phase 1 (both repairs in scratch, with every control)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_iif.txt` (43 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of a
research Lean source, definition or theorem statement, a change of the default branch, or any network use.

The commission repairs two defects of the verifier as committed at `ccf81af0` (the previous milestone, orchestrated
by this same session; both go back to specifications of MINE): (a) the terminal-sliding evidence check has no
independent source for what the kernel environment requires, so internally consistent changes of the two evidence
files pass (sections 2 and 3); (b) the guard's fallback reads a FAILED lookup as an absent entry (section 4). THIS
PHASE: you implement both repairs ENTIRELY IN SCRATCH and prove them with every control the commission asks for. You
place nothing in the repository and you do not run the verifier on the production sources: that happens in Phase 2,
after I have read your diffs and decided on your findings. Later phases: the placement and THE ONE production run
(Phase 2, with your report and reproduction note); the readings of the texts; the placement of the evidence; the one
commit, yours to make on my go-ahead. Your log lines written after a placement snapshot go into my hand-back to the
author, not into the commit.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (HEAD `ccf81af043c113bb6f9881f75bd38122aead6e2c`, the commission's
  starting point; parent `06fc1f001bd232dd2ffccab1822e9a680baa9cd0`; `lean-toolchain` `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad`
- `A` = `SP/iif` (YOUR scratch; it does not exist yet: create it). `OPEN` = `SP/iif_inputs_open` (read-only: this
  brief; `commission_iif.txt`, 43 lines, sha256 `6dd5588e3bd428eb40d55f2ff53fe1462197b48f21d12304d0a3878ce7e2bf48`;
  `verify_parity_ccf81af0.sh`, the verifier as committed at HEAD, 579 lines, sha256
  `11a31169c071babbbefc48ac6b5ac2e8b9ad7bfec20c3feb4f63759c566c658c`; `KernelAudit_ccf81af0.lean`, the
  terminal-sliding inventory script as committed at HEAD, 56 lines, sha256
  `01647aadc01425b3b6ccad6e2c4548a268613737a2dd210e29f20b54073be5a7`; `lean_files_no_replay.txt`, the 328 tracked Lean
  files under `TurmiteLean/` outside the six closed modules; `session_checks/` with my baseline and my state check at
  the launch). "The parent" below means the two committed files.
- `B` = `SP/baseline_iif` (read-only hash lists taken before any work: `tracked.sha256` 7,682 files,
  `archives_tracked.sha256` 7,001 files of 107 directories under `docs`, `untracked.sha256` 1,514 files).
- `OLD` = `REPO/docs/m2_kernel_identities_empty_directory_guard_evidence` (the previous milestone's evidence;
  read-only; see rule 8).
- Your shell starts in a folder that the desktop app made under `/Users/liamwelsh/Claude/Turmites/`. Write nothing
  there and read nothing there.

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other `cd` anywhere in a command line,
   not in a subshell, not as a no-op. Absolute paths everywhere (Read, Write and Edit included; git pathspecs too).
   A script of yours may give a child process another working directory ONLY when that directory is one of your
   replicas, your isolated copies or your mounted test volumes under `A`; never any other. In zsh never name a
   shell variable `path` (it is tied to PATH).
2. ONE tool call per message. Never two — not for Edits of your own scratch file either. Count before you send.
3. `python3 -I` only for your own scripts. They may read, compare, hash, count, search and write under `A`, and start
   the processes this brief names (the verifier under test inside a replica or an isolated copy; `lean` and `lake`
   under rule 9; `cp`, `diff`, `cmp`; `hdiutil` and `diskutil info` for the guard controls; read-only
   `git -C REPO ...`).
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean ...`, written out in full, no option before `-C`. In this
   phase git is READ-ONLY: status always as
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks status --porcelain`; otherwise only diff, log,
   ls-files, rev-parse, cat-file, show. No add, commit, stash, switch, checkout, restore, reset, clean, worktree,
   branch change, config. Never an e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare `--format=fuller`. Your
   replicas and copies contain NO `.git`.
5. NO NETWORK: no ssh, scp, curl, wget, git fetch/pull/push/clone, no package install, no toolchain download.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write. Nothing under `~/.claude` or `~/.codex` is read, listed or written; nothing under the harness's
   `tasks/` or `tool-results/` folders is opened.
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them; never a wildcard or a directory in a content command
   over `TurmiteLean/` or `TurmiteLean/Parity` (name files one by one, from `OPEN/lean_files_no_replay.txt`).
   Copying their bytes into an isolated copy by a script that displays nothing, and hashing them, is not a display.
8. In `REPO` you read, in this phase: `AGENTS.md` (in full, step 1); the files under `scripts/`; the four modules
   under `TurmiteLean/Highways/PlateauTerminalSliding/` as far as the fixtures need;
   `docs/m2_independent_inventory_case_mode_fallback_instruction_verbatim.md`;
   `docs/m2_kernel_identities_empty_directory_guard_report.md` (the previous report: its section 5 names the two
   limits that this milestone closes, S-2 and S-3, and S-10); and in `OLD`: `regression/` (all of it — the control
   scripts `kie_audit_r2.py`, `kie_guard_r2.py`, `kie_guard_summary_r2.py`, `kie_records_concerned_r2.py`, their
   logs, states and results, `README_regression.md`: the commission: "Use the existing isolated fixture and controls
   ... as read-only inputs" — ADAPT COPIES of them under `A`, do not start anew), the fourteen verifier outputs,
   `verify_parity_output.txt`, `verifier_diff.txt`, `kernelaudit_diff.txt`, `after_run_checks.py`, `README.md`.
   Nothing else under `docs/`: no listing or search of other folders. The four `docs/*.txt` files that
   `scripts/verify_preserved_milestones.py` reads may be COPIED into an isolated copy, not displayed. Outside `REPO`
   you may READ (never write): Lean's own source files under the prefix that `lean --print-prefix` prints (run it
   inside an isolated copy), and the SDK header `sys/unistd.h`.
9. Lean and Lake run ONLY inside your isolated copies in this phase, one process at a time, ALWAYS `nice -n 19 ...`;
   never a second build or verifier run while one runs. A FULL verifier run takes about 3.5 minutes here, and the
   harness moves a foreground command to the background after 180 s. So every run that may take longer than about
   two minutes is started with the Bash tool's BACKGROUND option, its output redirected by the command itself into
   a file under `A`, with a line holding the exit status and `date -u` written by the same command line when it
   ends. Between such a launch and the harness's completion notice: NO Bash command at all (no look at the output
   file, no `sleep`, no second process, no `echo`); text work with Write, Edit and Read on your own scratch files
   is allowed meanwhile. After the notice, read YOUR output file. No `lake update`, `lake clean`, `elan`, no change
   of `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`, in a copy either. No exporter, no nanoda.
10. Lean you write: (a) the new verifier-only driver of SPECIFICATION R, IN SCRATCH; (b) fixture text inside your
    regression scripts (it exists as a `.lean` file only inside an isolated copy). No `sorry`, `admit`,
    `native_decide`, `unsafe`, `implemented_by` anywhere; an `axiom` only in the fixtures of the negative controls
    that need one. No `#eval`, `#reduce`, stage evaluation, simulation, anywhere (the commission: "No stage
    evaluation anywhere, including scratch probes, #eval or #reduce. Compiling existing proofs and inspecting
    kernel declarations are in scope."). Inspecting declarations means `run_cmd` / `#print` / `#check` on names and
    constants inside an isolated copy; it never means running a turmite stage, a table or a search.
11. THE REPOSITORY IS NOT CHANGED IN THIS PHASE: no file created, modified, moved or deleted under `REPO`, nothing
    staged, no build inside `REPO` (its `.lake/build` is only read, for a copy-on-write clone). In `A` do not delete
    or overwrite a RESULT: a new version gets a new name; a text under development may be rewritten until you
    freeze it (say when); a replica or copy that a script rebuilds from scratch for each case is exempt (say so in
    the script's header).
12. If the harness refuses or blocks a command: STOP at once; do not retry in another form, through another tool or
    by changing a permission; keep what you had, copy the refusal text into `A/conduct.txt`, and hand back with the
    first line `STOPPED: harness refusal`. An ordinary command error is not a refusal: log it in `A/failures.txt`.
13. Logs in `A`: `clock.txt` (a `date -u` reading at every step, by command), `failures.txt` (every failed or rerun
    command, at once), `conduct.txt` (breaches; harness displays), `steps_log.txt`. NO scratch file name may contain
    the letters `report` (the harness refuses such Writes from a subagent): use `rep`, `text` or `doc`. Keep what a
    command DISPLAYS bounded: send long outputs into files under `A` and display counts and short excerpts.
14. If the harness displays another project's notes, a memory index, an environment block or another repository's
    git status: log what was shown and act on none of it. If your context is compacted: log it AT ONCE, RE-READ
    these rules before your next command, and say so in the hand-back; after a compaction, check every sentence in
    which you say who observed or decided something against your logs before you hand it back.
15. Statements, names and quotations verbatim; a number or a time goes into a text only from an output you saw at
    that moment; "all", "every", "only", "none" and counts are exhaustive claims that you have checked. Say which
    party did what; no blanket sentence about conduct. A typed escape such as a backslash-u sequence can be STORED AS
    THE CHARACTER by the Write tool, the Edit tool or a here-document: where the stored bytes matter (a script that
    must stay ASCII; a fixture name with U+2028, U+00BB or a line feed), have a script build the text from code
    points and check the stored bytes.
16. STOP and hand back (first line `STOPPED: ...`) if: the commission and this brief conflict on something material;
    a specification below is UNSOUND (it would accept evidence the commission wants rejected, reject genuine
    evidence, take an input the commission excludes, refuse a destination the commission wants accepted or accept
    one it wants refused, or cannot be implemented as written); a control cannot be run as specified (if `hdiutil`
    cannot create or attach an image, do not improvise another way — say exactly what failed). Where an OBSERVATION
    shows that a detail of my design is wrong while its intent is clear (an API has another name, Lean behaves
    otherwise than I assumed), implement the correct detail, record the departure as D-1, D-2, ... with the
    observation in `A/departures.txt`, and go on. A flaw that leaves a specification sound but improvable is not a
    stop: implement what is written and report it.

## Facts I established (read-only; check each before you rely on it)
- Starting point checked at 14:27:07 GMT on 2026-11-29: HEAD, parent and toolchain as above; 0 staged; no modified
  tracked file; 17 status entries, all untracked and all the author's; 7,682 tracked paths; 1,514 untracked files.
  Branch created 14:27:27 GMT. The record
  `docs/m2_independent_inventory_case_mode_fallback_instruction_verbatim.md` (50 lines; its last 43 are the
  commission) was placed by me; it is the only change in the tree (18 status entries now). My preservation figures
  are in `OPEN/session_checks/`.
- `scripts/verify_parity.sh` at HEAD (579 lines). Usage comments: lines 20–119 (the name-equivalence paragraph ends
  at line 87; the terminal-sliding stage and its identity stream: lines 108–118; line 119 reads "Nothing outside
  turmite-lean is read or written."). Guard: the Python here-document of lines 129–278 (`historical`, 80 names, from
  line 141; exact-spelling refusal from 181; ancestor rule R1–R3 from 194; the "already exists" check 209; the
  name-equivalence comment 211–226; `entry` 229–234 — it returns `None` for EVERY `OSError` of `os.lstat`;
  `docs_case_mode` 235–253 — its fallback line reads
  `if probe != name and entry(name) is not None: return 'insensitive' if entry(probe) == entry(name) else 'sensitive'`;
  the loop 254–276). `mkdir -p` is line 281. The terminal-sliding stage: lines 327–334 (the generator 332, the
  inventory 333 with `TURMITE_LEAN_KERNEL_IDENTITIES`, the statements 334). The final Python block: lines 335–576;
  the terminal-sliding source scan 457–465 (for every `*.lean` of the stage's module folder and of
  `scripts/plateau_terminal_sliding/` EXCEPT `KernelAudit.lean` it forbids the WORDS `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, and for all of them the strings `#eval`, `#reduce` — a new `.lean`
  file in that folder is scanned too); the consumer's comment 466–481, V1–V6 at 482–562, the printed lines 563–575;
  then `verify_preserved_milestones.py`, `lake build`, `verify_parity: PASS` (577–579).
- `scripts/plateau_terminal_sliding/KernelAudit.lean` at HEAD (56 lines): the helpers `kernelIdentityHex`,
  `kernelIdentityComponents`, `kernelIdentity` (lines 7–17); one `run_cmd` (from line 30): selection by defining
  module (prefix `TurmiteLean.Highways.PlateauTerminalSliding`), the order `a.toString < b.toString` with `Name.lt`
  between names that print alike, `throwError "Unproved project declaration: {name}"` for an axiom-level constant,
  `collectAxioms`, the dependencies sorted by `Name.lt`, the text built once and logged, the record line, the three
  totals, the stream written when `TURMITE_LEAN_KERNEL_IDENTITIES` is set.
- The previous milestone's results (its report and `OLD`): production N = 96 (36 identities of four components, 60
  of five), trailer `end 96 232 11663`; the fixture run N = 112 with three pairs of names that print alike and
  `reviewDigits` with a numeric 7 and with the string "7"; a full verifier run 201–215 s; the guard controls about
  one minute per image; the host `python3` is 3.13.12 and has no `PC_CASE_SENSITIVE` key (the guard passes 11);
  `hdiutil create -size 64m -fs "Case-sensitive APFS"` / `-fs "APFS"`, attach `-nobrowse`, detach worked without
  privileges.

## SPECIFICATION R — the independent reference inventory (the commission's sections 2 and 3). The design is mine
## and UNPROVEN: step 2 is your adversarial check of it against the commission and against what Lean really does.
What stays, untouched: the producer `KernelAudit.lean` and its two outputs (for the production sources the
fourteen outputs must stay BYTE-IDENTICAL to those in `OLD`); V1–V6 of the final block ("the existing framing,
duplicate and corruption checks"); the 28 targets; the allowlist; the abort on a target-module axiom; the other
five stages.
 (R1) A NEW, VERIFIER-ONLY LEAN DRIVER, `scripts/plateau_terminal_sliding/KernelReference.lean` (suggested name). It
      imports the same built modules as the producer (`TurmiteLean.Highways.PlateauTerminalSliding.Terminal`, `Lean`)
      and, in ITS OWN process and traversal, enumerates the current environment afresh: every constant whose
      defining module lies under `TurmiteLean.Highways.PlateauTerminalSliding`, private and generated ones included;
      an axiom-level constant among them aborts (as in the producer); `collectAxioms` for each; the established
      order (by `Name.toString`, `Name.lt` between different names that print alike); for each constant the record
      it REQUIRES: the structural identity of the declaration, the identities of its dependencies (sorted by
      `Name.lt`), and the exact human-readable text, in the existing conventions (`<k>/s:<hex>/n:<decimal>`; `0` for
      the anonymous name; the two status forms). From these it builds, IN MEMORY, the identity stream that this
      environment requires (header with the live count N, the N record lines, the trailer with the true totals)
      and the transcript that it requires (each text followed by one LF). Nothing of this comes from the two files
      under test, from the producer's collected records, from an archived manifest or from a fixed count ("The
      expected count comes from the live environment").
 (R2) THE COMPARISON, in the same driver, after the required records exist: it reads the two delivered files AS
      BYTES — their paths come from two environment variables that the verifier sets (suggested:
      `TURMITE_LEAN_REFERENCE_STREAM`, `TURMITE_LEAN_REFERENCE_TRANSCRIPT`) — and compares them with the required
      stream and the required transcript, byte for byte ("Compare the complete ordered records, including exact
      structural Lean.Name identities, each declaration's dependency identities, and the exact human-readable text
      ... Check the delivered transcript bytes as well as the identity stream"). Equal: it prints ONE line on
      standard output that states the live count, for example
      `Independent kernel inventory: 96 plateau terminal-sliding declarations; the delivered identity stream and transcript are the ones this environment requires.`
      and ends with status 0. Not equal, a variable missing, a file unreadable: it ends NON-ZERO ("Failure to obtain
      or compare the reference must fail verification") with a diagnostic under the label V7 that identifies the
      FIRST discrepancy: the delivered and the required count; the position i of the first record that differs;
      WHICH part differs there (the declaration identity, the dependency identities, the text, the index or the
      framing) with the delivered and the required value, the required record's display text included; a record
      of the environment that the delivered stream lacks, or one that it has in excess, named as such; for the
      transcript the first differing byte offset and the record that the required transcript has there. The
      diagnostic is for a reader: decode what can be decoded, and never fail to report because the delivered file
      is malformed (a delivered stream that is not UTF-8 or not framed is itself a discrepancy to name).
      This is the IN-MEMORY form that the commission allows ("A fresh private temporary channel or an in-memory
      comparison is sufficient"): no reference file is written anywhere, so line 119 of the verifier stays true and
      nothing new enters the evidence folder. If you find that a private temporary channel with the comparison in
      the Python block is better, say so with reasons — a finding for me, not a departure to implement.
 (R3) THE VERIFIER runs the driver on its normal path, before PASS: one new line in the terminal-sliding stage,
      after the two files exist (after line 333; its standard output goes to the console, not into an evidence
      file), with `set -e` ending the run on a non-zero status. The usage comments (lines 108–118) say what the
      driver is and what it compares; the final block's V1–V6 are not edited. The source scan of lines 457–465 will
      scan the new file: it must pass it AS IT IS (so the driver's text, comments included, avoids the forbidden
      words — "axiom" as a word among them; `collectAxioms`, `axiomInfo` and "axioms" are not that word) — or, if
      you find that impossible, propose the smallest change of the scan as a finding.
 (R4) NO SHARED STATE WITH THE PRODUCER: the driver is a separate file with its own copy of the three helpers; it
      does not import, read or run `KernelAudit.lean`. (Two implementations of one rendering can share a fault; the
      commission asks for independence of INPUTS. Say in your check what this does and does not establish.)
 Keep the diff narrow: one new file; in the verifier one stage line and the comment lines that must say what is
 now done; nothing else.

## SPECIFICATION F — three-valued lookups in the guard (the commission's section 4)
Unchanged in outcome and message: everything of the guard before line 227; E1 (the capability query); E3 and both
refusal texts, byte for byte; exit status 2; every check before `mkdir`, tools and writes; ONLY read-only queries.
 (F1) `entry(name)` distinguishes three results of `os.lstat(docs/<name>)`: FOUND (with device and inode); ABSENT,
      a definite missing entry (`FileNotFoundError`, errno ENOENT, and nothing else); FAILED (every other
      `OSError`: EIO, EACCES, ...), with its errno kept.
 (F2) THE FALLBACK of `docs_case_mode()` (used only when E1 does not establish the mode): if `docs/` cannot be
      listed: UNKNOWN. Otherwise take, as now, the first sorted entry whose name holds an ASCII letter (none:
      UNKNOWN) and look up (i) the entry itself, (ii) its case-swapped spelling, (iii) the entry itself again.
      UNKNOWN if (i) or (iii) is not FOUND or they differ in device or inode ("the original entry disappears during
      the comparison"), or if (ii) is FAILED ("either lookup fails with EIO or EACCES"). Otherwise: (ii) FOUND with
      the entry's own device and inode: case-INSENSITIVE; (ii) ABSENT, or FOUND with another device or inode:
      case-SENSITIVE. The one probed entry decides or leaves the mode unknown: no second entry is tried.
 (F3) THE LOOP over the reserved names ("Carry that result through the guard"): for `F` and a reserved `N` spelled
      differently, with their two lookups: both FOUND: the same entry exactly when device and inode agree (as now);
      one FOUND and the other ABSENT: different (as now); both ABSENT: the case mode decides (E1, F2, E3); EITHER
      lookup FAILED: the file system gave no answer for this pair, so it is treated as UNKNOWN is treated — `F` is
      refused exactly when it agrees with `N` after NFD and casefold, with the unknown-mode refusal text — while an
      unrelated fresh destination stays accepted.
 The header comment (lines 70–87) and the comment at the code (211–226) are restated to say F1–F3 exactly. What
 this specification does NOT touch, and what your check should weigh as a limit to report (not to repair): the
 earlier predicates of the guard (`os.path.lexists`, `os.path.isdir`, `os.path.samefile`, `os.path.realpath`) still
 read a failing lookup as "not there".

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (expected: the author's 17 entries and
   the record: 18 lines); nothing staged; `shasum -a 256` of the five files of `OPEN` named above; `cmp` of the two
   parent copies with the repository's files; create `A`.
1. Read: the commission in full; `AGENTS.md` in full; the verifier's guard block and final block; the producer;
   the previous report's sections 1, 2 and 5; `OLD/regression/README_regression.md` and the two control scripts.
2. `A/spec_check.txt`, BEFORE you implement: for each sentence of the commission's sections 2, 3 and 4, which
   clause of R or F answers it, or that none does; then your findings on the two specifications, each classed
   UNSOUND (rule 16: stop) or IMPROVABLE, each with the observation or reasoning behind it. Weigh in particular:
   the in-memory comparison against a private temporary channel (R2); what independence R4 gives; whether the
   driver can meet the scan (R3); the double lookup of F2; the reach of F3; the limit named under F.
3. THE REPAIRED FILES, in scratch, by a script (`A/make_repaired_v1.py`; exact replacements, each occurring once):
   `A/verify_parity_repaired_v1.sh` from `OPEN/verify_parity_ccf81af0.sh`, and the new driver
   `A/KernelReference_v1.lean`. Keep `A/verifier_diff_v1.txt` (`diff -u`, labels `parent/...` and `repaired/...`);
   `sh -n`; both Python here-documents compile; the here-documents stay ASCII; the driver passes the scan's two
   patterns (check by script). The producer is NOT changed: say so with a `cmp`.
4. THE CONTROLS FOR R, in an isolated copy built as `OLD/regression/kie_audit_r2.py` builds it (adapt a copy:
   `A/iif_audit.py`; the same fixtures: the names with a line feed, U+2028 and the raw guillemet, the three pairs
   that print alike, numeric against string components, the ordinary private theorem, the generated auxiliaries,
   `PaperReview.ordinaryName`, the foreign declaration; the same states). Record for each control whether it
   exercised the ENTRY POINT (a full run of `scripts/verify_parity.sh` in the copy) or the PRODUCTION COMPARISON
   DIRECTLY (the driver, as the verifier's new line calls it, on a named pair of files, with the copy's kernel
   environment fixed). Controls:
   a. Stage level, production sources: the producer's two files byte-identical to `OLD`'s; the driver passes on
      them and prints 96. Stage level, the good fixture state: the driver passes on the fixture pair and prints its
      count (112 if the fixtures are the previous ones; "Report the fixture count separately").
   b. THE PARENT'S ACCEPTANCE ("Demonstrate the parent's acceptance of the reviewed one-byte change and its
      acceptance of a coordinated omission"): the parent's final block (lines 335–576 of the parent, extracted byte
      for byte) run on labelled copies M1 and M2 below: exit 0.
   c. THE REPAIR'S REJECTIONS at the production comparison, each on a labelled copy of genuine evidence that is
      INTERNALLY CONSISTENT (say for each whether the repaired final block V1–V6 accepts it — it should), each with
      the driver's exit status and its diagnostic, and with the record concerned decoded:
      M1 one byte of a non-required auxiliary's encoded declaration identity changed to a different, well-formed,
         unused identity; count, dependencies and transcript kept;
      M2 a non-required record omitted from both files, indices and totals corrected, all 28 targets retained;
      M3 the display name changed in both files with the real identity retained; and, separately, M4 a different
         allowlisted dependency substituted with the printed status made to agree (both files);
      M5 in the fixture state: the identity fields of two declarations with the same display spelling exchanged
         (the set of identities and the count unchanged);
      M6 the genuine 96-declaration production pair presented to the fixture environment, and M7 the genuine
         fixture pair presented to the production environment ("Both genuine pairs must pass against their own
         environments": control a).
      Add what your check of R suggests (a truncated stream, a transcript changed alone, a missing variable, an
      unreadable file): the driver must end non-zero with a diagnostic for each.
   d. The earlier damaged-evidence suite (the 42 labelled copies) through the repaired final block: the same 42
      rejections with the same reasons as in `OLD` (V1–V6 are unchanged; show it by comparing the results).
   e. ENTRY POINT, one full run each, background (rule 9): R-all (the good fixture: PASS, the driver's line in the
      output with the fixture count); X-forbidden (V3), X-axiom (the abort), X-missing (V4), as in `OLD`; and
      X-producer, new: a state whose `KernelAudit.lean` is a LABELLED FAULTY producer that leaves one non-required
      record out of both files consistently — the run must end non-zero at the driver, with the V7 diagnostic on
      the console and no PASS. (That is the entry point rejecting through the new check; say if you can show it
      better.)
5. THE CONTROLS FOR F, on ONE new disposable APFS image per case mode (adapt a copy of `OLD/regression/
   kie_guard_r2.py`: `A/iif_guard.py`; parent = `ccf81af0`, repaired = v1; every case from a freshly rebuilt replica;
   the independent mode check and the listing of `docs/` before every run; a refusal = exit 2, an empty standard
   output, standard error ending "Nothing was built or written.", an empty shim log, the replica's whole tree
   unchanged; an acceptance = the `lake build` shim's exit status, the shim log exactly `lean --version`,
   `lake --version`, `lake build`, the created entries exactly the destination's chain holding `toolchain.txt`):
   a. Every group of the previous controls again (E-empty, E-digit, the lifecycles, preserved handling, the 258
      populated cases with all 80 reservations as root and child, the simulated E-fallback, the lettered control):
      expected: the SAME outcome and standard error in parent and repaired for every one of them.
   b. NEW, SIMULATED (label every one so): a `python3` shim first on PATH that makes the native query unavailable
      and injects a fault into `os.lstat` for a named spelling, the guard program otherwise unchanged. With one
      lettered entry in `docs/` and the reservation absent, for the destinations "upper-case spelling of a reserved
      name" and "unrelated fresh sibling":
      EIO on the swapped lookup after a successful original lookup — show the PARENT's misclassification (it reads
      the failure as case-sensitive and accepts the upper-case spelling; on the case-insensitive image that is the
      wrong mode) and the REPAIR (refusal with the unknown-mode reason; the unrelated sibling accepted);
      EACCES likewise; a failure on the ORIGINAL lookup; the original entry gone at the second look (if F2 stands
      as written); a listing failure; a genuine ENOENT on the swapped spelling (no lookup fault injected: the
      case-sensitive image decides "sensitive"); a successful same-entry lookup (the case-insensitive image decides
      "insensitive"); and, for F3, EIO on the lookup of `docs/F` itself and on the lookup of a fold-equal `docs/N`.
   Summary table: `A/guard_summary_v1.txt`.
6. State check and hand-back: `date -u`; HEAD; the status of rule 4 (18 lines); nothing staged;
   `shasum -a 256 -c` of `B/tracked.sha256` run with `REPO` as the working directory (expected: 7,682 OK); no
   process of yours left; no image attached.

## Hand-back 1 (concise; I re-check everything myself)
First line `PHASE 1 COMPLETE: both repairs in scratch; nothing placed` or `STOPPED: ...`. Then: the two files
(sha256, lines, the diff's size); your findings on R and F (each in one line with its class) and your departures;
the controls for R (per control: entry point or direct; exit status; the diagnostic's first line; counts 96 and the
fixture count); the controls for F (per mode: runs, expectations met and not met; the table of step 5b); what
differs between parent and repaired; every failure, rerun, breach and harness display with its clock reading —
count your messages with more than one tool call, your commands with a relative repository path, your commands with
a second `cd` and your Bash commands between a background launch and its notice before you write "none"; what you
did not do.
