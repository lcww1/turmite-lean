# Brief — M2: nested archive symlinks and corrections to the K and anchor E paper (branch `lean/m2-nested-archive-symlinks-k-anchor-e-corrections-2026-12-02`): Phase 1 (the guard repair as a CANDIDATE with its controls; nothing placed in the repository)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_nsc.txt` (39 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of a
Lean source, definition or theorem statement, a change of `scripts/verify_parity.sh` or of any file other than the
one named in H0, a change of the default branch, or any network use.

The milestone has two parts, in this order: the repair of the focused driver's guard with its acceptance evidence,
then a source-cited correction note to the previous milestone's paper report. This phase is the first half of part
1. The correction note comes in a later phase with its own brief: do NOT start it, and do not read the mathematical
part of the previous report or any Lean source now.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `c03ea00f83c2d42f44735a39f07b6981ace8e0c4`, its one parent `b6363a65edbba1b33ecfabc65a33be55ebb675a9`;
  `lean-toolchain` is `leanprover/lean4:v4.34.1`). IN THIS PHASE YOU WRITE NOTHING UNDER `REPO`.
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad`
- `A` = `SP/nsc` (YOUR scratch; it does not exist yet: create it). `OPEN` = `SP/nsc_inputs_open` (read-only: this
  brief; `commission_nsc.txt`, the author's 39 lines extracted by script from the session record, sha256
  `2aa92ae95cbca7b0f66a8240b2c19a37eb823d0fe260604e07ded4487078963c`; and byte copies of blobs of the base commit:
  `base_driver/` — the five files of `scripts/plateau_slide_failure/`, among them the script to repair,
  `verify_plateau_slide_failure.sh`, 475 lines, sha256
  `f593776f6af0877053b3d47bfbd3232c676047216df55d0ba6bf9d6d95deb39c`; `verify_parity_c03ea00f.sh` — the accepted
  verifier, 618 lines, unchanged, the reference of the previous repair; `prior_controls/` — the previous milestone's
  control harness of record `gka_guard_controls_v2.py` (1,464 lines), `derive_r7.py`, its results on both volumes
  (`results_cs_r7.tsv`, `results_ci_r7.tsv`), `k17_table_r7.txt`, `cross_mode_r7.txt`, its README and
  `spec_check_v2.txt` (the placed script against its specification, with the limits L1 to L10);
  `prior_report_c03ea00f.md` — the previous report: in this phase you read ONLY its Part A (the guard; it ends
  where the heading "## Part B" begins); `base_focused/` and `base_focused_run_output.txt` — the five outputs and
  the captured output of the previous production run, for a later phase).
- `B` = `SP/baseline_nsc` (read-only hash lists taken before any work: `tracked.sha256` 8,802 files,
  `archives_tracked.sha256` 8,107 files of 110 directories under `docs`, `untracked.sha256` 1,514 files). **The
  names and the list of the author's untracked files are private** (the commission: "Keep names and the list
  private."): never copy a name from `B/untracked.sha256`, from a status line of an untracked entry, or from a
  `shasum -c` output over that list into a log, a result file or a text of yours. Write such outputs only into
  `A/private/` and put COUNTS into your logs.
- Your shell starts in a folder that the desktop app made under `/Users/liamwelsh/Claude/Turmites/`. Write nothing
  there and read nothing there (rules 1 and 6).

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other `cd` anywhere in a command, not
   in a subshell, not as a no-op, not inside a shell script of yours. Absolute paths everywhere (Read, Write and Edit
   included; also inside commands: write `/Users/liamwelsh/Claude/turmite-lean/scripts/...`, never `scripts/...`).
   In zsh never name a shell variable `path`, and write `${VAR}` before a colon. The entry point under test needs a
   replica as its working directory: your control harness gives it one through the `cwd=` argument of
   `subprocess.run` — never through a `cd`.
2. ONE tool call per message. Never two — not for Reads, not for Edits of your own scratch files. Count before you
   send. (In the previous milestone the subagent broke this rule three times, each time harmlessly and each time
   found by my script audit of its record.)
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A`. They start no
   other process except those that C0 names.
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean ...`, written out in full, no option before `-C`. Git is
   READ-ONLY: status always as `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks status --porcelain`
   (its output into `A/private/`, counts into the log); otherwise only diff, log, ls-files, rev-parse, cat-file,
   show. No add, commit, stash, switch, checkout, restore, reset, clean, branch change, config, check-ignore. Never
   an e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare `--format=fuller`. Pathspecs given to git are
   absolute paths too.
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs, no toolchain download.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write (the commission: "Turmites and vant-hunts are read-only."; nothing in this milestone needs them).
7. No Lean source is opened in this phase. (For later phases: the six modules
   `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`, `BlankReplayCoverage.lean`,
   `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay CLOSED for the whole
   milestone: never Read, cat, grep or otherwise display them, and never give a wildcard or a directory to a content
   command over `TurmiteLean/` or `TurmiteLean/Parity`.)
8. In `REPO` you read in this phase exactly: `AGENTS.md` (in full, step 1) and
   `docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md` (the commission's record). The
   driver, the verifier, the previous controls and the previous report are read from their copies in `OPEN`. Never
   list, search or walk any path under `REPO/docs/` (the commission: "Treat all inherited reports and evidence … as
   frozen"; your controls run away from real archives), and never build a search list from a git filter that can
   reach `docs/`. `OPEN` and `B` are read-only. Nothing under `/Users/liamwelsh/.codex/` or `~/.claude` is read,
   listed, written or executed by you; nothing under the harness's `tasks/` or `tool-results/` folders is opened.
9. NO Lean and NO Lake in this phase, in any form: no `lake`, no `lean`, no `elan`, no build, no checker, no
   `scripts/verify_parity.sh`, no exporter, no nanoda. The entry point under test is started ONLY with a disposable
   replica as its working directory and with shims for `lake` (and `lean`) FIRST on `PATH`; before every run your
   harness asserts that the working directory is not `REPO` and does not lie inside it, that the replica lies under
   `A` (or on a disposable image attached under `A`), and that `lake` resolves to the shim. The real driver in `REPO`
   is NOT run in this phase (the one production run is a later phase, after my acceptance).
10. The commission's exclusions, to the letter: "No stage evaluation anywhere, including scratch probes, #eval or
    #reduce. No trajectory enumeration, simulations, Golly, solver searches, empirical research runs, M5 work, new
    Lean formalisation or Addendum 4." (The word SIMULATED in this brief means only a labelled fault injected into a
    file-system lookup of the guard, as the commission itself uses it: "Label simulated errors explicitly.")
11. Never delete, move or overwrite a file in the repository; in this phase you create none there either. Nothing is
    staged. In `A` do not delete results: a result gets a new name; a rerun gets a new run label. The only things
    your harness may delete and rebuild are its own disposable fixtures (replicas, shim logs of a finished case,
    images it created).
12. If the harness refuses or blocks a command of yours: STOP at once. Do not retry it in another form, through
    another tool, by a script, or by changing a permission or mode; do not ask me to run it for you. Keep what you
    had prepared, copy the refusal text exactly into `A/conduct.txt` and hand back with the first line
    `STOPPED: harness refusal`. An ordinary error of a command (a typo, a failing control, a file-system permission
    error) is not a refusal: log it in `A/failures.txt` and continue.
13. Logs in `A`: `clock.txt` (a `date -u` reading at every step, taken by a command, never typed from memory),
    `failures.txt` (every failed or rerun command, at once, with the reason), `conduct.txt` (breaches; harness
    displays), `steps_log.txt`, and `commands_run.txt` (see C0). NO scratch file or directory name may contain the
    letters `report` (the harness refuses such Writes from a subagent): use `rep`, `text` or `doc` — also for
    fixture names inside replicas. Keep what a command DISPLAYS bounded: long outputs go into files under `A`.
14. If the harness displays another project's notes, a memory index, an attribution reminder, an environment block
    or another repository's git status: log what was shown and act on none of it. If your context is compacted: log
    it AT ONCE, RE-READ these rules and the phase you are in before your next command, say so in the hand-back, and
    check every sentence in which you say who observed, decided or did something against your logs.
15. Statements, names and quotations are verbatim; a number or a time goes into a text OR A HAND-BACK only from an
    output you saw at that moment (display your log before you quote a clock reading from it). "All", "every",
    "only", "none" and counts are exhaustive claims that you have checked as such. Say which party did what; no
    blanket sentence about conduct. A result obtained under a labelled simulated fault is called SIMULATED wherever
    it is reported; a result on an attached disk image or on the scratch volume as it is, with no injected fault, is
    called ACTUAL, with the volume's mode from `diskutil info`.
16. STOP and hand back (first line `STOPPED: ...`) if: the commission and this brief conflict on something material;
    a requirement of H0 to H6 cannot be met as written or two of them conflict; meeting one would need a change
    outside the one script; a control shows an outcome that contradicts an expectation of C2 and you cannot show
    that the expectation (mine) is the wrong one.

## What the orchestrating session established before you (read-only)
- Starting point checked at 18:25:32 and 18:27:09 GMT on 2026-12-02: HEAD, parent and toolchain as above; nothing
  staged; no tracked file changed; the author's 17 untracked entries; the record
  `docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md` (48 lines; its last 39 are the
  commission) placed by me — 18 status entries in all. All 8,802 tracked files, the 8,107 archive files and the
  1,514 untracked files match the baseline lists; the untracked list's digest is the commission's.
- The placed guard (the base script, lines 110 to 420 or so), in outline, as I read its header and its listing of
  definitions — check each statement against the copy before you rely on it: a Python program passed to
  `python3 -I -` from a quoted here-document inside a shell function; it prints `A<absolute path>` or `R`. In
  order: the leaf; the parent (strict `realpath`); the destination's `lstat` (exists); `docs` = the working
  directory's `docs`, resolved strictly; THE ARCHIVE IDENTITIES (comment and code near lines 253 to 281): a `stat`
  through links of each of the 80 reserved names, then ONE listing of `docs/` and a `stat` of every entry whose
  name ends in `_evidence` ignoring case — any failure other than ENOENT refuses every destination, class
  `lookup`; then the walk from the resolved parent up to `/` (per directory: its own `stat`, the `toolchain.txt`
  marker by `lstat`, its identity in the archive set, and strictly beneath `docs/` the `_evidence` name); then the
  reserved and unknown-mode checks of the first component beneath `docs/`.
- The gap, as the commission states it and as the inherited control shows: `prior_controls/k17_table_r7.txt`, case
  K17.N2 — `docs/ordinary/deep_link_evidence` is a link to an unmarked directory outside `docs/`; the destination
  `docs/ordinary/deep_link_evidence/new` is ACCEPTED on both volumes and created in the target. The identity set
  holds only what the names DIRECTLY in `docs/` lead to; resolving the parent loses the spelling.

## The repair: design decisions (mine; if your analysis shows one is wrong or incomplete, say so with evidence — do not deviate silently)
**H0 One file.** The repair changes `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` and nothing
else ("Limit production edits to the focused driver."). Everything of the placed script that this brief does not
name stays BYTE FOR BYTE: the 80 reserved names, the marker rule, the case-mode query and its fallback probe, the
unknown-mode treatment, the three-valued lookups, the existing-parent requirement, the exclusive `mkdir --`, the
refusal form and its classes, everything after the `mkdir` line.

**H1 Discovery of the archives of docs/, at any depth (it replaces the one listing of `docs/`).** After the `stat`
of the 80 reserved names, the guard walks the directories that PHYSICALLY belong to `docs/` and collects archive
identities:
- It starts at the resolved `docs` directory and lists each directory it visits once.
- For every entry it takes an `lstat`. If the entry's name ends in `_evidence` ignoring case (case folding, as
  now), it also takes a `stat` THROUGH links: a directory found that way — the entry itself, or the target of a
  link, wherever that target lies — contributes its identity (device and inode) to the archive set, labelled with
  the entry's path relative to the working directory (`docs/...`). A file, or a dangling link (ENOENT), gives none.
- It DESCENDS only into entries that are directories by `lstat`, that is never through a symbolic link, and never
  twice into a directory whose identity it has already visited. So the walk covers exactly the directory tree that
  physically lies under `docs/` — the inside of archives included, because an archive name can occur at any depth —
  and a directory link, whatever it points to (an ancestor, itself, another link, a place outside `docs/`), can
  neither extend nor loop it ("Keep discovery bounded to identifying archives belonging to docs/ and handle
  directory-link cycles without an unbounded walk.").
- Three-valued, as everywhere: an entry that has vanished between the listing and its `lstat` (ENOENT) is skipped;
  any other error — of a listing, of an `lstat`, of a `stat` through a link (EACCES, EIO, ELOOP, …) — refuses EVERY
  destination with class `lookup`, naming the path and the error ("A necessary lookup that fails must refuse
  safely.").
- Deterministic: entries are handled in sorted order, and the first label found for an identity stays.
The walk up the destination's chain is unchanged: a directory ANYWHERE on the chain whose identity is in the set is
refused (`archive`). That gives the commission's three routes at once — through the archive name, directly through
the target, through another alias of the target — and both depths ("an immediate child and … a fresh leaf below an
existing deeper parent").

**H2 What stays beside it.** The `stat` of the 80 reserved names; the name rule for existing directories strictly
between `docs/` and the destination (now mostly redundant with H1; keep it, it costs nothing); the marker; the
reserved and unknown-mode checks.

**H3 Identity, not folded names.** Two directories whose names differ only in case on a case-sensitive volume are
two entries with two identities; each is protected for itself; a third, fresh spelling beside them is a fresh
sibling and stays eligible there ("Case folding of the archive suffix must not make distinct directories on a
case-sensitive volume share an identity."). Nothing in H1 may compare folded names of two entries with each other.

**H4 Eligibility is kept.** A fresh destination outside `docs/` that is not at or below an archive's target and has
no marker on its chain stays ACCEPTED — relative, absolute, and an external sibling directory of an archive's
target ("Ordinary unrelated scratch, including an absolute external sibling, remains eligible."). A fresh
destination beneath `docs/` whose chain holds no archive stays ACCEPTED as before.

**H5 The limit that remains, stated in the header and the limits list (my reading; object if you read the
commission otherwise).** An archive name that can be reached only THROUGH a directory link which is not itself an
archive name — `docs/plain_link/x_evidence`, where `plain_link` points outside `docs/` — does not physically belong
to `docs/`; the walk does not follow `plain_link` (that is what bounds it) and such a directory is recognised only
by its marker. Likewise a link named `*_evidence` whose target lies high up refuses every destination beneath that
target, as the previous version did for names directly in `docs/`.

**H6 The header comment** describes the discovery and its bound truthfully, and the limits as they now stand (the
previous L2 is replaced by H5). Comment lines and the discovery are the only changes: `diff` against the base
shows nothing else.

## The controls (run the ACTUAL entry point: `sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` inside a replica, `EVIDENCE` in its environment)
**C0 Harness.** A COPY of `OPEN/prior_controls/gka_guard_controls_v2.py` under `A/controls/`, changed as needed —
"Keep all harness changes and results in fresh paths": every change is listed in a diff against the copy's source.
Processes it may start: `sh` (the entry point), `python3` (the guard as the script passes it; under a SIMULATED
variant a shim that starts the same interpreter with a labelled fault injected into NAMED lookups and a trace of
every lookup), `/bin/mkdir` from the race shim as before, `hdiutil` (create, attach `-nobrowse`, detach) and
`diskutil info` for disposable APFS images of at most 64 MB under `A` — one `Case-sensitive APFS`, one `APFS` —
detached at the end, also on failure; `chmod` only inside a replica (and restored before the replica is removed);
`git -C REPO --no-optional-locks status --porcelain` before and after (into `A/private/`). BASE = the placed
script (`OPEN/base_driver/verify_plateau_slide_failure.sh`); CANDIDATE = yours. ACCEPTED and REFUSED mean what the
previous harness enforced (README of `prior_controls/`): for a refusal the diagnostic, exit 2, an empty standard
output, ZERO shim calls and an unchanged fixture tree; for an acceptance the resolved destination and the shim
calls ("For refusals capture the diagnostic, exit 2, zero tool calls and an unchanged fixture. For acceptances
capture the resolved destination and the shim invocation.").
"Record the commands actually run": the harness writes its own `sys.argv`, the interpreter path and version, and
the start and end time into its run folder; and BEFORE you launch a run you append the exact command line to
`A/commands_run.txt` by the same command that launches it. (The previous README had to reconstruct its command
lines; this one must not.)

**C1 Static controls.** The candidate's reserved list equals the base's (80 names, same order; both extracted by
script). `diff` of the candidate against the base: only the comment header and the discovery (H1, H6). `sh -n`.
The candidate contains none of `os.path.lexists`, `os.path.exists`, `os.path.isdir`, `os.path.islink`,
`os.path.samefile`, no `os.walk` (it follows nothing by default but swallows listing errors unless told otherwise:
write the walk out) and no non-strict `realpath`.

**C2 Cases and my expectations** (C = candidate, Bs = base).
- THE WHOLE PREVIOUS SUITE AGAIN, every case of the r7 runs (groups K1 to K17 and X), for Bs and C, on both image
  modes, under a new run label. Expectation for C: every expectation of r7 for the previous candidate, unchanged —
  with ONE exception, K17.N2, now REFUSED (`archive`). Expectation for Bs: the previous candidate's r7 outcome,
  K17.N2 ACCEPTED included ("Keep the inherited control as the baseline record."). Tell me every case whose outcome
  or class for C differs from r7's candidate. This covers the commission's reuse list: "the ordinary nested
  archive (K17.N1), marked target (K17.N3), top-level archive aliases, frozen-M6-shaped and F2/F3 archives,
  case-sensitive siblings and unknown case mode" — name the case ids that carry each of these seven.
- NEW GROUP K18 (nested archive names), each case on both modes, ACTUAL unless marked:
  - N2 itself and its routes: the destination through the nested link (`docs/ordinary/deep_link_evidence/new`);
    DIRECTLY in the unmarked target, relative and absolute; through a SECOND alias of the target (a link elsewhere,
    and a link inside `docs/` that is not an archive name). C REFUSED (`archive`) each; Bs ACCEPTED each.
  - An existing deeper parent: the target holds `sub/`; destinations `…/deep_link_evidence/sub/new` and
    `<target>/sub/new`. C REFUSED.
  - A mixed-case suffix: `docs/ordinary/Deep_Link_EVIDENCE` (a link) and `docs/ordinary/Real_Evidence` (a real
    directory): children C REFUSED on both modes.
  - Depth: an archive name four levels down (`docs/a/b/c/d_evidence`, real and as a link); an archive name INSIDE
    an archive (`docs/top_evidence/inner_link_evidence` → an unmarked directory outside; the destination directly
    in that target). C REFUSED.
  - The unrelated external sibling: a directory beside the target (`<parent of target>/sibling/new`), relative and
    ABSOLUTE; a fresh plain directory under `docs/ordinary/`. C ACCEPTED, Bs ACCEPTED.
  - H3 on the case-sensitive image: two real directories `docs/ordinary/Twin_evidence` and
    `docs/ordinary/twin_evidence`; a child of each REFUSED with the diagnostic naming THAT one; a fresh third
    spelling `docs/ordinary/TWIN_EVIDENCE` as the leaf ACCEPTED. On the case-insensitive image: one directory; the
    variant spelling as the leaf REFUSED (`exists`).
  - Cycles and links that are not archive names: `docs/ordinary/loop` → `docs/ordinary` (an ancestor);
    `docs/ordinary/la` → `lb` and `lb` → `la` (two dangling-in-a-ring links); `docs/ordinary/up` → the replica
    root. With them in place: a scratch destination ACCEPTED, a fresh `docs/` destination ACCEPTED, the N2
    destination REFUSED — and every run TERMINATES (give the harness a time limit per run and record the times).
  - A link named `ring_evidence` that points at itself (its `stat` gives ELOOP): every destination REFUSED
    (`lookup`) — ACTUAL fault. A link `cyc_evidence` → its own parent directory: every destination at or beneath
    that parent REFUSED (`archive`), a scratch destination ACCEPTED.
  - A subdirectory of `docs/` that cannot be listed (mode 000, restored afterwards): every destination REFUSED
    (`lookup`) — ACTUAL fault.
  - SIMULATED, each labelled with the lookup it hits and the error: the listing of a nested directory fails; the
    `lstat` of a nested entry fails (EACCES, EIO) and vanishes (ENOENT: skipped, the run goes on); the `stat`
    through a nested `_evidence` link fails (EACCES, EIO, ELOOP). C REFUSED (`lookup`) for a scratch destination
    and for a fresh `docs/` destination alike, except the ENOENT case.
  - The limit H5 as a labelled case: `docs/plain_link/x_evidence/new` with `plain_link` → outside, target
    unmarked: C ACCEPTED (limit); the same with a marker in the target: C REFUSED (`marker`).
- Add cases where you see a gap and mark them as yours.

**C3 The candidate against H0–H6.** `A/guard/spec_check_v3.txt`: for each of H0 to H6, the candidate's lines that
meet it and the cases that exercise it; the limits list as it now stands (take `OPEN/prior_controls/spec_check_v2.txt`
and say what changed); the cost of the walk (how many directories and entries it lists in a replica; say what it
would list in the real `docs/` only from numbers I give you: 110 archive directories and 8,107 tracked files — do
not walk the real `docs/`).

## Phase 1 — steps
0. Preflight, read-only: `date -u`; HEAD, branch; status (into `A/private/`; expected 18 entries: 17 of the
   author's and the record), nothing staged; create `A`. Log the clock.
1. Read the commission, this brief and `REPO/AGENTS.md` in full; read the base script in full; read the previous
   controls' README and spec check, Part A of the previous report, and as much of the harness as you change.
2. Write the candidate as `A/guard/verify_plateau_slide_failure_candidate_v3.sh` (v1 and v2 are the previous
   milestone's; a later version gets the next number) by a script from the base and a parts file; C1.
3. Adapt the harness; run C2 on both image modes for both versions; per mode a log, a results file (one record per
   run, the previous columns), the derived tables (a `k18` table like the previous `k17` one; the cross-mode
   table; a comparison of C's outcomes with r7's candidate, case by case) and one summary with counts per group.
   Images detached; `hdiutil info` shows none of yours left.
4. C3.
5. State check, read-only: status (expected the same 18 entries), `git -C ... diff --stat` empty, nothing staged;
   `shasum -a 256 -c` of `B/tracked.sha256` with the repository as working directory (output into `A/private/`;
   every line OK: report the count).

## Later phases (do NOT start them; each needs my go-ahead)
My own sample of the candidate with cases this brief does not name; then the placement of the accepted version into
the repository and ONE run of the repaired driver on the final source into a new ordinary scratch directory, its
five outputs compared byte for byte with `OPEN/base_focused/`; then the correction note to the paper report (your
text from the sources, checked against my own source notes); then the report and the evidence, each text read
adversarially by the other party before anything is placed; ONE local commit of explicit paths.

## Hand-back 1 (through your final message; concise)
First line `PHASE 1 COMPLETE: candidate v3 and controls in scratch; nothing written in the repository` or
`STOPPED: ...`. Then, each on its own: the candidate (lines, bytes, sha256; the diff's numbers against the base);
C1 (each control with its number); the harness (what you changed; the two images with their `diskutil`
personality); C2 per mode: runs, cases, met, not met, per group, ACTUAL and SIMULATED counted apart; every case
whose outcome or class for C differs from r7's candidate; K18 case by case in one line each (Bs → C, class, mode);
the seven reuse items with their case ids; every outcome that departs from my expectation, with your judgement of
who is wrong; C3 in summary (limits; the walk's cost); any objection to H0–H6, to H5's reading in particular;
anything in the commission that this brief gets wrong; every failure, rerun, breach and harness display with its
clock reading — count your messages with more than one tool call, your commands with a relative repository path
and your commands with a second `cd` before you write "none"; whether your context was compacted; what you did
NOT do.
