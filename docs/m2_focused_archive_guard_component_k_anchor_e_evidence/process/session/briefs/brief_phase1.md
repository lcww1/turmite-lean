# Brief — M2: protect focused verification archives, then audit component K and anchor E on paper (branch `lean/m2-focused-archive-guard-component-k-anchor-e-2026-12-01`): Phase 1 (the guard repair as a CANDIDATE with its controls; nothing placed in the repository)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_gka.txt` (45 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of a
Lean source, definition or theorem statement, a change of `scripts/verify_parity.sh` or of any file other than the one
named in G0, a change of the default branch, or any network use.

The milestone has two parts, in this order (the commission: "Complete the guard repair and its acceptance checks
first. Then carry out the paper audit in the same milestone."). This phase is the first half of part 1. The paper
audit comes in a later phase with its own brief: do NOT start it, and do not read the mathematical reports or the
Lean sources now.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `b6363a65edbba1b33ecfabc65a33be55ebb675a9`, parent `efe781adb7b75779cb82aa434c9eac8e3acf7dcb`; `lean-toolchain` is
  `leanprover/lean4:v4.34.1`). IN THIS PHASE YOU WRITE NOTHING UNDER `REPO`.
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad`
- `A` = `SP/gka` (YOUR scratch; it does not exist yet: create it). `OPEN` = `SP/gka_inputs_open` (read-only: this
  brief; `commission_gka.txt`, the author's 45 lines extracted by script from the session record, sha256
  `2e59488b01d2328cf881db9d07589bd66bced4e88d4784fe6f6080596edac0f2`; and byte copies of blobs of the base commit:
  `base_driver/` — the five files of `scripts/plateau_slide_failure/`, among them the script to repair,
  `verify_plateau_slide_failure.sh`, 96 lines, sha256 `ff12019903c3978b43c563b3f50eafd6a8d60083483ddc4ecebdb6ca74563784`;
  `verify_parity_b6363a65.sh` — the accepted verifier, 618 lines, sha256
  `7fcce75fa452b27ca40a75256920201281fd8f68442de3727b5f91418fc5b876`, THE REFERENCE for archive recognition: its
  destination guard is lines 142 to 320; `earlier_control_iif_guard_r2.py` and `earlier_control_README_regression.md`
  — the control harness of an earlier guard repair and its description, from
  `docs/m2_independent_inventory_case_mode_fallback_evidence/regression/`; `base_focused/` — the five outputs of the
  focused run of record, for a later phase; `base_focused_verify_output.txt` — that run's captured output).
- `B` = `SP/baseline_gka` (read-only hash lists taken before any work: `tracked.sha256` 8,540 files,
  `archives_tracked.sha256` 7,847 files of 109 directories under `docs`, `untracked.sha256` 1,514 files). **The
  path list of the author's untracked files is private** (the commission: "Keep the path list private."): never
  copy a name from `B/untracked.sha256`, from a `?? backups/...` or `?? docs/postrelease_...` status line, or from a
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
   send. (In every earlier milestone the subagent broke this rule at least once, each time harmlessly and each time
   found by my script audit of its record.)
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A`. They start no
   other process except those that C0 names.
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean ...`, written out in full, no option before `-C`. Git is
   READ-ONLY: status always as `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks status --porcelain`
   (its output into `A/private/`, counts into the log); otherwise only diff, log, ls-files, rev-parse, cat-file,
   show. No add, commit, stash, switch, checkout, restore, reset, clean, branch change, config, check-ignore. Never
   an e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare `--format=fuller`.
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs, no toolchain download.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write (the commission: "Keep Turmites and vant-hunts read-only."; nothing in this milestone needs
   them).
7. No Lean source is opened in this phase. (For later phases: the six modules
   `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`, `BlankReplayCoverage.lean`,
   `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay CLOSED for the whole
   milestone: never Read, cat, grep or otherwise display them, and never give a wildcard or a directory to a content
   command over `TurmiteLean/` or `TurmiteLean/Parity`.)
8. In `REPO` you read in this phase exactly: `AGENTS.md` (in full, step 1) and
   `docs/m2_focused_archive_guard_component_k_anchor_e_instruction_verbatim.md` (the commission's record). The
   driver, the reference verifier and the earlier control are read from their copies in `OPEN`. Never list, search
   or walk any path under `REPO/docs/` (the evidence folders of earlier milestones stay unopened: "Do all guard
   controls away from real archives."), and never build a search list from a git filter that can reach `docs/`.
   `OPEN` and `B` are read-only. Nothing under `/Users/liamwelsh/.codex/` or `~/.claude` is read, listed, written or
   executed by you; nothing under the harness's `tasks/` or `tool-results/` folders is opened.
9. NO Lean and NO Lake in this phase, in any form: no `lake`, no `lean`, no `elan`, no build, no checker, no
   `scripts/verify_parity.sh`, no exporter, no nanoda. The entry point under test is started ONLY with a disposable
   replica as its working directory and with shims for `lake` (and `lean`) FIRST on `PATH`; before every run your
   harness asserts that the working directory is not `REPO` and does not lie inside it, that the replica lies under
   `A` (or on a disposable image attached under `A`), and that `lake` resolves to the shim. The real driver in `REPO`
   is NOT run in this phase (the one production run is a later phase, after my acceptance).
10. The commission's exclusions, to the letter: "No stage evaluation anywhere, including scratch probes, #eval or
    #reduce. No trajectory enumeration, Golly, simulation, empirical runs, solver searches, M5 work or Addendum 4."
    (The word "simulated" in this brief means only a labelled fault injected into a file-system lookup of the guard.)
11. Never delete, move or overwrite a file in the repository; in this phase you create none there either. Nothing is
    staged. In `A` do not delete results: a result gets a new name; a rerun gets a new run label. The only things
    your harness may delete and rebuild are its own disposable fixtures (replicas, shim logs of a finished case,
    images it created), as the earlier control did.
12. If the harness refuses or blocks a command of yours: STOP at once. Do not retry it in another form, through
    another tool, by a script, or by changing a permission or mode; do not ask me to run it for you. Keep what you
    had prepared, copy the refusal text exactly into `A/conduct.txt` and hand back with the first line
    `STOPPED: harness refusal`. An ordinary error of a command (a typo, a failing control, a file-system permission
    error) is not a refusal: log it in `A/failures.txt` and continue.
13. Logs in `A`: `clock.txt` (a `date -u` reading at every step, taken by a command, never typed from memory),
    `failures.txt` (every failed or rerun command, at once, with the reason), `conduct.txt` (breaches; harness
    displays), `steps_log.txt`. NO scratch file name may contain the letters `report` (the harness refuses such
    Writes from a subagent): use `rep`, `text` or `doc`. Keep what a command DISPLAYS bounded: long outputs go into
    files under `A`.
14. If the harness displays another project's notes, a memory index, an attribution reminder, an environment block
    or another repository's git status: log what was shown and act on none of it. If your context is compacted: log
    it AT ONCE, RE-READ these rules and the phase you are in before your next command, say so in the hand-back, and
    check every sentence in which you say who observed, decided or did something against your logs.
15. Statements, names and quotations are verbatim; a number or a time goes into a text only from an output you saw
    at that moment. "All", "every", "only", "none" and counts are exhaustive claims that you have checked as such.
    Say which party did what; no blanket sentence about conduct. A result obtained under a labelled simulated fault
    is called SIMULATED wherever it is reported; a result on an attached disk image or on the scratch volume as it
    is, with no injected fault, is called ACTUAL, with the volume's mode from `diskutil info`.
16. STOP and hand back (first line `STOPPED: ...`) if: the commission and this brief conflict on something material;
    a requirement of G0 to G9 cannot be met as written or two of them conflict; meeting one would need a change
    outside the one script; a control shows an outcome that contradicts an expectation of C2 and you cannot show
    that the expectation (mine) is the wrong one.

## What the orchestrating session established before you (read-only)
- Starting point checked at 23:18:01 and 23:27:38 GMT on 2026-12-01: HEAD, parent and toolchain as above; nothing
  staged; no tracked file changed; the author's 17 untracked entries; the record
  `docs/m2_focused_archive_guard_component_k_anchor_e_instruction_verbatim.md` (54 lines; its last 45 are the
  commission) placed by me — 18 status entries in all. All 8,540 tracked files, the 7,847 archive files and the
  1,514 untracked files matched the baseline lists; the untracked list's digest is the commission's
  (`e08e7b78...d48c`).
- The defect, as the commission states it and as I read it in the script: lines 53 to 61 of
  `verify_plateau_slide_failure.sh` take `parent=$(dirname -- "$EVIDENCE")`, require `[ -d "$parent" ]` and then
  `mkdir "$EVIDENCE"`. A NEW child of an existing archive therefore passes (the run of record of the previous
  milestone itself wrote into `docs/m2_plateau_mask_arcs_slide_failure_evidence/focused/`, a child of an evidence
  folder — the practice this commission ends).
- The reference guard (lines 142 to 320 of the accepted verifier), as I read it: it resolves the destination against
  the repository root; requires it strictly under `docs/`; refuses a destination at or beneath one of 80 reserved
  names (the list `historical`; reserved also when absent; `docs/m6_collision_paper_scratch_archive` is one of them);
  for every existing directory strictly between `docs/` and the destination refuses if it is the same directory as
  an existing reserved one, if its name ends in `_evidence` ignoring case, or if it directly holds `toolchain.txt`;
  refuses an existing destination; then decides name equivalence of the first component beneath `docs/` with each
  reserved name by three-valued lookups (found with device and inode / absent for ENOENT only / failed), by identity
  when both are found, as different when exactly one is found, by NFD and case folding when a lookup failed (the
  refusal names the failed lookup), and, when both are absent, by the case mode of `docs/` (the native `pathconf`
  query; else a fallback probe; mode unknown: refused if and only if the spellings agree after folding). Check each
  of these statements against the copy before you rely on it.
- The five outputs of the focused run contain no path (I searched the five base files for `/Users/`, `/private/`,
  `docs/`, `scripts/` and `EVIDENCE`: none), so a different destination should not change them.

## The repair: design decisions (mine; if your analysis shows one is wrong or incomplete, say so with evidence — do not deviate silently)
**G0 One file.** The repair changes `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` and nothing else:
the guard is a Python program that the script passes to `python3 -I -` on standard input (a quoted here-document),
as the accepted verifier passes its own. No guard helper file (the commission allows one "if justified"; I see no
need: one file keeps the entry point and its guard inseparable). The 80 reserved names are copied from the
reference, in its order; control C1 shows the two lists equal.

**G1 Where and when.** The two existing first checks stay as they are, text and status (EVIDENCE unset or empty;
`lakefile.toml` and `lean-toolchain` not in the working directory). The script still does not `cd`: the repository
root is its working directory. Directly after those two checks, BEFORE anything is created, before Lean or Lake is
started and before anything is written, the guard runs; it replaces the present `dirname` / `[ -d ]` lines. Whatever
goes wrong with the guard itself — `python3` missing, a non-zero exit of any kind, an uncaught exception, an empty or
non-absolute answer — is a refusal with status 2 before any write.

**G2 The destination.** `EVIDENCE` is an ordinary pathname, relative to the working directory or absolute. A leaf
name that begins with a hyphen is a name like any other (`-p`, `--`, `--help`): no tool may read it as an option.
Trailing slashes are dropped. Refused: an empty leaf, a leaf `.` or `..`, and a pathname containing a control
character (U+0000 to U+001F, U+007F — a newline would not survive the shell's command substitution). The PARENT (the
directory part; the working directory for a bare name) is resolved as the file system resolves it, every symbolic
link and every dot segment included (`os.path.realpath(parent, strict=True)`): if it does not exist or a component is
not a directory, the present refusal ("the parent of the destination is not an existing directory"); any other error
of the resolution is a refusal that names the error; the resolved parent must be a directory. The resolved
destination is the resolved parent, a slash, and the leaf AS GIVEN (the leaf is never resolved: a link there,
dangling or not, is an existing entry). `lstat` of the resolved destination: found, whatever it is → refused (it
exists already); ENOENT → continue; any other error → refused (the lookup failed).

**G3 Protected ancestry, everywhere.** For every directory on the chain from the resolved parent up to `/`: `stat`
it (its device and inode are its identity; a failure → refused), and look up `toolchain.txt` directly in it with
`lstat`: found, whatever it is → refused (the directory is the output of an earlier run: a completed focused run, an
evidence folder; no run nests in one, however deep the new child is); ENOENT → continue; any other error → refused.
This holds outside `docs/` too ("Protect previous focused outputs carrying the toolchain marker against nested
runs.").

**G4 Under the repository's `docs/`, found by IDENTITY.** `docs` is `<working directory>/docs`, resolved; if it does
not exist, G4 does not apply; any other error → refused. The destination lies beneath `docs/` if and only if a
directory of the G3 chain has the identity of `docs` — not by comparing spellings (a case variant such as `DOCS/...`
on a case-insensitive volume, a link, an absolute path through another name of the same directory are all the same
`docs`). For such a destination apply the reference's archive recognition to the chain below `docs`:
- every EXISTING directory strictly between `docs/` and the destination is refused if it is the same directory as an
  existing reserved one (identity), or if its name ends in `_evidence` ignoring case (case folding, as the reference);
  the marker rule is G3 already;
- the first component beneath `docs/` (an existing directory of the chain, or the leaf when the destination is a
  direct child of `docs/`) is refused if its name IS a reserved name, and otherwise if it is name-equivalent to a
  reserved name by the reference's rule, taken over unchanged in its logic: the three-valued lookups, identity,
  the failed-lookup rule with NFD and case folding, the case mode of `docs/` when both are absent (native query,
  fallback probe), and for mode unknown a refusal exactly when the spellings agree after folding ("Preserve the
  accepted unknown-mode treatment of ambiguous reserved spellings."; "A genuinely fresh ordinary destination remains
  eligible when only the fallback case probe is inconclusive and its name is unrelated to a reservation.").
A fresh destination beneath `docs/` that none of these refuses stays eligible, as in the reference (a fresh sibling
of an archive on a case-sensitive volume included: the `_evidence` rule concerns existing directories ABOVE the
destination, not the new leaf).

**G5 Outside `docs/`.** Only G2 and G3 apply. Ordinary scratch destinations, relative or absolute, stay available.
(A destination beneath a reserved name that does not exist is refused by G2 as "parent not an existing directory":
the script creates one directory, never a chain, so nothing can be created there. I accept that reason for that case;
say so if you disagree.)

**G6 Lookups are three-valued everywhere.** Found / absent (ENOENT only; ENOTDIR counts as absent only where G2 says
so) / failed. No lookup that a decision needs may read a failure as "not there": not `os.path.lexists`, `isdir`,
`exists`, `samefile` or a non-strict `realpath` swallowing an error. (The reference's earlier predicates still do
that in places — a known, recorded limit of the reference; do not copy that part.) "An I/O or permissions error that
prevents a necessary destination or ancestor check must give a refusal before a write." The one exception is the
reference's own: a failed lookup of a reserved name, or an inconclusive case probe, refuses only when the spellings
agree after folding.

**G7 Refusal form.** Status 2. Standard output empty. Standard error: one line
`verify_plateau_slide_failure: refused (<class>): <reason>` — the reason names the destination as given and, where it
exists, as resolved, and for a failed lookup the path and the error name — and a second line
`Nothing was created, built or written.` Classes, exactly one per refusal: `leaf` (G2: empty, dot, control
character), `parent` (does not exist / not a directory), `exists`, `marker` (G3), `archive` (G4: identity or
`_evidence`), `reserved` (G4: a reserved name, or name equivalence established by the file system or by a known case
mode), `unknown-mode` (G4: case mode not established and the spellings agree after folding), `lookup` (any failed
lookup or resolution, G4's failed-lookup rule included), `internal` (G1: the guard itself failed). When several
apply, the first in this order of checks wins: leaf, parent, lookup-of-parent, exists, then walking UP from the
resolved parent the first directory that gives marker / archive / lookup, then reserved / unknown-mode.

**G8 After acceptance.** `EVIDENCE` becomes the resolved destination (absolute); the leaf is created by
`mkdir -- "$EVIDENCE"` WITHOUT `-p` (exclusive: an entry that appeared in between is still refused, status 2, the
present text); everything after that line stays byte-identical to the base script. Nothing new is printed on
success, to either stream.

**G9 The header comment** of the script describes the guard truthfully (what is refused and why, the reference, the
limits: no protection against a change between the check and the `mkdir` other than the exclusive `mkdir` itself;
G5's parenthesis). Comment lines and the guard are the only changes: `diff` against the base shows nothing else.

## The controls (run the ACTUAL entry point: `sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` inside a replica, `EVIDENCE` in its environment)
**C0 Harness.** One Python harness of yours under `A/controls/` (adapt a COPY of `OPEN/earlier_control_iif_guard_r2.py`
where suitable — its replica of stand-ins, its `lean`/`lake` shims that log every call, its snapshot discipline, its
independent mode check before every run, its simulated `python3` shim; say what you reused). Processes it may start:
`sh` (the entry point), `python3` (the guard as the script passes it; under a SIMULATED variant a shim that starts
the same interpreter with a labelled fault injected into NAMED lookups and a trace of every lookup), `hdiutil`
(create, attach `-nobrowse`, detach) and `diskutil info` for disposable APFS images of at most 64 MB under `A` — one
`Case-sensitive APFS`, one `APFS` — detached at the end, also on failure; `chmod` only inside a replica (and restored
before the replica is removed); `git -C REPO --no-optional-locks status --porcelain` before and after (into
`A/private/`). A replica holds: `lakefile.toml`, `lean-toolchain` (the real line), `scripts/plateau_slide_failure/`
(the five files; the shell script in the version under test), a `docs/` of STAND-INS made by the harness (never a
copy of the real `docs/`), and whatever a case needs. The `lake` shim prints a version line for
`lake env lean --version` that satisfies the script and exits 97 on `lake build`, so no toolchain ever starts.
- ACCEPTED = exit 97, the destination created (a directory, at the resolved path the case expects) holding exactly
  `toolchain.txt`, the shim log exactly the two calls, nothing else in the replica changed. Record the resolved
  destination and the tool calls.
- REFUSED = exit 2, the two lines of G7 with the expected class (for the BASE script: its own text), empty standard
  output, an EMPTY shim log (zero Lean, Lake, build or audit invocations), and the replica's whole tree — names,
  types, modes, sizes, link targets, file hashes — identical before and after.
Every case runs against BOTH versions: the base script (`OPEN/base_driver/verify_plateau_slide_failure.sh`) and your
candidate. Every case runs on both image modes unless it is tied to one; say which results are ACTUAL and which
SIMULATED (rule 15).

**C1 Static controls.** The candidate's reserved list equals the reference's `historical` list (80 names, same
order; both extracted by script). `diff` of the candidate against the base: only the comment header, the guard and
the `mkdir` line (G8, G9). `sh -n` of the candidate. The candidate contains none of `os.path.lexists`, `os.path.exists`,
`os.path.isdir`, `os.path.samefile` and no non-strict `realpath` (G6).

**C2 Cases and my expectations** (C = candidate, Bs = base; give every case an id; add cases where you see a gap and
mark them as yours).
- K1 the reviewed defect: an evidence-folder stand-in `docs/m2_plateau_mask_arcs_slide_failure_evidence/` (holding
  `toolchain.txt`, a `focused/` with `toolchain.txt`, a `nanoda/x/`), destination a fresh child of it. Bs ACCEPTED
  ("Show the baseline accepting the reviewed fresh-child case in a replica."). C REFUSED.
- K2 a frozen-M6-shaped archive `docs/m6_evidence/` (marker and stand-in files; subdirectories two and five levels
  deep without a marker of their own): direct child, child at each depth. C REFUSED each.
- K3 the previous F2/F3 archive: direct child, `focused/<new>`, `nanoda/x/<new>`; the same archive WITHOUT any
  `toolchain.txt` (the `_evidence` rule alone: class `archive`); only `focused/` holding the marker. C REFUSED each.
- K4 a marker-only directory: `docs/plain/` holding only `toolchain.txt` — child and grandchild; the same outside
  `docs/`; the marker as a directory, as a link, as a dangling link. C REFUSED (`marker`).
- K5 reserved names: for each of the 80 — the name absent and the destination AT it (C REFUSED `reserved`); the name
  present, without marker, and the destination a child (C REFUSED). `docs/m6_collision_paper_scratch_archive` also
  with a deeper child, and with case variants of the absent name (insensitive volume: REFUSED; sensitive volume:
  ACCEPTED — "Retain legitimate fresh siblings on case-sensitive volumes").
- K6 a symlinked parent: a link outside `docs/` to an archive, to a subdirectory of an archive, to a completed run;
  two links in a chain; a link inside `docs/` to an ordinary directory outside (ACCEPTED: the resolved destination
  lies outside); `docs` itself reached through a link to the replica. C REFUSED where the resolved ancestry is
  protected.
- K7 dot segments: `x/../docs/m6_evidence/new`, `docs/m6_evidence/sub/../new`, `docs/m6_evidence/sub/../../fresh`
  (ACCEPTED: it resolves to `docs/fresh`), `./scratch/./out` (ACCEPTED); each also as an absolute path.
- K8 case-folded spellings: `docs/M6_EVIDENCE/new`, `DOCS/m6_evidence/new`, `DOCS/M6_Evidence/sub/new` — REFUSED on
  the insensitive volume (identity); on the sensitive volume they name nothing (REFUSED `parent`), and where a
  genuinely distinct sibling directory `docs/M6_EVIDENCE` exists there, its child is REFUSED (`archive`: the suffix).
- K9 fresh ordinary destinations: relative (`scratch/out1`), absolute inside the replica, absolute outside it on the
  same volume, a bare name in the working directory, a fresh plain name directly under `docs/`, a trailing slash.
  C ACCEPTED each, Bs too.
- K10 an existing leaf: a file, a directory, a link to a directory, a link to a file, a dangling link. REFUSED
  (`exists`) by both.
- K11 a repeated run into the destination of an accepted run: REFUSED (`exists`). K12 a child of a completed run
  (the destination of an accepted shim run, which holds `toolchain.txt`), outside `docs/`: C REFUSED (`marker`), Bs
  ACCEPTED.
- K13 hyphen leaves in the working directory and under `scratch/`: `-p`, `--`, `--help`, `-n`: fresh → ACCEPTED as a
  directory of exactly that name; existing → REFUSED.
- K14 shapes: unset; empty; `.`; `..`; `/`; a missing parent; a parent that is a file; a newline in the name; the
  script started outside a repository root. C REFUSED each (for Bs record what it does; I state no expectation).
- K15 ACTUAL permission faults, no simulation: the parent's parent without search permission (the resolution
  fails); the parent readable but without search permission (the leaf lookup fails); an ancestor above the parent
  whose `toolchain.txt` lookup is denied, if you can construct one. C REFUSED (`lookup`), nothing created.
- K16 SIMULATED faults, each labelled with the lookup it hits and the error: the parent's resolution; the leaf's
  `lstat`; the `stat` of an ancestor; the marker `lstat` in the parent, in a higher ancestor inside the replica and
  in one above it; the `stat` of `docs`; the `lstat` of a reserved name with a leaf that agrees after folding
  (REFUSED `lookup`) and with an unrelated leaf (ACCEPTED); the native case query unavailable with the fallback
  probe inconclusive, for a both-absent variant of a reserved name (REFUSED `unknown-mode`) and for an unrelated
  fresh name (ACCEPTED); the native query unavailable with the probe conclusive, per mode; `python3` absent or
  exiting non-zero before the guard starts (REFUSED `internal` or the shell's own refusal, status 2, nothing
  created).

**C3 The candidate against G0–G9.** `A/guard/spec_check.txt`: for each of G0 to G9, the candidate's lines that meet
it and the cases that exercise it; every place where the candidate departs from the reference's logic, with the
reason; every limit you see.

## Phase 1 — steps
0. Preflight, read-only: `date -u`; HEAD, branch; status (into `A/private/`; expected 18 entries: 17 of the author's
   and the record), nothing staged; create `A`. Log the clock.
1. Read the commission, this brief and `REPO/AGENTS.md` in full; read the reference guard (lines 142 to 320 of the
   copy) and the base driver script in full; read the earlier control's description and as much of its harness as
   you reuse.
2. Write the candidate as `A/guard/verify_plateau_slide_failure_candidate_v1.sh` (a later version gets a new
   number); C1.
3. Build the harness; run C2 on both image modes for both versions; write, per mode, a log, a results file (one
   record per run: id, group, version, mode, ACTUAL or SIMULATED, the `EVIDENCE` given, expectation, outcome, status,
   class, resolved destination, shim calls, snapshot equality) and one summary with counts per group (cases, met, not
   met). Images detached; `hdiutil info` shows none of yours left.
4. C3.
5. State check, read-only: status (expected the same 18 entries), `git -C ... diff --stat` empty, nothing staged;
   `shasum -a 256 -c` of `B/tracked.sha256` with the repository as working directory (output into `A/private/`;
   every line OK: report the count).

## Later phases (do NOT start them; each needs my go-ahead)
My own sample of the candidate with cases this brief does not name; then the placement of the accepted version into
the repository and ONE run of the repaired driver on the final production sources into a new directory under an
ordinary scratch parent, its five outputs compared byte for byte with `OPEN/base_focused/`; then the paper audit of
component K and anchor E (a blind pass of yours first); then the report and the evidence, each text read
adversarially by the other party before anything is placed; ONE local commit of explicit paths.

## Hand-back 1 (through your final message; concise)
First line `PHASE 1 COMPLETE: candidate and controls in scratch; nothing written in the repository` or
`STOPPED: ...`. Then, each on its own: the candidate (lines, bytes, sha256; the diff's numbers; the guard's length);
C1 (each control with its number); the harness (what you reused; the two images with their `diskutil` personality;
the volume the scratch folder is on and its mode); C2 per mode: runs, met, not met, per group, ACTUAL and SIMULATED
counted apart; every case in which the BASE accepts and the candidate refuses (by group, with counts) and every case
in which they agree; every outcome that departs from my expectation, with your judgement of who is wrong; the
classes observed with counts; C3 in summary: every departure from the reference's logic and every limit; any design
objection to G0–G9; anything in the commission that this brief gets wrong; every failure, rerun, breach and harness
display with its clock reading — count your messages with more than one tool call, your commands with a relative
repository path and your commands with a second `cd` before you write "none"; whether your context was compacted;
what you did NOT do.
