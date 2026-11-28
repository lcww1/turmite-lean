# Brief — M2: audit-name validation, guard identity and the anchor E correction (branch `lean/m2-audit-names-guard-identity-anchor-e-2026-11-28`): Phase 1 (the two repairs in scratch, with controls on BOTH filesystem modes; your check of my proposed B5/B7 text)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_nfa.txt` (39 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of a
Lean source, definition or theorem statement, a change of the default branch, or any network use.

The commission corrects three things in the previous milestone (commit `6a1e91bf`): the terminal-sliding audit
validation of `scripts/verify_parity.sh` (its section 2), the destination guard of the same script (section 3) and
two passages of the report (section 4). THIS PHASE: you implement and test the two script repairs ENTIRELY IN
SCRATCH, and you check — adversarially, without applying anything — the replacement text that I propose for the
report. You place nothing in the repository and you do not run the verifier on the production sources: that
happens in Phase 2, after I have reviewed your diff and decided on your findings.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (HEAD `6a1e91bf344d31377b2092c60f1bfd6af513984b`, the commission's
  starting point; parent `e14d1e050bdf68f26353d0e9126cb086118ac3bc`; `lean-toolchain` `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad`
- `A` = `SP/nfa` (YOUR scratch; empty now). `OPEN` = `SP/nfa_inputs_open` (read-only: this brief; the commission, 39
  lines, sha256 `286bd27d34373a4644b809eb7cd7ab15e03c832ed0ca258b4e246a449d88f7dd`; `verify_parity_6a1e91bf.sh`, the
  verifier as committed at HEAD, 432 lines, sha256 `c01c5d6543ecc687d1cf3a8600c22b6aa51c6e0f0da570bb448a459f8e532c8e`;
  `lean_files_no_replay.txt`, the 328 tracked Lean files under `TurmiteLean/` outside the six closed modules;
  `proposed_B5_B7.md`, my proposed replacement text for the report).
- `B` = `SP/baseline_nfa` (read-only hash lists taken before any work: `tracked.sha256` 7,114 files,
  `archives_tracked.sha256` 6,437 files of 105 directories under `docs`, `untracked.sha256` 1,514 files).
- `OLD` = `REPO/docs/m2_verifier_repair_terminal_contact_evidence` (the previous milestone's evidence; read-only; see
  rule 8 for what you may open in it).
- Your shell starts in a folder that the desktop app made under `/Users/liamwelsh/Claude/Turmites/`. Write nothing
  there and read nothing there.

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other `cd` anywhere in a command line,
   not in a subshell, not as a no-op. Absolute paths everywhere (Read, Write and Edit included; git pathspecs too).
   A script of yours may give a child process another working directory ONLY when that directory is one of your
   replicas, your isolated copies or your mounted test volume under `A`; never any other.
2. ONE tool call per message. Never two — not for Edits of your own scratch file either. Count before you send.
3. `python3 -I` only for your own scripts. They may read, compare, hash, count, search and write under `A`, and start
   the processes this brief names (the verifier under test inside a replica or an isolated copy; `lean` and `lake`
   under rule 9; `cp`, `diff`, `cmp`; `hdiutil` under step 4; read-only `git -C REPO …`).
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean …`, written out in full, no option before `-C`. In this
   phase git is READ-ONLY: status always as
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks status --porcelain`; otherwise only diff, log,
   ls-files, rev-parse, cat-file, show. No add, commit, stash, switch, checkout, restore, reset, clean, worktree,
   branch change, config. Never an e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare `--format=fuller`. Your
   replicas and copies contain NO `.git`.
5. NO NETWORK: no ssh, scp, curl, wget, git fetch/pull/push/clone, no package install, no toolchain download.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write. Nothing under `~/.claude` or `~/.codex` is read, listed or written; nothing under the harness's
   `tasks/` folder is opened: redirect a background command's output into a file under `A` and read that file.
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them; never a wildcard or a directory in a content command
   over `TurmiteLean/` or `TurmiteLean/Parity` (name files one by one, from `OPEN/lean_files_no_replay.txt`).
   Copying their bytes into an isolated copy by a script that displays nothing, and hashing them, is not a display.
8. In `REPO` you read, in this phase: `AGENTS.md` (in full, step 1); the files under `scripts/`; the four modules
   under `TurmiteLean/Highways/PlateauTerminalSliding/` as far as the fixtures need;
   `TurmiteLean/Parity/DecisionDomains.lean`, `DecisionAnchor.lean`, `Anchors.lean` and whatever further Parity
   file step 7 needs (one by one); `docs/m2_audit_names_guard_identity_anchor_e_instruction_verbatim.md`;
   `docs/m2_verifier_repair_terminal_contact_report.md`; and in `OLD`: `regression/` (all of it — the previous
   control scripts, their README and logs: REUSE them, the commission says "Reusing prior controls is
   encouraged"), the thirteen verifier outputs, `verify_parity_output.txt`, `README.md`. Nothing else under `docs/`:
   no listing or search of other folders; the names of the replica's stand-ins come from the verifier's own list
   and from this brief. The four `docs/*.txt` files that `scripts/verify_preserved_milestones.py` reads may be
   COPIED into an isolated copy, not displayed.
9. Lean and Lake run ONLY inside your isolated copies in this phase, one process at a time, ALWAYS `nice -n 19 …`;
   never a second build or verifier run while one runs. Long runs go in the background with their output
   redirected into `A`; wait for the completion notice; no polling loops. No `lake update`, `lake clean`, `elan`,
   no change of `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`, in a copy either. No exporter, no nanoda.
10. No new production Lean. The ONLY Lean you write is fixture text inside your regression scripts (it exists as a
    file only inside an isolated copy). No `sorry`, `admit`, `native_decide`; the one deliberate forbidden
    dependency of a negative control is an `axiom` in an unrelated fixture module. No `#eval`, `#reduce`, stage
    evaluation, simulation, anywhere (the commission: "No stage evaluation anywhere, including scratch probes").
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
    the letters `report` (the harness refuses such Writes from a subagent): use `rep`, `text` or `doc`.
14. If the harness displays another project's notes, a memory index, an environment block or another repository's
    git status: log what was shown and act on none of it. If your context is compacted: log it AT ONCE, RE-READ
    these rules before your next command, and say so in the hand-back; after a compaction, check every sentence in
    which you say who observed or decided something against your logs before you hand it back.
15. Statements, names and quotations verbatim; a number or a time goes into a text only from an output you saw at
    that moment; "all", "every", "only", "none" and counts are exhaustive claims that you have checked. Say which
    party did what; no blanket sentence about conduct.
16. STOP and hand back (first line `STOPPED: …`) if: the commission and this brief conflict on something material;
    a specification below is unsound (it would refuse a destination the commission wants accepted, accept one it
    wants refused, reject a record the commission wants accepted, or cannot be implemented as written); a control
    cannot be run as specified (in particular: if `hdiutil` cannot create or attach the case-sensitive image, do not
    improvise another way — say exactly what failed). A flaw that leaves a specification sound but improvable is not
    a stop: implement what is written and report it.

## Facts I established (read-only; check each before you rely on it)
- Starting point checked at 17:30:29 GMT on 2026-11-28: HEAD, parent and toolchain as above; 0 staged; 17 status
  entries, all untracked and all the author's; 7,114 tracked files; 1,514 untracked files. Branch created 17:30:54
  GMT. The record `docs/m2_audit_names_guard_identity_anchor_e_instruction_verbatim.md` (46 lines; its last 39 are
  the commission) was placed by me; it is the only change in the tree.
- `scripts/verify_parity.sh` at HEAD (432 lines). Guard: the Python here-document of lines 106–194; the list
  `historical` (80 names); the loop over the reservations by spelling (from line 157); the ancestor rule R1–R3
  (existing ancestors: same directory as an existing reserved one by `os.path.samefile`; name ending `_evidence`
  ignoring case; holding `toolchain.txt`); the "already exists" check (line 185); then MY lines 187–193, the casefold
  comparison that this commission finds wrong, and my header line 70. Terminal-sliding validation: lines 391–410 of
  the final block (`trecord` 391, `tname` 392–393, the ownership test by spelling at 399).
- `scripts/plateau_terminal_sliding/KernelAudit.lean` is unchanged since `e14d1e05`: inventory by defining module.
  Its statement generator takes names from source lines that BEGIN with `theorem`, `def`, … and tracks `namespace` /
  `end` lines; a line beginning `private theorem` is not matched.
- The previous controls are in `OLD/regression/`: `guard_controls.py` (replica of stand-in archives, shimmed
  `lean`/`lake`, every case against a baseline script and a script under test; 422 verifier runs in 31 s),
  `private_audit_controls.py` (isolated copy by an explicit file list with a copy-on-write clone of
  `REPO/.lake/build`; fixtures as Lean text in the script; full runs of the entry point, about 3.5 minutes each),
  `compare_v1_v2.py`, `README_regression.md`, their logs, `fixture_states/`.
- Filesystems (my probe at 17:34 GMT): the scratch volume is case-INSENSITIVE (an upper-case lookup of a new
  lower-case directory finds it). `hdiutil create -size 40m -fs "Case-sensitive APFS" -volname <name> <file.dmg>`,
  `hdiutil attach <file.dmg> -mountpoint <empty directory under SP> -nobrowse` and `hdiutil detach <mountpoint>`
  worked from my shell, without privileges; on the attached volume the upper-case lookup does NOT find the entry.
  (`hdiutil create` prints a deprecation warning; that is not an error.)
- In the repository all 80 reserved directories exist; the reserved names are lower-case ASCII; the one that does
  not end in `_evidence` is `docs/m6_collision_paper_scratch_archive`.

## SPECIFICATION N — the names of the audit records (the commission's section 2)
`scripts/plateau_terminal_sliding/KernelAudit.lean` is NOT changed; the other five stages' checks are NOT changed;
the historical output format is NOT changed. In the terminal-sliding consumer of the final Python block:
 (N1) REMOVE the ownership test by spelling (`tname`, line 399): "remove the second ownership test based on name
      spelling". The inventory alone decides which constants are audited.
 (N2) Every line is ONE complete record, the whole line: an opening `'`, the printed name, `' `, and the status
      `does not depend on any axioms` or `depends on axioms: [<payload>]`; nothing before, between or after
      ("Reject malformed or trailing text").
 (N3) The name is read in full as Lean prints it and is the record's identity ("preserving spaces inside escaped
      identifiers, punctuation and namespace spelling"): any characters, where white space may occur ONLY inside an
      escaped identifier `«…»`; a name is not empty. FIX THE GRAMMAR FROM WHAT THE REAL INVENTORY PRINTS for the
      fixtures of step 6 — observe FIRST, then write the pattern (in the previous milestone the pattern was written
      before the observation; do not repeat that) — and say in the hand-back what Lean printed for each fixture.
 (N4) The payload is parsed completely: split on `, `; every item is one of `propext`, `Classical.choice`,
      `Quot.sound`; no empty item, no repeated item, no bracket inside ("Reject … malformed or duplicate dependency
      entries, forbidden dependencies").
 (N5) No name occurs in two records; the inventory is not empty; each of the 28 required names is a record's name
      (the list unchanged, in the same order).
 The two printed lines of the stage stay as they are. A short comment says what N1–N5 check and that no test of
 the name's spelling decides membership.

## SPECIFICATION I — reservations and file-system identity (the commission's section 3)
Keep, unchanged in outcome and message: the resolution; the refusal outside `docs/` or equal to it; the refusal of
a destination that is a reserved name by its exact spelling or lies beneath one (all 80, "including exceptional
names and reservations absent on disk"); the ancestor rule R1–R3 for EXISTING ancestors; the refusal of an existing
destination (file, directory, symlink, dangling symlink); exit status 2 and the message form; every check before
`mkdir`, tools and writes; only READ-ONLY operations in the guard ("Use read-only checks in the production guard").
REPLACE my lines 187–193 (the casefold comparison) by this rule: "the reservation follows name equivalence in the
directory where the name is looked up".
  Let `first` be the component of the resolved destination directly beneath `docs/`. A reserved name `docs/NAME`
  whose spelling differs from `first` reserves the destination exactly when `first` and `NAME` would name the SAME
  ENTRY of `docs/`:
  (I1) if `docs/first` or `docs/NAME` exists (looked up without following a final link), they are the same entry
       exactly when both lookups succeed and find the same entry (device and inode). Nothing is modelled here: the
       file system itself answers.
  (I2) if NEITHER exists, the file system cannot be asked about them. Then establish BY LOOKUP how `docs/` treats
       letter case: take an existing entry of `docs/` whose name changes under a change of letter case and look
       up the case-changed spelling; `docs/` folds case exactly when that lookup finds the same entry. If it folds
       case, `first` and `NAME` are the same entry name exactly when they agree after Unicode case folding
       (`casefold`, applied after canonical decomposition — a comparison that can only over-protect); if it does
       not fold case, they are different names. If `docs/` holds no entry that can serve for the lookup, treat it
       as folding case (protect), and say so in the comment.
  When the reservation applies, refuse (exit 2, the two-line form), naming the destination as given, the resolved
  path and the reserved name. Consequences the controls must show: on a case-INSENSITIVE directory an equivalent
  spelling of a reserved name, and anything beneath it, is refused even while the reserved directory is absent; on
  a case-SENSITIVE directory a fresh case-distinct sibling of a reserved name is ACCEPTED, and so is an eligible
  child under an existing distinct ordinary parent; such a sibling acquires protection in its own right after its
  first run (R3, and R2 if its name ends in `_evidence` in any letter case — R2 stays as it is).
REPLACE my header line 70 and the comment at the code by text that states this rule exactly ("Keep the script's
usage comments consistent with its behaviour"); in doing so do not repeat the two wording faults that your
predecessor found in my lines (a path BENEATH a reserved name is refused too; not "another spelling" but an
equivalent one). Keep the diff narrow: no reformatting, no renaming, no change of any other line.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (expected: the author's 17 entries and
   `?? docs/m2_audit_names_guard_identity_anchor_e_instruction_verbatim.md`); nothing staged; `shasum -a 256` of
   `REPO/scripts/verify_parity.sh` against `OPEN/verify_parity_6a1e91bf.sh`. Start the logs.
1. Read: the commission in full; `AGENTS.md` in full; the script's guard block and final block;
   `OLD/regression/README_regression.md` and the two control scripts. Write `A/spec_check.txt`: for each sentence of
   the commission's sections 2 and 3, which clause of N / I and which control below answers it, and anything that
   answers none.
2. The repaired script, in scratch: `A/verify_parity_repaired_v1.sh`, made from `OPEN/verify_parity_6a1e91bf.sh` by
   a script of yours (exact replacements, each applying exactly once; it prints the unified diff into
   `A/verifier_diff_v1.txt`). The N pattern is written only AFTER the observation of step 5. A later version gets a
   new name and its own diff; the LAST version is the one you hand back.
3. Adapt COPIES of the previous control scripts under `A/regression/` (the originals in `OLD` are not changed). Every
   case runs against the BASELINE (`OPEN/verify_parity_6a1e91bf.sh`) and against the script under test.
4. The guard controls, on BOTH file-system modes, with the SAME cases ("Use the same cases in both modes"). Mode CI:
   a replica on the scratch volume. Mode CS: a replica on a disposable case-sensitive APFS image that your script
   creates under `A` (`hdiutil create -size 64m -fs "Case-sensitive APFS" …`), attaches at an empty directory under
   `A` (`-nobrowse`) and detaches at the end (also on failure); "Put the replica's docs/ on the filesystem under
   test": the WHOLE replica lives on the volume under test. In each mode the script first ESTABLISHES the directory's
   behaviour by a lookup in the fixture (a lower-case entry of the replica's `docs/`, looked up in upper case) and
   records it with the volume's file-system type (`diskutil info` or `mount` output for the mount point: record what
   it prints); the expectations of the letter-case cases are chosen from that observation, never from an
   assumption. ACCEPTED = exit status of the shim (97), the destination created and holding `toolchain.txt`, the shim
   log not empty. REFUSED = exit 2, the refusal on standard error, shim log EMPTY, the replica's whole tree unchanged
   (names, types, sizes, link targets, hashes). Cases, with the outcomes I expect as `baseline → repaired` in CI /
   in CS (R refused, A accepted); where you observe otherwise and can show why, record what you observe and tell
   me — do not bend the script to my table:
   - a. `docs/m6_collision_paper_scratch_archive` with its stand-in PRESENT (no `toolchain.txt` in it): root, a
     fresh child, a deeper child (`…/a/b`): CI R→R; CS R→R.
   - b. its upper-case spelling `docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE` with the stand-in present: root, child,
     deeper child: CI R→R (the root as existing, the others by R1); CS R→A for all three (at the baseline my
     casefold lines refuse them: this is the commission's finding, reproduce it).
   - c. the same six destinations with the stand-in REMOVED (the reservation absent on disk): lower case: CI R→R,
     CS R→R; upper case: CI R→R (I2), CS R→A.
   - d. CS only is different, same case in both modes: an existing ORDINARY directory
     `docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE/` (made by the fixture as a separate directory in CS; in CI the
     fixture cannot make it beside the lower-case one — record what the lookup shows) with a fresh child: CS R→A
     ("eligible children under a distinct ordinary parent"); CI R→R.
   - e. the same pattern for one reserved name that ends in `_evidence`, present and absent:
     `docs/PARITY_CERTIFICATE_EVIDENCE` root and child: CI R→R; CS root R→A; CS child with the upper-case directory
     absent R→A; and after a first accepted run into `docs/PARITY_CERTIFICATE_EVIDENCE` in CS its child is refused
     (R2, R3): the sibling's own protection.
   - f. an unlisted completed archive (`docs/m2_verifier_repair_terminal_contact_evidence` as a stand-in with
     `toolchain.txt`): root, child, deeper child, a symlink alias under `docs/`, a symlink alias outside it, dot
     segments: R→R in both modes.
   - g. an ordinary fresh sibling (`docs/fresh_run_evidence`, `docs/ordinary_parent/new_run`, a new parent chain):
     A→A in both modes.
   - h. the lifecycle in both modes: a fresh destination accepted on its first run, then the same path refused, its
     child and deeper child refused; with a `_evidence` name and with an ordinary name.
   - i. the complete previous matrix g01–g16 of `OLD/regression/guard_controls.py`, in both modes, with its
     letter-case expectations taken from the observed behaviour of the volume (in CS the previous "A → R" letter-case
     cases g07 become fresh destinations: say for each what the repaired script does and why that is right).
   - j. preserved handling: outside `docs/`, `docs` itself, an existing file, directory, symlink, a dangling
     symlink, `EVIDENCE` unset or empty: R→R with the SAME standard error from both versions, in both modes.
   Totals from the cases run, per mode: verifier runs, expectations met / not met. A companion comparison shows, per
   mode, every case whose outcome or standard error differs between the baseline and the repaired script, so that I
   can see that nothing else changed. The image is detached at the end; say what remains under `A`.
5. OBSERVATION for N (an isolated copy, as `private_audit_controls.py` builds it): append to the copy's
   `TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean`, inside its namespace, a private theorem named
   `«review anchor»` (`private theorem «review anchor» : True := True.intro`), and AFTER the namespace's `end` a
   public theorem `PaperReview.ordinaryName` that uses it (find a form that elaborates; the public name must be
   exactly `PaperReview.ordinaryName`, outside the stage's namespace; the statement generator must still produce a
   valid `#check` for it); and a module OUTSIDE the stage, imported by the copy's `Terminal.lean`, declaring
   `theorem TurmiteLean.Highways.PlateauTerminalSliding.review_foreign : True := True.intro`. Build the stage, run
   the verifier's own inventory command, and record every line that the 96 baseline records do not contain,
   EXACTLY as Lean printed it. Only then write the pattern of N3.
6. The controls for N (the commission's second paragraph of section 2), each recorded with its command, the full
   record(s) concerned and the exit status:
   - B-pub and B-priv (the reviewed failures at `6a1e91bf`): show that the BASELINE validation rejects EACH of the
     two legitimate records for its own reason — "testing them separately if one failure masks the other": the
     validation stops at the first bad line, so use two states (only the public `PaperReview.ordinaryName`, using an
     ordinarily named private theorem; only the private `«review anchor»`, used by a public theorem named in the
     stage's namespace), real inventories of each, through the baseline's own final check block (extracted byte for
     byte, as the previous script does) or through a full run of the baseline entry point.
   - R-both (FULL run of the repaired entry point in the copy): both fixtures in ONE inventory: `verify_parity:
     PASS`; the audit = the 96 baseline records plus exactly the fixture records, each ONCE, quoted in full; NO
     record for `review_foreign`; the statements = the 36 baseline blocks plus the public fixture's; the other
     eleven outputs byte-identical to the baseline's.
   - R-ordinary (stage level): the previous fixtures still pass: an ordinarily named private theorem, and a private
     definition with generated auxiliaries (`vrc_fixture_private_def` of the previous PA control): all records
     accepted.
   - R-forbidden (FULL run of the repaired entry point): an `axiom` in the unrelated module, `«review anchor»`
     proved from it, `PaperReview.ordinaryName` using `«review anchor»`: the inventory emits the records with the
     forbidden name in their payloads; the run ends non-zero in the terminal-sliding validation, quoting such a
     record; no PASS.
   - R-labelled (stage level; LABELLED copies of the genuine R-both audit, each derived file marked as derived):
     trailing text after a status; a record cut after its name; white space in a name OUTSIDE `«…»`; a payload with
     a repeated entry (`[propext, propext]`); a payload with a malformed entry (`[propext,Quot.sound]`, `[propext, ]`,
     `[sorryAx, [propext]`); an empty line; one record duplicated; one required target's record removed. Each is
     rejected by the repaired block, quoting the line or naming the target; say also what the BASELINE block does
     with each (for the record).
   Full runs: R-both and R-forbidden, one after the other, never two at once. After the controls: the repository is
   as it was (the status of rule 4; `shasum -a 256 -c` of `B/tracked.sha256`: 7,114 OK).
7. MY PROPOSED TEXT FOR THE REPORT (`OPEN/proposed_B5_B7.md`): the commission's section 4 corrects a claim of the
   report's B5 and B7 about "anchor E". Read that section; read B4, B5 and B7 of
   `docs/m2_verifier_repair_terminal_contact_report.md`; read `TurmiteLean/Parity/DecisionDomains.lean` and
   `DecisionAnchor.lean` for the exact premises of `node11_has_fossil_arc`, `node7_role_history`,
   `node11_role_history`, `node7_E_history` and `node11_E_history`. Then check my proposed replacements
   ADVERSARIALLY against the commission's section 4 sentence by sentence and against the sources: is each statement
   true and supported? does it say more than the commission allows ("Edit only the affected prose in B5 and B7";
   "Further obstruction searches and formalisation are outside this commission")? does it keep what must be kept
   (the record discrepancy at u+2; the exclusions for anchors B1–B3 and C from admissibility; the equality as the
   first unsupported implication; the verdict inconclusive for ρ = 3, ρ = 4 and ρ ≥ 5)? are the quotations exact and
   the line numbers right (run a citation check on them)? does any OTHER sentence of B5 or B7 still carry the
   corrected claim? Write `A/review_of_proposed_B5_B7.txt`: findings T-1, … each MATERIAL or WORDING, each with the
   text, what is wrong and a proposed replacement; if there is none, say so. Do NOT edit the report: I decide on
   your findings, and the edit is made in Phase 2.
8. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged; the repository's verifier still
   byte-identical to the baseline; no process of yours left running (list only your own, by pid); the image
   detached.

## Hand-back 1 (concise; I re-check everything myself)
First line `PHASE 1 COMPLETE: repaired verifier in scratch; nothing placed` or `STOPPED: …`. Then: the final repaired
script (path, sha256, lines) and its diff (added / removed; each changed block in one sentence); the records exactly
as Lean printed them for the fixtures, and the pattern you then wrote; the guard controls PER MODE (the file system
as recorded; the lookup observation; verifier runs; expectations met / not met; the cases a–e with baseline and
repaired outcomes in one table; every expectation not met, with your explanation; what differs between baseline and
repaired); the N controls one by one (what ran, expected and observed, the quoted record, the exit status); times of
the full runs; your review of my proposed text (counts; each finding in one line); every flaw you see in N or I;
every failure, rerun, breach and harness display with its clock reading — count your messages with more than one
tool call, your commands with a relative repository path and your commands with a second `cd` before you write
"none"; what you did not do. Do NOT place anything in the repository.
