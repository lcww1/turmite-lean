# Brief — M2: last visit to the top-right cell and exclusion of two support arcs — third commit brief: your reading of the corrected texts, your check of the placed tree, then the commit (ONE `git add`, ONE `git commit`)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. This brief replaces the second
commit brief; the first brief (paths, rules 1 to 16) and the briefs of Phases 2 to 5 stay in force with the changes
stated here. This brief is `INC/brief_lvs_commit_3.md`, `INC` =
`/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_commit` (read-only, eight files; the folders of the
first two attempts were renamed and are not inputs now).
`WT` = `/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean`, `EV` =
`WT/docs/m2_last_visit_support_arcs_evidence`, `A` = your scratch folder. The commission wins over every brief.

**This brief authorises exactly TWO writes, both by git, each alone in its command and alone in its message: the one
`git add` of step 1 and the one `git commit` of step 3, and only if step 0 leaves no finding and no difference.**
Nothing else that writes into the worktree or into git: no second add, no second commit, no amend, no tag, no push,
no reset, no restore, no stash, no clean-up. No network use; no Lean, Lake, verifier or driver process. ONE tool
call per message; every Bash command starts with `cd <WT> && ` (the path written out) and holds no other `cd`; git
only as `git -C <WT> ...`, with `--no-optional-locks` on every read; complete absolute paths, also in the text that
a command appends to a log; `python3 -I` always; whatever you write goes under `A`. `ORIG` stays untouchable for
you. Every clock time in this brief is GMT and of 2026-12-13. If your context is compacted, log it at once and
re-read rules 1 to 16 and this brief before the next command. If the harness refuses a tool call: stop, do not
retry in any form, and hand back.

Do not change eight files of your scratch folder whose copies are in the evidence folder: `A/c0_preflight.txt`,
`A/c0_checks.py`, `A/c0_checks_out.txt`, `A/c0d_ls_files_others.txt`, `A/c1_preflight.txt`, `A/c1_checks.py`,
`A/c1_checks_out.txt`, `A/c1d_ls_files_others.txt`. Write this attempt's scripts and outputs under new names (for
example `A/c2_checks.py`). Your four logs go on as before (append only).

## 1. What stands after the second attempt

- Your seventh hand-back arrived (record stamp 04:42:33): STOPPED at step 0b, one finding, nothing staged. My script
  audit of that part of your record: 16 tool calls (Bash 3, Read 11, Write 1 and the hand-back), no message with
  more than one call, no error-flagged result, no git mutation, your one Write under your scratch folder.
- **The finding is taken**, and your typographic remark too. Looking for sentences of the same kind I found three
  more of my own in the commit message and reworded them. `INC/session_decisions_on_finding_2.txt` has all of it,
  with the placed wording and what else is new in the texts. It is item 36 of my failures list.
- **The third placement.** I generated my inputs again, staged again and, at 04:48:34 (the `date -u` line of my
  command), copied the corrected evidence folder from my staging tree over the second-placed one with one `cp -R`.
  The report was not copied again. No file of the second placement was removed: the new tree holds every path of
  the second and 20 new ones. My comparison after it: each of the 740 placed files (the report and the 739 files of
  `EV`) is identical to its file in my staging tree and has mode 644; `EV` holds 739 files in 52 directories, no
  link; the manifest `EV/MANIFEST.sha256` has 747 lines, each matching its file, and covers exactly the 748
  untracked milestone files except itself; the record and the seven frozen source files carry their accepted
  digests. The 739 files of `EV`: your 418, your three staging records under `EV/process/subagent_staging/`, my 97
  files of `EV/nanoda/`, my 220 files under `EV/orchestrator_checks/` and `EV/process/` with the README at the top,
  and the manifest.
- The digests now:
  - the report `WT/docs/m2_last_visit_support_arcs_report.md` (unchanged):
    `dfe9620fec351b0646b18027c696951ebb17d47b07b5fe512158a93d65ab2cc3`
  - `EV/README.md` (327 lines): `737a3b3c98a7f0d22df190d35dc5572a685b539c862390500b146f33d1b78d41`
  - `EV/nanoda/README.md` (132 lines): `75f1988d8c1dcf31ec27414af9658bef33d7fcd9236c5543e88496399bed13a6`
  - `EV/process/commit_message.txt` (351 lines): `2d17873938b65796ca610bf3405ffa478aedfea0306cb1c105ccf7e5213f5bfd`
  - `EV/process/my_failures.txt` (179 lines): `3ef9a8a37ef3f5b9f00541c3791647be7c3834077a06cb93387ba8b92cfda00a`
  - `EV/MANIFEST.sha256` (747 lines): `f060b511ec0fc3c2098882ebdad5ef5d4de940069e881b3b56a1e8bbfdaa8a43`
- The worktree now: HEAD `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471` on
  `lean/m2-last-visit-two-support-arcs-2026-12-12`; nothing staged; no tracked file modified; the status has 5
  entries, all untracked: the module directory, the driver directory, the verbatim record, the report and `EV/`.
  None of the 748 paths is ignored by git.

Known to me (do not report): neither the README nor the commit message describes this third brief, your reading and
check under it or the commit itself, which follow them (the README's item 18 says so); this brief, its inputs, my
message and your hand-back of this attempt are not in `EV`, and your log lines of this attempt are not either; the
README's item 18 leaves my privacy counts on the tree of the third placement to my hand-back to the author (they
are: no path or name of an untracked file of the original checkout, no agent id, twelve strings shaped like an
e-mail address, all of them the two trailer addresses, in six files, and the one pattern match that item 16
names); the report's sentence on log texts stays as accepted; the two parentheses in a row in the nanoda README
stay; item 14 of my failures list stays as it was written, and item 36 and the commit message say what my record
shows about it.

## 2. The inputs (`INC`, eight files; their digests are in my message)

- `INC/commit_message.txt` — the message (351 lines; byte-identical to the placed `EV/process/commit_message.txt`).
  It is used as it is: do not edit it, do not add or remove a trailer, do not pass `-m`, `--author`, `--date`,
  `--amend`, `--no-verify`, `-a` or `--signoff`.
- `INC/paths_to_stage.txt` — the explicit path list (748 lines): the verbatim record, the report, the two modules,
  the five driver files and the 739 files of `EV`.
- `INC/diff_evidence_README_second_placed_to_placed.txt`, `INC/diff_nanoda_README_second_placed_to_placed.txt`,
  `INC/diff_commit_message_second_placed_to_placed.txt` and `INC/diff_my_failures_second_placed_to_placed.txt` —
  `diff -u` from the four texts as you read them in the second attempt to the texts as placed now.
- `INC/session_decisions_on_finding_2.txt` and this brief.

## Steps

0. Preflight, read-only (one command per message).
   a. `date -u`; HEAD and branch as above; the status (5 lines, as above); nothing staged
      (`git -C <WT> --no-optional-locks diff --cached --name-only` empty); `git -C <WT> --no-optional-locks diff
      --stat` empty; `shasum -a 256` of the eight files of `INC` against the digests in my message.
   b. Your reading. Read `INC/session_decisions_on_finding_2.txt` and the four diffs. Then read the placed
      `EV/process/commit_message.txt` once more, WHOLE, as it will be stored; the placed `EV/nanoda/README.md`
      WHOLE (132 lines); in the placed `EV/README.md` items 16 to 18 (lines 186 to 251) and line 307; in the placed
      `EV/process/my_failures.txt` item 31 (lines 99 to 107) and item 36 (line 161 to the end). Test every new or
      changed sentence against its source: your logs, your files and your hand-backs for a sentence about you;
      section 1 of this brief and the decisions file for a sentence about me (where you cannot check a sentence
      about me, say so in the hand-back and go on). Look in particular for any further sentence that counts or dates
      something I did more than once (twice, both, each time, before the staging) and that the texts themselves
      contradict. Every file that a new sentence cites by path is among the 748 paths. **If you find a fact error or
      have a wording remark: STOP — do not stage; hand back with the finding, numbered from 1.** A decision of mine
      that you still disagree with is not by itself a finding; say so in the hand-back, and stop only if the placed
      sentence is false or stronger than its source.
   c. The placed tree. By a script of your own under `A` (a new name), read-only on the worktree: your 418 staged
      files in place under `EV` and identical to `A/stage_2/place`; the report byte-identical to
      `A/final/main_text_v2.md`; the manifest with the sha256 above, 747 lines, every line (sha256, size, path)
      matching its file, naming every file of `EV` other than itself and, besides these, the report, the record, the
      two modules and the five driver files, and nothing else; under `EV` no link, no mode other than 644, no file
      ending in `.lean`, `.olean`, `.ilean` or `.ndjson`; `EV/process/subagent_staging/MANIFEST.txt`,
      `stage_map.tsv` and `left_out.txt` identical to `A/stage_2/MANIFEST.txt`, `A/stage_map_2.tsv` and
      `A/stage_2/left_out.txt`; under `EV/process/subagent_files_of_commit_attempt_1/` the four `c0` files identical
      to yours, and under `EV/process/subagent_files_of_commit_attempt_2/` the four `c1` files identical to yours;
      each of the eight log copies in those two folders a prefix of your log of the same name as it is when your
      script runs (say exactly what the comparison shows, and where each copy ends); the seven frozen digests and
      the record's; the six digests of section 1.
   d. The inputs. `INC/commit_message.txt` equal to the placed `EV/process/commit_message.txt` byte for byte. The
      list: 748 lines, sorted bytewise, no duplicate; every line is one of: the verbatim record, the report, one of
      the two modules, one of the five driver files, a path under `EV`; every path of the list exists in the
      worktree as a regular file and is not a link; the list is equal, sorted bytewise, to the untracked files that
      `git -C <WT> --no-optional-locks ls-files --others` (without `--exclude-standard`) prints for exactly these
      five locations, written out as five path arguments after `--`:
      `TurmiteLean/Highways/PlateauLastVisitSupportArcs`, `scripts/plateau_last_visit_support_arcs`,
      `docs/m2_last_visit_support_arcs_evidence`, `docs/m2_last_visit_support_arcs_report.md`,
      `docs/m2_last_visit_support_arcs_instruction_verbatim.md` (these five relative arguments are prescribed by
      this brief).
   If anything differs in a, c or d: STOP.
1. THE ADD — alone in its command and alone in its message:
   `cd /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean && git -C /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean add --pathspec-from-file=/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_commit/paths_to_stage.txt`
2. Read-only: `git -C <WT> --no-optional-locks diff --cached --name-status` into a file under `A` — exactly 748
   entries, every one `A`, the same set as the list (compare by script); the status shows nothing unstaged and
   nothing untracked. If anything differs: STOP — do not unstage, do not commit; hand back.
3. THE COMMIT — alone in its command and alone in its message:
   `cd /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean && git -C /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean commit -F /private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_commit/commit_message.txt`
   If git refuses or anything stops it: STOP and hand back with the exact text; do not retry in another form.
4. Read-only, one command per message: `git -C <WT> rev-parse HEAD` and `HEAD^`; `git -C <WT> rev-list --parents
   -n 1 HEAD` (one parent); `git -C <WT> log -1 --format='%H %cI %an %s'` (no e-mail placeholder); the status
   (expected: no line; log the count); `git -C <WT> --no-optional-locks diff-tree --no-commit-id --name-status -r
   HEAD | cut -c1 | sort | uniq -c` (expected: 748 `A`); the stored message compared byte for byte with
   `INC/commit_message.txt` (`git -C <WT> log -1 --format=%B` may differ by one trailing line break: say exactly
   what the comparison shows); `git -C <WT> branch -r --contains HEAD` (expected: nothing);
   `git -C <WT> log -1 --format=%D` (expected: the branch and no tag).

After step 3 you do NOTHING else that writes: no second commit, no amend, no tag, no push, no clean-up in the
worktree. If something is wrong after the commit, report it; do not repair it.

## Hand-back (short)

First line `COMMIT MADE: <full hash>` or `STOPPED: ...`. Then: your reading of step 0b (what you read, what you
could not check, and "no finding" or the finding); the results of steps 0a, 0c and 0d; the two git writes with
their clock readings; the parent; the counts of step 2 and step 4; the message comparison; the final status
(count); every failure, breach and harness display with its dated clock reading, with your three counts (messages
with more than one tool call; commands with a relative repository path other than the five prescribed arguments;
commands with a second `cd`); whether your context was compacted; what you did not do (no push, no tag, no amend,
no other git write).
