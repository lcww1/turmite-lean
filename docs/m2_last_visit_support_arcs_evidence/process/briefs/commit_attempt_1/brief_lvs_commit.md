# Brief — M2: last visit to the top-right cell and exclusion of two support arcs — your reading of the corrected texts, your check of the placed tree, then the commit (ONE `git add`, ONE `git commit`)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules
1 to 16) and the briefs of Phases 2 to 5 stay in force with the changes stated here. This brief is
`INC/brief_lvs_commit.md`, `INC` = `/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_commit` (read-only, eight files).
`WT` = `/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean`, `EV` =
`WT/docs/m2_last_visit_support_arcs_evidence`, `A` = your scratch folder. The commission wins over every brief.

**This brief authorises exactly TWO writes, both by git, each alone in its command and alone in its message: the one
`git add` of step 1 and the one `git commit` of step 3, and only if step 0 leaves no finding and no difference.**
Nothing else that writes into the worktree or into git: no second add, no second commit, no amend, no tag, no push,
no reset, no restore, no stash, no clean-up. No network use; no Lean, Lake, verifier or driver process. ONE tool
call per message; every Bash command starts with `cd <WT> && ` (the path written out) and holds no other `cd`; git
only as `git -C <WT> ...`, with `--no-optional-locks` on every read; complete absolute paths, also in the text that
a command appends to a log; `python3 -I` always; whatever you write goes under `A`. `ORIG` stays untouchable for
you. Every clock time in this brief is GMT and carries its date. If your context is compacted, log it at once and
re-read rules 1 to 16 and this brief before the next command. If the harness refuses a tool call: stop, do not
retry in any form, and hand back.

## 1. What stands after Phase 5

- Your hand-back 5 arrived (record stamp 2026-12-13T03:55:14). My script audit of your Phase 5 record: 81 tool calls
  (Bash 28, Edit 25, Read 19, Write 8 and the hand-back), no message with more than one call, one error-flagged
  result (03:22:59), every Write and Edit under your scratch folder, no Read under my review folders.
- **The second version is accepted as the report.** My citation check found all 109 tagged quotations in the named
  lines of their sources, the commission tags as lines of the record; my declaration-citation check found the name
  in the cited line for all 57 citations; my mechanical text check passed; I read the 22 hunks between the two
  versions (commission tags set aside) against the twelve findings and against section 3 of your hand-back. Your
  clause on finding 3 stays. Your correction of the Phase 1 count (ten for nine) and your Phase 4 additions stay.
- **Your final staging tree is accepted:** 418 files, 415 identical to their sources and the three grown logs
  prefixes of theirs, your manifest matching 418 of 418, my privacy counts 0 in each of six keys.
- **Your remarks on my three texts:** `INC/session_decisions_on_reading.txt` has my decision on each, in your
  order. All are taken but two (the word "prescribed" for c, which is the commission's: line 24 of the record; the
  attribution trailer, which is the programme's standing formula). What your reading found is item 32 of my failures
  list; items 31 and 33 are two slips of my own that my checks found.
- **The placement.** On 2026-12-13 at 04:07:16 I copied the evidence folder from my staging tree into the worktree
  with one `cp -R -n`, and at 04:07:20 the report with one `cp -n` (the `date -u` lines of my two commands). My
  comparison after it: each of the 699 placed files is identical to its file in my staging tree and has mode 644;
  `EV` holds 698 files in 48 directories, no link; the manifest `EV/MANIFEST.sha256` has 706 lines, each matching
  its file, and covers exactly the 707 untracked milestone files except itself; the record and the seven frozen
  source files carry their accepted digests. The 698 files of `EV`: your 418, your three staging records under
  `EV/process/subagent_staging/`, my 97 files of `EV/nanoda/`, my 179 files under `EV/orchestrator_checks/` and
  `EV/process/` with the README at the top, and the manifest.
- The digests now:
  - the report `WT/docs/m2_last_visit_support_arcs_report.md`:
    `dfe9620fec351b0646b18027c696951ebb17d47b07b5fe512158a93d65ab2cc3` (your second version, 1,070 lines)
  - `EV/README.md` (284 lines): `b8011d591b7c6c3b68734b637a10987c29d2011c58f9d9339ca6d0aaf5fd4682`
  - `EV/nanoda/README.md` (131 lines): `fbbcfb36c5a62dc2a2192408159187c766054487abba14e027ada2d3354e3bd7`
  - `EV/process/commit_message.txt` (313 lines): `05066f996d5a4fc01944ac7eb75ceecfe18c69daa9408184ff9eb274f093f272`
  - `EV/process/my_failures.txt` (136 lines): `4573caa84a24d08fc42bddebeeadc5a22e15a2726af2b61729936c9d7cfeaaf3`
  - `EV/MANIFEST.sha256` (706 lines): `b7eea540f9e864ee44f256593179863da32989ddd2f8123ae8c747d9aa2674e0`
- The worktree now: HEAD `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471` on
  `lean/m2-last-visit-two-support-arcs-2026-12-12`; nothing staged; no tracked file modified; the status has 5
  entries, all untracked: the module directory, the driver directory, the verbatim record, the report and `EV/`.
  No hook is configured (no file without the suffix `.sample` in the hooks folder; no `core.hooksPath`).

Known to me (do not report): neither the README nor the commit message describes your reading of step 0b, your
check of the placed tree or the commit itself, which follow them (the README's item 16 says so); this brief, its
inputs, my message and your hand-back of this phase are not in `EV`; the README's item 16 gives my privacy counts
on a staging tree that I set aside and staged again (item 33 of my failures list); the counts on the placed tree
are the same and go into my hand-back to the author.

## 2. The inputs (`INC`, eight files; their digests are in my message)

- `INC/commit_message.txt` — the message (313 lines; byte-identical to the placed `EV/process/commit_message.txt`).
  It is used as it is: do not edit it, do not add or remove a trailer, do not pass `-m`, `--author`, `--date`,
  `--amend`, `--no-verify`, `-a` or `--signoff`.
- `INC/paths_to_stage.txt` — the explicit path list (707 lines): the verbatim record, the report, the two modules,
  the five driver files and the 698 files of `EV`.
- `INC/diff_evidence_README_reading_copy_to_placed.txt`, `INC/diff_nanoda_README_reading_copy_to_placed.txt`,
  `INC/diff_commit_message_reading_copy_to_placed.txt` and `INC/diff_my_failures_phase5_copy_to_placed.txt` —
  `diff -u` from the four texts as you read them in Phase 5 to the texts as placed.
- `INC/session_decisions_on_reading.txt` and this brief.

## Steps

0. Preflight, read-only (one command per message).
   a. `date -u`; HEAD and branch as above; the status (5 lines, as above); nothing staged
      (`git -C <WT> --no-optional-locks diff --cached --name-only` empty); `git -C <WT> --no-optional-locks diff
      --stat` empty; `shasum -a 256` of the eight files of `INC` against the digests in my message.
   b. Your reading. Read `INC/session_decisions_on_reading.txt` and the four diffs. Then read the placed
      `EV/process/commit_message.txt` once more, WHOLE, as it will be stored; in the placed `EV/README.md` lines 37 to
      49, items 13 to 16 (lines 159 to 209), and lines 210 to 284; in the placed `EV/nanoda/README.md` the hunks of
      its diff; in the placed `EV/process/my_failures.txt` items 31 to 33 (line 99 to the end). Test every new or
      changed sentence against its source: your logs and your hand-back 5 for a sentence about you; section 1 of
      this brief for a sentence about me (where you cannot check a sentence about me, say so in the hand-back and
      go on). Every file that a new sentence cites by path is among the 707 paths. **If you find a fact error or
      have a wording remark: STOP — do not stage; hand back with the finding, numbered from 1.** A decision of mine
      in the decisions file that you still disagree with is not by itself a finding; say so in the hand-back, and
      stop only if the placed sentence is false or stronger than its source.
   c. The placed tree. By a script of your own under `A`, read-only on the worktree: your 418 staged files in
      place under `EV` and identical to `A/stage_2/place`; the report byte-identical to `A/final/main_text_v2.md`;
      the manifest with the sha256 above, 706 lines, every line (sha256, size, path) matching its file, naming
      every file of `EV` other than itself and, besides these, the report, the record, the two modules and the five
      driver files, and nothing else; under `EV` no link, no mode other than 644, no file ending in `.lean`,
      `.olean`, `.ilean` or `.ndjson`; `EV/process/subagent_staging/MANIFEST.txt`, `stage_map.tsv` and
      `left_out.txt` identical to `A/stage_2/MANIFEST.txt`, `A/stage_map_2.tsv` and `A/stage_2/left_out.txt`; the
      seven frozen digests and the record's; the six digests of section 1.
   d. The inputs. `INC/commit_message.txt` equal to the placed `EV/process/commit_message.txt` byte for byte. The
      list: 707 lines, sorted bytewise, no duplicate; every line is one of: the verbatim record, the report, one of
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
2. Read-only: `git -C <WT> --no-optional-locks diff --cached --name-status` into a file under `A` — exactly 707
   entries, every one `A`, the same set as the list (compare by script); the status shows nothing unstaged and
   nothing untracked. If anything differs: STOP — do not unstage, do not commit; hand back.
3. THE COMMIT — alone in its command and alone in its message:
   `cd /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean && git -C /Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean commit -F /private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_commit/commit_message.txt`
   If git refuses or anything stops it: STOP and hand back with the exact text; do not retry in another form.
4. Read-only, one command per message: `git -C <WT> rev-parse HEAD` and `HEAD^`; `git -C <WT> rev-list --parents
   -n 1 HEAD` (one parent); `git -C <WT> log -1 --format='%H %cI %an %s'` (no e-mail placeholder); the status
   (expected: no line; log the count); `git -C <WT> --no-optional-locks diff-tree --no-commit-id --name-status -r
   HEAD | cut -c1 | sort | uniq -c` (expected: 707 `A`); the stored message compared byte for byte with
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
