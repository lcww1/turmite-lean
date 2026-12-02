# Brief — M2: nested archive symlinks; corrections to the K and anchor E paper — the commit phase (your independent check of the placed tree; the ONE local commit)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. All earlier briefs stay in
force with the changes stated here. This brief is `SP/nsc_inputs_commit/brief_nsc_commit.md` (read-only); it was
written before the placement, so the figures of the placement are in my message, not here. The commission wins over
every brief: "Commit explicit paths locally. Report the full commit and parent, changed paths, control outcomes
on each volume, five-file comparison, paper corrections and any unverified item. Leave push, tag and amend
outside this commission."

Nothing here authorises a push, a tag, an amend, a second commit, a branch operation, a stash, a reset, a restore,
a removal or change of any file, or any network use. No Lean, no Lake, no verifier, no control run.

## What I did before this phase
I placed, by script, into the repository: your final staged tree (`A/stage_final/place/…`), my own staged tree (its
manifest is the file `MANIFEST.txt` named in my message), the report (your frozen final version) and
`MANIFEST.sha256`; and I checked the placed tree with my script. My message gives: the folder `CF` with
`paths_to_stage.txt` (one repository-relative path per line: every path the commit is to hold) and
`commit_message.txt`; the digests of both; the counts.

## Rule changes for this phase
- Git is read-only EXCEPT the two commands of steps 3 and 5, each alone in its own Bash command and its own
  message, exactly as written there (with `REPO` and `CF` written out as absolute paths).
- You write no file under `REPO`. You write under `A/commit/` (new) and your log files.

## Steps
1. Preflight, read-only: `date -u`; HEAD is `c03ea00f83c2d42f44735a39f07b6981ace8e0c4` on
   `lean/m2-nested-archive-symlinks-k-anchor-e-corrections-2026-12-02`; nothing staged; the status into `A/private/`
   (counts only: expected 21 entries — the author's 17, the modified script, and three untracked entries of this
   milestone: the record, the report, the evidence folder).
2. YOUR INDEPENDENT CHECK of the placed tree, read-only, by your own script (`A/commit/check_placed.py`), output
   into `A/commit/check_placed_out.txt`:
   a. every line of `A/stage_final/last_map.tsv`: the placed file exists, is a regular file of mode 644 and equals
      its scratch source byte for byte (the report line included);
   b. every line of my `MANIFEST.txt`: the placed file exists and has that sha256 and size;
   c. the evidence folder holds exactly: your files, my files, and `MANIFEST.sha256` — nothing else; no link; no
      directory other than mode 755; no file ending in `.lean`, `.olean`, `.ilean`, `.ndjson`, `.dmg`, `.sh`; no
      `.DS_Store`; no empty file; no path with a space;
   d. `MANIFEST.sha256`: one line per other evidence file (sha256, size, path relative to the evidence folder),
      sorted by path, every line true, covering exactly the other files;
   e. `focused/` holds exactly the five files, equal to `SP/nsc_run/focused_out` and to `OPEN/base_focused/`;
   f. `paths_to_stage.txt` equals: the evidence files, the report, the record and the one script — no other path,
      no path inside any other directory of `docs/`;
   g. the privacy check over every path of `paths_to_stage.txt` (your `privacy_check.py`, adapted to read the
      placed files): occurrences of the exact path of an untracked file of the author, 0; lines beginning with
      `?? `: ONLY the exact line of this milestone's own record,
      `?? docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md`, one in each of my
      state-check outputs under `process/session/` (my message gives their number and names); any other such
      line, or any other count: STOP;
   h. the placed script still has sha256 `8fc29649bba6bc778f36d3669d2d09c6a7c0866bc202957c2fdd82b5730edb9f`;
      `git diff --stat` names it alone; `shasum -a 256 -c` of `B/tracked.sha256` (output into `A/private/`): every
      line OK except that script; `B/archives_tracked.sha256`: every line OK; `B/untracked.sha256` (output into
      `A/private/` only): every line OK;
   i. `commit_message.txt`: its digest as in my message; its last four lines are the standing formula; read it once
      more — is every sentence true NOW (the session placed the files; you checked the placed tree; you are about
      to make this commit)?
   If any item fails: STOP and hand back; stage nothing.
3. Staging, ONE command, alone:
   `cd /Users/liamwelsh/Claude/turmite-lean && git -C REPO add --pathspec-from-file=CF/paths_to_stage.txt`
4. Read-only: `git -C REPO diff --cached --name-status --no-renames` into `A/commit/staged.txt`: the set of paths
   equals `paths_to_stage.txt`; every letter is `A` except `M` for the one script; nothing else is staged; the
   status now shows the author's 17 entries as the only unstaged or untracked ones. If not: STOP and hand back with
   the staged state AS IT IS (no unstaging by you).
5. The commit, ONE command, alone:
   `cd /Users/liamwelsh/Claude/turmite-lean && git -C REPO commit -F CF/commit_message.txt`
   No other option (no `-a`, no `--amend`, no `-n`, no `-s`, no `--author`, no `--date`).
6. Read-only: the full hash (`git -C REPO rev-parse HEAD`); its one parent (expect the base commit); `git -C REPO
   cat-file commit HEAD` — the message equals `commit_message.txt` byte for byte up to trailing newlines; `git -C
   REPO diff-tree --no-commit-id --name-status -r --no-renames HEAD`: the same set as step 4; the status after the
   commit: the author's 17 entries and nothing else; no remote ref contains HEAD; the tag count is unchanged (4);
   the branch count is unchanged (102).
After step 5 NOTHING is changed, whatever step 6 finds: report it.

## Hand-back (final message; concise)
First line `COMMIT PHASE COMPLETE: one local commit <full hash>, parent c03ea00f…; nothing pushed, nothing tagged`
or `STOPPED: ...` (say whether anything is staged). Then: the preflight; step 2 item by item (a to i) with its
counts; the staged set (count, letters); the commit (hash, parent, the comparison of the message, the count of
paths by letter); the status after; every failure, breach and harness display with its clock reading — count your
messages with more than one tool call, your commands with a relative repository path and your commands with a
second `cd` before you write "none"; whether your context was compacted; what you did NOT do; and anything of this
milestone that you consider UNVERIFIED.
