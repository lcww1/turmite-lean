# Brief — M2: nested archive symlinks; corrections to the K and anchor E paper — the commit phase (your independent check of the placed tree and of the commit message's paragraph 5; the ONE local commit)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. All earlier briefs stay in
force with the changes stated here. This brief is `SP/nsc_inputs_commit/brief_nsc_commit.md` (read-only); it was
written before the placement, so the figures of the placement are in my message and in the files of `CF`, not here.
The commission wins over every brief: "Commit explicit paths locally. Report the full commit and parent, changed
paths, control outcomes on each volume, five-file comparison, paper corrections and any unverified item. Leave
push, tag and amend outside this commission."

Nothing here authorises a push, a tag, an amend, a second commit, a branch operation, a stash, a reset, a restore,
a removal or change of any file, or any network use. No Lean, no Lake, no verifier, no control run.

## What I did before this phase
1. I placed, by script, into the repository: your last staged tree (`A/stage_p4/place/…`), my own staged tree (its
   manifest is the file `MANIFEST.txt` named in my message), the report (the source on the report line of
   `A/stage_p4/last_map.tsv`) and `MANIFEST.sha256`; and I checked the placed tree with my script.
2. I compared the PLACED WORKING TREE with the parent by Git path, mode and blob, before anything was staged (my
   script `compare_placed_nsc.py`: `git ls-tree -r` of the parent; `git hash-object` without `-w` for every
   inherited path and every new path, so no object was written), ran my state check, and recomputed the count and
   the digest of the author's untracked files.
3. From the outputs of 1 and 2 I completed paragraph 5 of the commit message. The message is NOT among the placed
   files.
4. The evidence README is in its fourth version and the commit message was written from its fourth version:
   both apply the six findings of your second reading (U-1 to U-6). You have not read these versions.
`CF` = `SP/nsc_commit_files` holds: `paths_to_stage.txt` (one repository-relative path per line: every path the
commit is to hold), `commit_message.txt`, `compare_placed_output.txt` (the output of my comparison),
`prospective_entries.tsv` (one line per path that is new or differs from the parent: mode, blob id, path — what
the commit is to hold), and the two line diffs `readme_v3_v4.diff` and `message_v3_final.diff` (what changed
since the versions you read). My message gives their digests and the counts.

## From my audit of your Phase P4 record
Your P4 hand-back counts one message with more than one tool call (B13). The record has two: 22:50:45 UTC, two
Read calls in one message (the first brief and the paper brief), right after the compaction of 22:50:14; and
23:08:49 UTC, two Edit calls (your B13). Log the first in `conduct.txt` now, with the time you log it. One tool
call per message holds in this phase too, and most of all right after a compaction.

## Rule changes for this phase
- Git is read-only EXCEPT the two commands of steps 3 and 5, each alone in its own Bash command and its own
  message, exactly as written there (with `REPO` and `CF` written out as absolute paths).
- For this phase the read-only git commands of rule 4 of the first brief (status with `--no-optional-locks`,
  diff, log, ls-files, rev-parse, cat-file, show) are extended by three: `git -C REPO ls-tree -r <commit>`,
  `git -C REPO hash-object` WITHOUT `-w` (it then writes no object; `--stdin-paths` is allowed, the paths given
  absolute), and `git -C REPO diff-tree`. Every `git diff` of this phase carries `--no-optional-locks` directly
  after `-C REPO` (a plain `git diff` may rewrite the index's stat data). No `git write-tree`, no
  `git update-index`, no `git status` without `--no-optional-locks`.
- `paths_to_stage.txt` holds repository-relative paths; `git -C REPO add --pathspec-from-file=` reads them
  relative to `REPO`. This is the one exception to "pathspecs given to git are absolute".
- You write no file under `REPO`. You write under `A/commit/` (new) and your log files.

## Steps
1. Preflight, read-only: `date -u`; HEAD is `c03ea00f83c2d42f44735a39f07b6981ace8e0c4` on
   `lean/m2-nested-archive-symlinks-k-anchor-e-corrections-2026-12-02`; nothing staged; the status into `A/private/`
   (counts only: expected 21 entries — the author's 17, the modified script, and three untracked entries of this
   milestone: the record, the report, the evidence folder).
2. YOUR INDEPENDENT CHECK, read-only, by your own script or scripts under `A/commit/` (do not run mine), output
   into `A/commit/check_placed_out.txt`:
   a. every line of `A/stage_p4/last_map.tsv`: the placed file exists, is a regular file of mode 644 and equals
      its scratch source byte for byte (the report line included);
   b. every line of my `MANIFEST.txt`: the placed file exists and has that sha256 and size;
   c. the evidence folder holds exactly: your files, my files, and `MANIFEST.sha256` — nothing else; no link; no
      directory other than mode 755; no file ending in `.lean`, `.olean`, `.ilean`, `.ndjson`, `.dmg`, `.sh`; no
      `.DS_Store`; no empty file; no path with a space; no file named `commit_message.txt`;
   d. `MANIFEST.sha256`: one line per other evidence file (sha256, size, path relative to the evidence folder),
      sorted by path, every line true, covering exactly the other files;
   e. `focused/` holds exactly the five files, equal to `SP/nsc_run/focused_out` and to `OPEN/base_focused/`;
   f. `paths_to_stage.txt` equals: the evidence files, the report, the record and the one script — no other path,
      no path inside any other directory of `docs/`;
   g. the privacy check over every path of `paths_to_stage.txt` (your `privacy_check.py`, adapted to read the
      placed files): occurrences of the exact path of an untracked file of the author, 0; lines beginning with
      `?? `: ONLY the exact line of this milestone's own record,
      `?? docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md`, in my state-check
      outputs under `process/session/` (my message gives their number and names); any other such line, or any
      other count: STOP;
   h. THE COMPARISON WITH THE PARENT, by Git path, mode and blob, made by YOUR OWN script: for every path of
      `git -C REPO ls-tree -r c03ea00f83c2d42f44735a39f07b6981ace8e0c4` and every path of `paths_to_stage.txt`,
      the Git mode of the file on disk and the blob id that `git add` would store (`git -C REPO hash-object`
      without `-w`), against the parent's entry. Expected: exactly one inherited path differs — the script,
      mode 100644 on both sides, blob `6d086d941c406792abc5f8c7059333990132ee20` to
      `ceb127cfe17b08f06be7ea08f3981569c935b7fc`, its sha256 still
      `8fc29649bba6bc778f36d3669d2d09c6a7c0866bc202957c2fdd82b5730edb9f`; no inherited path is missing; every
      other path of the list is new and of mode 100644; no new path lies inside one of the 110 earlier archive
      directories (take them from `B/archives_tracked.sha256`); the 8,107 archive files, the files under
      `docs/m6_*`, every `*.lean`, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` are among the
      unchanged. Then compare YOUR list of new and differing entries (mode, blob id, path) with
      `CF/prospective_entries.tsv`: identical as sets, or STOP;
   i. the author's untracked files, by `B/untracked.sha256` (output into `A/private/` only): the count of lines
      that verify; and the count now of untracked files under the author's two prefixes (count only);
   j. `commit_message.txt`: its digest as in my message; its last four lines are the standing formula; no file of
      the evidence folder is a copy of it;
   l. THE README'S PATHS (your finding U-1): in the placed `README.md` of the evidence folder, every name in
      backticks that begins with `guard/`, `focused/`, `focused_run/`, `paper/` or `process/`, and
      `MANIFEST.sha256`, exists in the placed evidence folder at exactly that path (a name ending in `/` is a
      directory); every name in backticks that begins with `scripts/` or `docs/` exists in the repository at that
      path. Then read `CF/readme_v3_v4.diff` once: a FACT error in a changed passage is a STOP (I replace the
      README and the manifest and redo my checks before anything is staged); a WORDING remark goes into your
      hand-back and does not stop the commit.
   k. PARAGRAPH 5 OF THE COMMIT MESSAGE, sentence by sentence, against YOUR OWN results of a to i: every number,
      every hash, every "no", every "all". Then the whole message once more: is every sentence true NOW (the
      session placed the files; you checked the placed tree; you are about to make this commit)? The sentences
      about what you do next (the staging, the comparison of the index, the commit made only if both comparisons
      agree) become true by steps 3 and 4: check that the procedure below makes them true.
   If any item fails, or any sentence of the message disagrees with your results: STOP and hand back; stage
   nothing. Do not edit the message; I correct it and send it again.
3. Staging, ONE command, alone:
   `cd /Users/liamwelsh/Claude/turmite-lean && git -C REPO add --pathspec-from-file=CF/paths_to_stage.txt`
4. Read-only: `git -C REPO --no-optional-locks diff --cached --raw --no-renames --no-abbrev c03ea00f83c2d42f44735a39f07b6981ace8e0c4`
   into `A/commit/staged_raw.txt`: the set of paths equals `paths_to_stage.txt`; every letter is `A` except `M`
   for the one script; every staged entry's mode and blob id equal your own list of step 2h and
   `CF/prospective_entries.tsv`; nothing else is staged; the status now shows the author's 17 entries as the only
   unstaged or untracked ones. If not: STOP and hand back with the staged state AS IT IS (no unstaging by you).
5. The commit, ONE command, alone:
   `cd /Users/liamwelsh/Claude/turmite-lean && git -C REPO commit -F CF/commit_message.txt`
   No other option (no `-a`, no `--amend`, no `-n`, no `-s`, no `--author`, no `--date`).
6. Read-only: the full hash (`git -C REPO rev-parse HEAD`); its one parent (expect the base commit); `git -C REPO
   cat-file commit HEAD` — the message equals `commit_message.txt` byte for byte up to trailing newlines; `git -C
   REPO diff-tree -r --no-renames --no-abbrev c03ea00f83c2d42f44735a39f07b6981ace8e0c4 HEAD`: the same entries
   (letter, modes, blob ids, paths) as step 4; the status after the commit: the author's 17 entries and nothing
   else; no remote ref contains HEAD; the tag count is unchanged (4); the branch count is unchanged (102).
After step 5 NOTHING is changed, whatever step 6 finds: report it.

## Hand-back (final message; concise)
First line `COMMIT PHASE COMPLETE: one local commit <full hash>, parent c03ea00f…; nothing pushed, nothing tagged`
or `STOPPED: ...` (say whether anything is staged). Then: the preflight; step 2 item by item (a to l) with its
counts — for k, each sentence of paragraph 5 with the result of yours that supports it; the staged set (count,
letters, the comparison of modes and blob ids); the commit (hash, parent, the comparison of the message, the
count of paths by letter); the status after; every failure, breach and harness display with its clock reading —
count your messages with more than one tool call, your commands with a relative repository path and your commands
with a second `cd` before you write "none"; whether your context was compacted; what you did NOT do; and anything
of this milestone that you consider UNVERIFIED.
