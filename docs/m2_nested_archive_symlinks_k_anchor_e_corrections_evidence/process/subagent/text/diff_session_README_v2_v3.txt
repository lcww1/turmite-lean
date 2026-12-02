8,12c8,15
< Opus 5.5, max effort). Paths below are relative to this folder. The files were placed by the session, by script,
< from two trees staged in scratch (the subagent's and its own). The process files are snapshots taken before the
< placement; what happened afterwards (the placement, the subagent's check of the placed tree, the commit) is in the
< commit message and in the session's hand-back to the author. Every inherited report and evidence folder, the
< previous milestone's among them, is frozen: nothing in this folder replaces a file there.
---
> Opus 5.5, max effort). In the list below a path is relative to this folder, and a name in a nested bullet to its
> parent bullet's folder; a path that begins with `scripts/` or `docs/` is a repository path. The files were placed
> by the session, by script, from two trees staged in scratch (the subagent's and its own). The process files are
> snapshots taken before the placement. What happened afterwards is in the commit message (the placement and the
> checks between it and the commit; the message is completed after those checks, so this folder holds no copy of it)
> and in the session's hand-back to the author (the comparison of the finished commit with its parent, and the
> audits of the last phases). Every inherited report and evidence folder, the previous milestone's among them, is
> frozen: nothing in this folder replaces a file there.
23c26,27
<     limits as they now stand, and the cost of the discovery walk.
---
>     limits, and the cost of the discovery walk; `c3_anchors_v4.txt` and `c3_cited_lines_v4.txt` hold the lines of
>     v4 that it cites. Its limit L2 is stated more broadly than in the report's section A6, which amends it.
25,26c29,30
<     v4, the placed bytes), their differences, the static checks with their scripts, and the scripts, parts files and logs that
<     built the candidates. Shell scripts are stored with the added suffix `.txt`.
---
>     v4, the placed bytes), their differences, the static checks with their scripts, and the scripts, parts files
>     and logs that built the candidates. Shell scripts are stored with the added suffix `.txt`.
30,34c34,40
<     injected faults and the traced lookups), the tables derived from them, `commands_run.txt` (the command lines as they
<     were run) and a README; `controls/earlier_runs/` holds the smoke run r9. Every control ran the actual entry
<     point (the previous script or a candidate) in a disposable replica with `lean` and `lake` shims first on
<     PATH; none ran Lean or Lake, none ran a script inside the repository itself, and none touched a real archive.
<     The inherited control that records the gap, K17.N2, is in the previous milestone's evidence
---
>     injected faults and the traced lookups), the tables derived from them, `commands_run.txt` (the command lines
>     as they were run) and a README. `controls/earlier_runs/` holds the console, the summary and the invocation of
>     the smoke run r9 (the new group only, on the case-sensitive image, with the first harness and candidate v3);
>     its per-case logs are not placed. Every control ran the actual entry point (the previous script or a
>     candidate) in a disposable replica with `lean` and `lake` shims first on PATH; none ran Lean or Lake, none ran
>     a script inside the repository itself, and none touched a real archive. The inherited control that records
>     the gap, K17.N2, is in the previous milestone's evidence
45,48c51,55
< - `focused_run/` — the run's captured output, its start and end, the record of the placement of the script, the
<   difference of the captured output from the previous run's, and the session's own byte comparison of the five
<   files (`session_cmp_of_five_outputs.txt`; an earlier record with a wrong count of signature heads is kept beside
<   it under a name that says so).
---
> - `focused_run/` — the run's captured output, its start and end, the record of the placement of the script in
>   the repository with the script that made it (`place_v4.py`, run by the subagent after the session had accepted
>   v4), the difference of the captured output from the previous run's, and the session's own byte comparison of
>   the five files (`session_cmp_of_five_outputs.txt`; an earlier record with a wrong count of signature heads is
>   kept beside it under a name that says so).
52,56c59,68
<   Part B of the report. Its new statements are paper results; nothing in this folder is kernel-checked.
< - `process/` — how the work went: `process/session/` (the session's briefs, messages, clock, failure list, its
<   starting-point figures, its decision on the harness refusal of the paper phase, script audits of the subagent's record, state checks and the
<   scripts that made them) and `process/subagent/` (a snapshot of the subagent's logs — its `README.txt` gives the
<   time, and the logs go on — and `text/`, the versions of the report with their checks).
---
>   Part B of the report. Its new statements are paper results; nothing in `paper/` is kernel-checked.
> - `process/` — how the work went.
>   - `process/session/`: the session's briefs with the files it handed over, its messages to the subagent, its
>     clock, its failure list, its decision on the harness refusal of the paper phase, its script audits of the
>     subagent's record, its state checks, the earlier versions of this README and of the commit message, and the
>     scripts that made these files.
>   - `process/subagent/`: a snapshot of the subagent's logs (its `README.txt` gives the time; the logs go on), the
>     two hdiutil records taken before and after the control runs, and `text/`: the versions of the report with
>     their checks, change lists and line diffs, and the subagent's readings of the session's two texts with their
>     check scripts and outputs.
62a75
> - The commit message. It is the commit's own; its earlier versions are in `process/session/`.
70,79c83,98
< A refusal in the control results means: exit status 2, a diagnostic on standard error, an empty standard output,
< no call of a shim, and an unchanged fixture tree; a refusal of the repaired guard is exactly its two lines (the
< diagnostic with the expected class and "Nothing was created, built or written."). An acceptance means: the
< destination was created, both streams stayed empty, the shim log holds exactly its two calls, and the driver ended
< with the shim's own status 97. `ACTUAL` cases use the real file system of the image; `SIMULATED` cases inject a
< labelled fault into one lookup of the guard, or put a fake `python3` first on PATH; `TRACED` cases run the guard
< under the tracing runner with no fault injected and compare what it listed with the directories that physically
< lie under the replica's `docs/`. The limits of the guard, and the reading question put to the author (an archive
< name that can be reached only through a directory link is recognised only by its marker), are in the report,
< section A6.
---
> A refusal by the guard program means: exit status 2; on standard error exactly two lines, the diagnostic with the
> expected class and a line ending "Nothing was created, built or written."; an empty standard output; no call of a
> shim; an unchanged fixture tree. Of the refusals of the repaired script, 386 of 390 on the case-sensitive image
> and 390 of 394 on the case-insensitive one have that form. The four others on each volume are not the guard
> program's: K14.unset, K14.empty and K14.outside-repository-root are one-line checks of the driver itself, and in
> the simulated race K16.S14 a fake `python3` creates the destination once the guard has accepted it, so that the
> exclusive mkdir fails (mkdir's error and the driver's line; the entry the fake created is the one change of the
> tree). An acceptance means: the destination was created, both streams stayed empty, the shim log holds exactly its
> two calls, and the driver ended with the shim's own status 97. `ACTUAL` cases use the real file system of the
> image. `SIMULATED` cases inject a labelled fault into a lookup of the guard (two faults in K16.S9c and S9d) or a
> too old interpreter version (K16.S16), or put a fake `python3` first on PATH (K16.S11b to S11e, S14). `TRACED`
> cases run the guard under the tracing runner with no fault injected and compare what it listed with the
> directories that physically lie under the replica's `docs/`. The limits of the guard are in the report, section
> A6, with the reading question put to the author: an archive name that can be reached only through a directory
> link (a plain link out of `docs/`, or an `_evidence` link inside the target of another `_evidence` link) is
> recognised only by its marker, unless the directory it leads to lies at or beneath one that is already protected.
