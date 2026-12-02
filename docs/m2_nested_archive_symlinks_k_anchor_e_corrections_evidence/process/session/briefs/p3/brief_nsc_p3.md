# Brief — M2: nested archive symlinks; K and anchor E corrections — Phase P3 (the report's final version, the final staged tree, your reading of my two texts; nothing placed in the repository)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules
1 to 16) and the changes of the paper brief (rules 7, 8, 9) stay in force. This brief is
`SP/nsc_inputs_p3/brief_nsc_p3.md` (read-only); `IN3` = `SP/nsc_inputs_p3`. The commission wins over every brief.
Nothing here authorises a push, a tag, an amend, a change or deletion of an existing repository file, `git add`, a
commit, or any network use. Git stays READ-ONLY. No `lean`, no `lake`, no control run, no rerun of the driver: the
runs of record are done. You write only under `A/text/`, `A/stage_final/` and the log files of `A`.

## What I checked of Phase P2 (so you know what stands)
1. Your record, by script, the window from my send stamp taken from the record (19:46:55 UTC): 108 tool calls (36
   Bash, 36 Edit, 26 Read, 9 Write, the hand-back); 128 + 108 = the 236 of the whole record; one message with two
   tool calls (two Edits, record stamp 20:21:56 — your B8); one error-flagged result (20:02:42 — your F5); no command
   without the leading `cd`, none with a second `cd`, no relative repository path, no lean or lake command word, no
   network, no git mutation. Lean files read by name. (`IN3/audits_p2.txt`.)
2. `A/text/main_text_v1.md` (sha256 c16173c9…dc33), read in full. My citation check, extended for your `[E:…]` tags
   against the staged tree: 98 tagged quotations, 0 failures (`IN3/cite_check_main_text_v1.txt`; the checker is
   `SP/review_nsc/cite_check_nsc_v2.py`, which you do not open). Part A's figures recomputed by me from
   `results_cs_r10.tsv` and `results_ci_r10.tsv`: 460 / 458 cases, 920 / 916 runs, all met; ACTUAL 401 / 399,
   SIMULATED 56 / 56, TRACED 3 / 3; 147 archive refusals of v4 on each volume; every row of the K18 table agrees
   with the two tables; 185 / 173 acceptance rows, each with the two shim calls and a resolved destination; 735 /
   743 refusal rows, each with no shim call. The diff of v3 against v4: one plus seven comment lines.
3. Your reading of my notes: accepted. N-1 is my error (item 1 of `IN3/my_failures.txt`); N-2 to N-5 stand as
   wording; (V) confirmed, (W) confirmed with your change, (X) confirmed.
4. THE TREE'S SIZE: nothing is left out. Both `results.jsonl` of r10 stay (they are the only record of the injected
   faults' lines and of the traced lookups; the previous milestone's evidence keeps its r7 ones). 13.9 MB is accepted.
5. State of the repository before this phase (20:33:44 GMT, my script): unchanged — 19 status entries, nothing
   staged, the one script modified, lists and digests equal to the baseline's.

## Step 1 — the report's final version: `A/text/main_text_v2.md`, and `A/text/changes_v1_v2.txt`
Copy v1 to v2 and change v2 only; v1 stays frozen. Every change — mine below and any of your own — is one numbered
entry of the change file (section; old wording, shortened; new wording; why; whose). No silent change. A change of
your own is welcome where you find an error; a rewording for taste is not.

Required changes:
- **P3-1 (Part B must end with the corrected verdict).** The commission: "End with the corrected verdict." Move the
  subsection "Not established, and unsure" to directly before "The corrected verdict" (after the table of superseded
  sentences); nothing follows the verdict in Part B.
- **P3-2 ((2), "Why recognition fails", step 4).** "The failing premise is the entry premise" is not exact. Say
  which premise fails and for which entry: by `entry_other_arc` (DecisionAnchor.lean:255) with
  `normalise_eq_arcEntry` (:273), an entry at x other than the normalised start is the entry of the role side's arc;
  by `arcEntry_connected` (:260) it is curve-connected to ⟨x, r⟩, so it carries δ = 0, and `hconn` — its
  connection to the start, δ = 1 — fails. So `he`, `hcell`, `hne` and `hconn` cannot hold together for any e; `hR`,
  `ho` and `hv` do hold. Read the three declarations at their lines before you write (they are in a permitted file).
- **P3-3 ((2), node 7 at u).** Name the theorem the role-side step rests on: `node7_role_arc`, cited at its
  `theorem` line (DecisionDomains.lean:225; your quotation of line 227 may stay).
- **P3-4 ((1)).** "State their domains": add the two domains in words beside the two quoted types (the rotor oracle
  on the cells that are not material in R; the visitedness oracle on the cells outside the N-domain of the erased
  record R.erase — the file's "original domain", docstring lines 23–25 of ReturnDataBridge.lean, to be read before
  you write). Add `he` (`TruchetOrientation.isEntry e = true`, DecisionAnchor.lean:290) to the list of what is
  still needed.
- **P3-5 (Part C, a new first paragraph "Starting point and preservation").** From
  `IN3/session_baseline_figures.txt` (the session's figures; counts and digests only): the verified starting point
  (commit, sole parent, toolchain, the new branch and its creation time), the recorded index and tracked worktree
  state, 8,802 tracked paths with 8,107 files in 110 archive directories, the untracked count 1,514 with its
  digest ("Keep names and the list private."), what the state checks showed up to this phase, and one sentence
  that the comparison of the finished commit with its parent, the archive check and the recomputed untracked count
  and digest follow the placement and are recorded in the commit message and the session's hand-back. Party: the
  session, for every figure of this paragraph.
- **P3-6 (Part C, the session's failures and audits).** The session's failures are now items 0 to 4 of
  `IN3/my_failures.txt`: one clause each, with its written time. Add the P2 audit figures of item 1 above to the
  audit list (total 236). Say that Phase P3 and the commit phase are audited after this text is frozen and that
  those figures are in the session's hand-back.
- **P3-7 (A5).** Say who placed v4 and on whose acceptance: the subagent, by one Python command, after the
  session accepted v4 (its own sample, A4).
- **P3-8 (A6, the reading question).** "Following link targets would unbound the walk" → say what it would do:
  take the walk outside `docs/`, as far as a link leads (a whole volume, for a link to a high directory).
- **P3-9 (Part C, what is not placed).** One sentence: the per-case logs of the smoke run r9, the images, mount
  points and replicas are not placed; everything of the two r10 run folders' `out/` is.
- **P3-10 (Part C, your own list).** Your failures, breaches and harness displays as logged when v2 is frozen,
  Phase P3's among them.

Limits, by your counting script: Summary at most 220 words; Part A at most 1,850; Part B at most 2,950; Part C at
most 1,250; the whole at most 6,300. Citations as before; every tagged quotation verified by your checker (copy it
to `check_text_v2.py` if it must change; keep its outputs). Every number from an output or a file you name; no
blanket conduct sentence; no untracked file name of the author anywhere. `A/text/main_text_v2.md` is frozen when
you hand back.

## Step 2 — your reading of my two texts: `A/text/review_of_session_texts.txt`
Read `IN3/evidence_README_v2.md` (the evidence folder's README, mine) and `IN3/commit_message_v2.txt` (the commit
message, mine) adversarially, sentence by sentence, against the evidence you hold, the report v2 and the
commission. Findings T-1, … each FACT (wrong, or not supported by any file you can name) or WORDING, with the
sentence quoted, what the evidence says, and the file and line that says it. Check every number, path and name;
check that each path the README names exists in `A/stage_final/place/…` or is one of mine listed below. Sentences
about acts that have not happened yet (my staging, the placement, your check of the placed tree, the commit) are
"not checkable now": list them, do not pass them. Say explicitly if a commission requirement of the hand-back
section is not covered by the message. At the end: counts, and the sentences you checked and found right, by
number of sentences per paragraph.
The paths that come from MY staged tree, which yours must not contain: `E/README.md`, `E/MANIFEST.sha256`,
everything under `E/process/session/` and `E/guard/session_sample/`, `E/focused_run/session_cmp_of_five_outputs.txt`,
`E/focused_run/session_cmp_of_five_outputs_first_wrong_signature_count.txt`, `E/paper/session_note_closed.md`,
`E/paper/cite_check_nsc.py`, `E/paper/cite_check_nsc_v2.py`, `E/paper/session_cite_check_of_final_text.txt`.

## Step 3 — the final staged tree: `A/stage_final/` (LAST step)
A fresh build by a copy of your staging script (`A/stage_final/stage_final_tree.py`); `A/stage/` stays as it is.
Same layout and rules as Step 3 of the P2 brief, with these differences:
- the map `A/stage_final/last_map.tsv`: its report line's source is the absolute path of `A/text/main_text_v2.md`;
- `E/process/subagent/text/`: `main_text_v1.md`, `main_text_v2.md`, `changes_v1_v2.txt`, the checkers and all their
  outputs, `review_of_session_texts.txt`;
- `E/process/subagent/`: the log snapshot retaken now, as the last act before the privacy check, with the
  `README.txt` giving the new time and saying that the logs go on;
- none of the paths listed in Step 2 as mine;
- the PRIVACY CHECK rerun on every file of `A/stage_final/place/` and on `main_text_v2.md`: occurrences of the
  exact path of a file of `B/untracked.sha256`: 0; lines beginning with `?? `: 0. If a count is not 0: STOP.
Compare the tree with `A/stage/place/` and report which files are new, which changed and which are byte-identical
(counts). Report files and bytes in total and per top-level folder.

## STOP conditions
Rule 12 (a harness refusal: stop, retry nothing, hand back). The privacy check is not 0 and 0. A FACT finding on my
texts that touches a claim of the report: finish the other steps and say so in the first lines of the hand-back. A
required change that you find wrong against a source: do not make it; say why with the source line.

## Hand-back P3 (final message; concise)
First line `PHASE P3 COMPLETE: final text frozen; reading of the session's texts done; final tree staged; nothing
placed` or `STOPPED: ...`. Then: the text v2 (path, sha256, lines, words in all and per part, tag check result and
tag counts by kind); the change file (count of entries, mine and yours; each of yours in one line); the reading of
my texts (counts; each finding in one line; the sentences not checkable now); the tree (files, bytes, per folder,
new / changed / identical against `A/stage/`, privacy counts, the map's sha256 and line count); every failure,
breach and harness display of this phase with its clock reading taken from a display of your log — count your
messages with more than one tool call from your record of this phase's messages, your commands with a relative
repository path and your commands with a second `cd` before you write "none"; whether your context was compacted;
what you did NOT do.
