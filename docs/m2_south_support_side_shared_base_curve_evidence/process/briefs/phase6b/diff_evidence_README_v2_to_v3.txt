--- /private/tmp/claude-501/s/287161708042/scratchpad/review_ssc/evidence_README_v2.md	2026-12-07 03:08:49
+++ /private/tmp/claude-501/s/287161708042/scratchpad/review_ssc/evidence_README_v3.md	2026-12-07 04:00:49
@@ -58,10 +58,10 @@
 of record, the 184 source files of that check's isolated snapshot were byte-identical to the working tree
 (`nanoda/step_outputs/root_and_source_checks_on_record_output.txt`). The two modules and the five driver files were
 frozen before the runs of record (their digests are in `process/briefs/brief_phase3.md`) and re-hashed by the
-session after the runs (00:48:14) and after the subagent's hand-backs of Phases 4 and 5 (02:21:40 and 03:00:46):
-unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md` states the first result).
-The snapshot is listed with hashes in `nanoda/manifests/snapshot.sha256`; its export (26,425,726 bytes, sha256
-`fe9bb095bbcb4058844f536d52aa17241061c9211e0fadf0a34ac716cf5e6813`) is not committed, and its hash is in
+session after the runs (00:48:14) and after the subagent's hand-backs of Phases 4, 5 and 6 (02:21:40, 03:00:46 and
+03:51:49): unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md` states the first
+result). The snapshot is listed with hashes in `nanoda/manifests/snapshot.sha256`; its export (26,425,726 bytes,
+sha256 `fe9bb095bbcb4058844f536d52aa17241061c9211e0fadf0a34ac716cf5e6813`) is not committed, and its hash is in
 `nanoda/manifests/exports_and_fixtures.sha256`.
 
 ## Commands and results
@@ -221,7 +221,8 @@
   message, and placed the files of this folder other than the fourteen. It wrote no part of the modules, of the
   driver or of the report; its Lean files are the statement checks of item 7 and the helper programs of the nanoda
   check (`nanoda/scripts/`), and its findings on the report's versions are among the inputs of the briefs. It
-  re-checked no proof of an inherited theorem: it read the statements that its checks needed and, to check one
+  re-checked no proof of an inherited theorem by reading it (its nanoda check re-checks mechanically those on which
+  the 39 roots depend, item 8): it read the statements that its checks needed and, to check one
   sentence of the report, the five-line proof of `succ_mem_walkFootprint`; the first lines of some other inherited
   proofs came into the same displays, and it drew nothing from them (item K' of
   `process/briefs/phase5/session_figures_addendum_1.txt`). It has not seen the independent review that the
@@ -286,11 +287,12 @@
   state checks of its runs of record (`runs_of_record/`), the files of its later phases (`phase4/`: preflight and
   state check, its reconciliation with the session's figures, its list of log lines with relative forms and the
   script that made its first staging tree; `phase5/`: preflight and state check, the script that made its second
-  staging tree and its check of the names in the session's texts; `phase6/`: the like files of its Phase 6), and
-  under `report/` how the report was built (the generator and the template of the placed version, the claims
-  script and its lists, the quotation, citation and word-count checks with their outputs, the differences between
-  the versions and the texts of the earlier versions). Its readings of the session's texts are not files of their
-  own: they are in its hand-backs under `process/`.
+  staging tree and its check of the names in the session's texts; `phase6/`: preflight and state check, the script
+  that made its third staging tree and its check of names with its output), and under `report/` how the report was
+  built (the generator with its output and the template of the placed version, the claims script and its list, the
+  quotation, citation and word-count checks with their outputs, the comparison that shows sections 3 to 7
+  unchanged since the second version, the differences between the versions and the texts of the earlier versions).
+  Its readings of the session's texts are not files of their own: they are in its hand-backs under `process/`.
 
 ## What the checks show, and their limits
 
@@ -367,31 +369,38 @@
 
 ## Failures and deviations, by party
 
-- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 5
-  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): six
+- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 6
+  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): seven
   messages with more than one tool call (one in Phase 2 with two Edit calls on a scratch script; four in Phase 4,
   two with two Read calls each on the session's input files and two with two Edit calls each on its scratch
-  template; one in Phase 5 with an Edit of a scratch script and the Bash command that ran it); no error-flagged
-  tool result, so no call that the harness refused; nine commands that name a repository path in relative form
-  (the five run commands of items 1 to 5, in Phase 3, where the brief allowed the scripts' documented form; three
-  that only append log text, two in Phase 1 and one in Phase 3; and one state check of Phase 1 whose filter names
-  the module directory); one `python3 --version` without `-I` in Phase 2, which the Phase 2 brief prescribed in
-  that form and which runs no script; no command without the leading `cd`, none with a second `cd`, no git
-  mutation, no network command, no `rm`; one compaction of its context, in Phase 4 (the mark in its record is
-  stamped 01:05:12). Its three Write or Edit calls outside its scratch folder are on the two module files it was to
+  template; one in Phase 5 and one in Phase 6, each with an Edit of a scratch script and a Bash call); one
+  error-flagged tool result, in Phase 6 (03:27:32: a display command ended with exit code 127; by the subagent's
+  hand-back it had named `cat` at a path where it is not), and no call that the harness refused; eleven
+  commands that name a repository path in relative form (the five run commands of items 1 to 5, in Phase 3, where
+  the brief allowed the scripts' documented form; four that only append log text, two in Phase 1, one in Phase 3
+  and one in Phase 6; one state check of Phase 1 whose filter names the module directory; and one command of Phase
+  6 that used the path of this folder's `subagent/` as a match string over its own staging map); one
+  `python3 --version` without `-I` in Phase 2, which the Phase 2 brief prescribed in that form and which runs no
+  script; no command without the leading `cd`, none with a second `cd`, no git mutation, no network command, no
+  `rm`; two compactions of its context, in Phase 4 and in Phase 6 (the marks in its record are stamped 01:05:12
+  and 03:22:21). Its three Write or Edit calls outside its scratch folder are on the two module files it was to
   write. Its own logs under `subagent/logs/` list its breaches and failed commands, among them some that these
-  audits do not count. They list the same six messages with more than one tool call; the two Read pairs of Phase
-  4 were entered on the session's finding (its conduct log, 02:32:10). They count the relative forms by another
-  rule; section 9 of the report gives both counts as they stood when it was written.
+  audits do not count. They list the same seven messages with more than one tool call; the two Read pairs of
+  Phase 4 were entered on the session's finding (its conduct log, 02:32:10). They count the relative forms by
+  another rule; section 9 of the report gives both counts as they stood when it was written. The placed copies of
+  its logs end at 03:42:49, before its hand-back of Phase 6; what it logged after that is in its hand-backs.
 - **The session**: `process/my_failures.txt` lists its own failures, slips and corrections in order. Among them:
   the list of Lean files for its declaration-locating tool was at first too wide and took in copies inside
   evidence archives, against its own rule, though nothing of such a file was displayed (item 2); a draft of a brief
   asked for "the one place where classical reasoning enters" where there are six (item 12, corrected before the
   brief was frozen); its listing of its own Lean processes missed two of seven until it was patched (item 14); a
   display command read its list of all archive files where its own rule names the tracked list (item 17); two of
-  its own checks had defects that it found on reading their outputs again (items 22 and 23); and the subagent's
-  reading of Phase 5 showed four false sentences in the first versions of this README and of the commit message,
-  corrected before the placement (item 28).
+  its own checks had defects that it found on reading their outputs again (items 22 and 23); the subagent's
+  reading of Phase 5 showed four false sentences and fourteen inexact ones in the first versions of this README and
+  of the commit message, all corrected before the placement (item 28); and its reading of Phase 6 had fifteen
+  findings on the second versions and on the texts beside them, one of them material: the session's listing of
+  what it places left out files that this README cites (item 33). The session's decisions on the findings of both
+  readings are in `process/session_decisions_on_readings.txt`.
 - **Decisions of the session that the commission's text does not settle:** the two modules in one new sibling
   directory and the names of the two theorems; that the second theorem keeps the hypothesis `u < v` (item 1 of the
   section above); the generated auxiliary whose name is not private, left as Lean made it (item 2 of the section
