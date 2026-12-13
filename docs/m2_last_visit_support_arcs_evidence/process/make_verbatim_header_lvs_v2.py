#!/usr/bin/env python3
"""Orchestrator (lvs, commission BA): write the header template of the verbatim record. Every quotation of the
commission is asserted to occur exactly once in the frozen copy of the commission, the quotation of the review
exactly once in the frozen copy of the pasted review. Writes one file (it must not exist): the template, with
@@NOW@@ for compose_verbatim.py.
usage: python3 -I make_verbatim_header_lvs.py <out>"""
import hashlib, os, pathlib, sys
out = sys.argv[1]
assert not os.path.exists(out)
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
comm = (SP / 'review_lvs/commission_lvs_source_copy.txt').read_bytes()
assert hashlib.sha256(comm).hexdigest() == 'ddc4e60012ffb55e71eb2356243ce08d05c1f894094a2dd971b7b65cb981d8fe'
assert comm.count(b'\n') == 93 and len(comm) == 11382
C = comm.decode('utf-8')
rev = (SP / 'review_pnf/review_of_AZ_pasted_copy.txt').read_bytes()
assert hashlib.sha256(rev).hexdigest() == 'a1e20d1791455841aa7569a17fe380dfe25825b2e7a0cff7c916bc596f8d6e2f'
assert rev.count(b'\n') == 62
V = rev.decode('utf-8')
QA = ('The independent review accepts the main paper deductions at a3d09ee7552b9c49e2bb9e47fb9b5db48547c471, sole '
      'parent 757cc56e45ef3dccad6243ed64e2ae40917d91c4, with three wording corrections below.')
QB = 'No push, tag or amend.'
QC = ('Verify those commits, the tracked worktree and index, the leanprover/lean4:v4.34.1 pin and the private '
      'baseline by read-only inspection.')
QD = 'Read AGENTS.md.'
QE = 'Use a fresh local proof branch at the exact accepted commit in an isolated linked worktree for this commission.'
QF = 'A fresh directory under /Users/liamwelsh/.codex/worktrees/<unique-name>/turmite-lean is authorised for that purpose.'
QG = 'Leave the original checkout, branch selection, index and build products alone.'
QH = 'No stage evaluation anywhere, including scratch, #eval or #reduce.'
QI = 'Other work is present in the original checkout.'
QJ = 'Report extras by aggregate count only.'
QK = 'Supersede the following three wordings in the new report, leaving the audit and its instruction record byte-for-byte intact.'
for q in (QA, QB, QC, QD, QE, QF, QG, QH, QI, QJ, QK):
    assert C.count(q) == 1, q
QV = 'I accept `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471` as a paper-audit milestone, subject to three wording corrections.'
assert V.count(QV) == 1 and V.startswith('**' + QV + '**')
T = C.split('\n')[0]
assert T == 'M2 Claude Code commission — Last visit to the top-right cell and exclusion of two support arcs'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
BR = 'lean/m2-last-visit-two-support-arcs-2026-12-12'
P = []
P.append('# Commission — last visit to the top-right cell and exclusion of two support arcs (recorded verbatim)')
P.append(
 "Issued 2026-12-12 23:47:24 GMT (the session record's stamp on the author's message: 23:47:24.305Z). In the session "
 "record the author's message is one string: two line breaks, then the harness's pasted-content tags enclosing 93 "
 "lines, then one line break; it holds no typed words of the author outside the tags. The 93 pasted lines are the "
 "prompt; none of them is a code-fence line. The orchestrating session (Claude Fable 5.2) extracted them from its own "
 "session record by script at 23:50:31 GMT: 93 lines, 11,382 bytes, sha256 "
 "`ddc4e60012ffb55e71eb2356243ce08d05c1f894094a2dd971b7b65cb981d8fe`. They are reproduced below the rule from that "
 "extraction by script; the session did not retype them. The session takes the author's sending of the text as its "
 "issue. Everything above the rule is the session's own header; everything below it is the author's text. Times in "
 "this header are of 2026-12-12, GMT, unless a date stands beside them.")
P.append(
 "The commission's first paragraph reports an independent review: \"" + QA + "\" At 21:31:11 GMT, before this "
 "commission, the author had sent the session a pasted text of 62 lines, with no typed words, that begins \"" + QV
 + "\" (sha256 of the session's scripted copy: `a1e20d1791455841aa7569a17fe380dfe25825b2e7a0cff7c916bc596f8d6e2f`). "
 "The session recorded that text in its notes, looked up the three lines of the audit and the two source lines it "
 "cites and re-ran none of the reviewer's checks; the text is in no file of this repository. At 23:41:24 GMT the "
 "author answered `Carry forward` to the session's question whether to make the three wording corrections at once "
 "as a commit of their own; nothing was committed for them. The commission's section 3 states the three corrections "
 "in the author's own words (\"" + QK + "\").")
P.append(
 "The commission's last paragraph says \"" + QB + "\" Its baseline, commit "
 "`a3d09ee7552b9c49e2bb9e47fb9b5db48547c471`, and that commit's parent "
 "`757cc56e45ef3dccad6243ed64e2ae40917d91c4` are local: at 23:51:05 GMT no remote-tracking branch contained either. "
 "The author's message has no typed words, so nothing in it asks for a push; the session pushes nothing without a "
 "typed word of the author.")
P.append(
 "Where this milestone is worked. The commission says \"" + QI + "\", \"" + QE + "\", \"" + QF + "\" and \"" + QG
 + "\" At 23:51:36 GMT (the reflog's time) the session created, by ONE command (`git worktree add -b`), the local "
 "branch `" + BR + "` at the accepted commit together with a linked worktree in the new directory `" + WT + "` (the "
 "folder `/Users/liamwelsh/.codex/worktrees` did not exist before that command). The files of this milestone are "
 "to be written in that worktree only; in the original checkout the session reads (git queries and content hashes) "
 "and is to write nothing. A linked worktree shares the original repository's object store and reference names, so the command "
 "added the branch and the worktree's registration to the shared git directory; it did not touch the original "
 "checkout's working tree, index or current branch (checked at 23:51:58 GMT: HEAD and branch of the original "
 "checkout unchanged, nothing staged, no tracked file modified; in the new worktree HEAD "
 "`a3d09ee7552b9c49e2bb9e47fb9b5db48547c471` on the new branch, 12,380 tracked files and no other entry).")
P.append(
 "Recorded @@NOW@@ (the time this header was composed; the file was placed in the worktree by the session's next "
 "command) by the orchestrating session, before any brief for a subagent and before any line of a Lean module, of a "
 "driver or of the report was written. This chat is the one that orchestrated the two previous milestones (the Lean "
 "milestone committed at `757cc56e45ef3dccad6243ed64e2ae40917d91c4` and the paper audit committed at "
 "`a3d09ee7552b9c49e2bb9e47fb9b5db48547c471`); by its own session record its context was compacted seventy-nine "
 "times up to this commission's arrival, the last time at 23:41:24 GMT, and it works from its notes, its scratch "
 "files and the files on disk. What preceded this record, by its own account (times from its tools' own output and "
 "from the reflog). At 23:48:24 GMT: the machine an Apple M2 (its model identifier, Mac14,2, displayed later, after the builds). At 23:50:31 GMT it "
 "extracted the commission into a new scratch folder. At 23:51:05 GMT it displayed, read-only, for the ORIGINAL "
 "checkout (the commission: \"" + QC + "\"): HEAD `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471` on "
 "`lean/m2-p3-north-edge-history-forcing-audit-2026-12-12`, its one parent "
 "`757cc56e45ef3dccad6243ed64e2ae40917d91c4`, whose one parent is `0145710df90a1a7da935e727d1d2a663ade05bcd`; 27 "
 "status entries, all untracked; no staged path and no tracked path differing from the index; 12,380 paths in the "
 "tree of HEAD and 12,380 entries in the index, among the tree's paths 838 `.lean` paths and 1,321 paths under "
 "`docs/m6_*`; `lean-toolchain` reading `leanprover/lean4:v4.34.1` in the tree of HEAD, the file on disk identical; "
 "115 local branches and 4 tags. In the same command, the private baseline: the archived list that the commission "
 "names has 1,514 lines and the SHA-256 the commission states, "
 "`e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c`, and its line in its archive's checksum list "
 "matches; the session then re-hashed exactly the files it lists, in its order: 1,514 files, each with the listed "
 "content, and the new list has the same SHA-256. The original checkout held 151 further untracked files at that "
 "moment (the commission: \"" + QJ + "\"); that count was 66 at 23:42:53 GMT and changes while the other work "
 "proceeds; the session opens, moves and stages none of them, and their names are in no file of this milestone. "
 "Between that check and the creation of the worktree it read `AGENTS.md` whole (99 lines; the commission: \""
 + QD + "\"), `lakefile.toml` and `lake-manifest.json`, each from the accepted commit's blobs, and ran `elan show` "
 "(installed toolchains, among them `leanprover/lean4:v4.34.1`). Between 23:54:30 and 23:54:50 GMT it hashed, in "
 "the new worktree, the 12,380 tracked files and the 11,617 files of the 117 evidence and archive directories under "
 "`docs` (on disk exactly the tracked ones). These counts agree with the commission's figures (12,380 inherited "
 "paths, 838 Lean files, 1,321 paths under `docs/m6_*`, 11,617 files in 117 prior archive directories, a private "
 "baseline of 1,514). Lean and Lake runs of the session before this record, ALL in the new worktree, which as a "
 "fresh checkout held no build products: from 23:52:05 to 23:53:12 GMT, after one `lean --version` for the first "
 "line of the log, the repository build `lake build` on the "
 "unchanged baseline sources (exit status 0; its last line `Build completed successfully (35 jobs).`); from "
 "23:53:22 to 23:55:34 GMT `lake build TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion` under "
 "`nice` (exit status 0; `Build completed successfully (197 jobs).`), which compiled that accepted module and "
 "every module it imports from their tracked sources; at 23:55:54 GMT one `lake env lean` command under `nice` on "
 "a scratch file of its own that holds its fixed target propositions (the commission's A, B, C and D and the two "
 "contract statements of its section 3, written out) as `#check (… : Prop)` lines; Lean elaborated all six against "
 "the compiled baseline modules (exit status 0, empty standard error); the file proves nothing, defines nothing "
 "and evaluates nothing (the commission: \"" + QH + "\"). It ran no verifier, driver, exporter or nanoda command "
 "and gave no command that uses the network. Of the repository's files it displayed in that time: `AGENTS.md`, "
 "`lakefile.toml`, `lake-manifest.json` and `lean-toolchain`; the opening lines (the session's header, the rule and "
 "the commission's title line) of the verbatim records of the two previous milestones; lines 118 to 140 of "
 "`docs/m2_p3_north_edge_history_forcing_audit.md` (the proposed statement of target A); and, to fix the wording "
 "of its target propositions and to read the routes the commission proposes, passages of Lean sources outside the "
 "six closed replay modules, proofs included: `TurmiteLean/Parity/AdmissibleChange.lean` lines 40 to 125, "
 "`TurmiteLean/Parity/Lap.lean` lines 20 to 110 and 140 to 190, "
 "`TurmiteLean/Highways/PlateauSeparation/Shadow.lean` lines 44 to 75, `TurmiteLean/Parity/Companions.lean` lines "
 "30 to 50, `TurmiteLean/Parity/ContactParity.lean` lines 118 to 150, `TurmiteLean/Parity/ContactIndex.lean` lines "
 "40 to 112, `TurmiteLean/Highways/PlateauFirstContact/Bounds.lean` lines 60 to 112 and "
 "`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` lines 252 to 340, and the first lines of "
 "declarations found by one search for declaration names over the 832 Lean files outside the six closed modules. "
 "One command of the session in that time ended with a non-zero status although nothing had failed (a count of "
 "warning lines in a build log was zero).")
text = '\n\n'.join(P) + '\n\n---\n'
assert text.count('@@NOW@@') == 1
open(out, 'w', encoding='utf-8').write(text)
print('header template: %d paragraphs, %d words, %d bytes' % (len(P), len(text.split()), len(text.encode('utf-8'))))
