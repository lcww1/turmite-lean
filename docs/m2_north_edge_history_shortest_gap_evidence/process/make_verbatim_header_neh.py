#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): write the header template of the
verbatim record. Every quotation of the commission is asserted to occur exactly once in the frozen copy of the
commission, the quotation of the review exactly once in the frozen copy of the pasted review. Writes one file (it
must not exist): the template, with @@NOW@@ for compose_verbatim.py.
usage: python3 -I make_verbatim_header_neh.py <out>"""
import hashlib, os, pathlib, sys
out = sys.argv[1]
assert not os.path.exists(out)
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
comm = (SP / 'review_neh/commission_neh_source_copy.txt').read_bytes()
assert hashlib.sha256(comm).hexdigest() == 'f7b1a90893886895ad308345f8599a7ab0f8d1f607b26a6e252783459ce31319'
assert comm.count(b'\n') == 56 and len(comm) == 8998
C = comm.decode('utf-8')
rev = (SP / 'review_svf/review_of_AX_pasted_source_copy.txt').read_bytes()
assert hashlib.sha256(rev).hexdigest() == 'eb7a0b4f2dd0ea086262b92386f87b99159548f44efb873e96b2f635cb6ed6b9'
assert rev.count(b'\n') == 11
V = rev.decode('utf-8')
QA = ('The independent review accepts the main deductions of the paper audit at '
      '0145710df90a1a7da935e727d1d2a663ade05bcd, sole parent de9e66fe2d18c6b47dfeeffcb2a1b62f6803e509.')
QB = 'No push, tag or amend.'
QC = 'Verify that baseline, the tracked worktree and index, leanprover/lean4:v4.34.1 and the private baseline.'
QD = 'Read AGENTS.md.'
QE = 'Start a fresh local proof branch from the verified commit.'
QF = 'No stage evaluation anywhere, including scratch, #eval or #reduce.'
QG = 'In the new report, carry forward the two review corrections below.'
for q in (QA, QB, QC, QD, QE, QF, QG):
    assert C.count(q) == 1, q
QV = 'I accept the two main verdicts of `0145710d` as paper results.'
assert V.count(QV) == 1 and V.startswith(QV)
T = C.split('\n')[0]
assert T == 'M2 Claude Code commission — Formalise the north-edge history criterion at the shortest strict gap'

P = []
P.append('# Commission — the north-edge history criterion at the shortest strict gap (recorded verbatim)')
P.append(
 "Issued 2026-12-10 22:16:53 GMT (the session record's stamp on the author's message: 22:16:53.614Z). In the session "
 "record the author's message is one string: the typed words `push it; then:`, a space and two line breaks, then the "
 "harness's pasted-content tags enclosing 56 lines, then one line break. The typed words are the author's; they "
 "concern the previous milestone's branch (third paragraph below) and are not part of the prompt. The 56 pasted "
 "lines are the prompt; none of them is a code-fence line. The orchestrating session (Claude Fable 5.2) extracted "
 "them from its own session record by script at 22:20:09 GMT: 56 lines, 8,998 bytes, sha256 "
 "`f7b1a90893886895ad308345f8599a7ab0f8d1f607b26a6e252783459ce31319`. They are reproduced below the rule from that "
 "extraction by script; the session did not retype them. The session takes the author's sending of the text as its "
 "issue. Everything above the rule is the session's own header; everything below it is the author's text. All times "
 "in this header are of 2026-12-10, GMT.")
P.append(
 "The commission's first paragraph reports an independent review: \"" + QA + "\" At 21:38:08 GMT, before this "
 "commission, the author had sent the session a pasted text of 11 lines, with no typed words, that begins \"" + QV
 + "\" (sha256 of the session's scripted copy: `eb7a0b4f2dd0ea086262b92386f87b99159548f44efb873e96b2f635cb6ed6b9`). "
 "The session recorded that text in its notes, looked up the eight lines it cites, read the source lines cited for "
 "its two qualifications and re-ran none of the reviewer's checks; the text is in no file of this repository. The "
 "commission's section 2 states the two corrections in the author's own words (\"" + QG + "\").")
P.append(
 "The commission's last paragraph says \"" + QB + "\" That sentence governs this milestone. The typed words of the "
 "same message, `push it; then:`, answer the session's statement, in its previous message to the author, that "
 "thirteen commits were local and that pushing the branch of the paper audit would publish all of them. At 22:18:42 "
 "GMT the session pushed that one branch, `lean/m2-strict-gap-visit-forcing-audit-2026-12-10`, to `origin` by one "
 "plain push (no upstream setting, no force, no tag). At 22:18:51 GMT `git ls-remote` gave "
 "`0145710df90a1a7da935e727d1d2a663ade05bcd` for it and no commit of HEAD's history was missing from the "
 "remote-tracking branches (thirteen were at 22:17:36 GMT, before the push). The baseline of this commission is "
 "therefore on the remote; the session pushes nothing of this milestone without a new typed word of the author.")
P.append(
 "Recorded @@NOW@@ (the time this header was composed; the file was placed in the repository by the session's next "
 "command) by the orchestrating session, before any brief for a subagent and before any line of a Lean module or of "
 "the report was written. This chat is the one that orchestrated the previous milestone (the paper audit committed "
 "at `0145710df90a1a7da935e727d1d2a663ade05bcd`); by its own session record its context was compacted sixty-three "
 "times up to this record, the last time at 22:17:36 GMT, after this commission had arrived, and it "
 "works from its notes, its scratch files and the files on disk. What preceded this record, by "
 "its own account (times from its tools' own output and from the reflog). At 22:20:09 GMT it extracted the "
 "commission into a new scratch folder. Between 22:20:21 and 22:20:33 GMT it hashed the 11,732 tracked files, the "
 "10,980 tracked files of the 116 evidence and archive directories under `docs`, and the author's 1,514 untracked "
 "files; the digest of that list is `e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c`, as the "
 "commission states, and the list is identical to the previous milestone's. The path list of the untracked files "
 "stays in the session's scratch folder and is not placed in the repository. At 22:23:06 GMT it displayed, "
 "read-only (the commission: \"" + QC + "\"): HEAD `0145710df90a1a7da935e727d1d2a663ade05bcd` on "
 "`lean/m2-strict-gap-visit-forcing-audit-2026-12-10`, its one parent `de9e66fe2d18c6b47dfeeffcb2a1b62f6803e509`, "
 "whose one parent is `0a9680affec2892970485187bed6015164346875`; the working tree's status (17 entries, all "
 "untracked: the author's); no difference between the tracked working tree and the index, between the index and "
 "HEAD, or between the tracked working tree and HEAD (`git diff --quiet`, in its three forms); 11,732 tracked "
 "paths, among them 834 `.lean` paths and 1,321 paths under `docs/m6_*`; `lean-toolchain` reading "
 "`leanprover/lean4:v4.34.1` both in the tree of HEAD and on disk, and one name holding "
 "`leanprover--lean4---v4.34.1` in the folder of the installed toolchains; 113 local branches and 4 tags; no local branch "
 "whose name holds `north-edge`, no name at the top level of `docs` or of `scripts` holding `north_edge`, and no "
 "name in `TurmiteLean/Highways` holding `NorthEdge`. These counts agree with the commission's figures (11,732 "
 "inherited paths, 834 Lean sources, 1,321 paths under `docs/m6_*`, 116 prior archives with 10,980 files, a private "
 "baseline of 1,514). In the same command: the machine an Apple M2 (model identifier Mac14,2); no stash entry; and "
 "it read `AGENTS.md` whole (99 lines; the commission: \"" + QD + "\"). At 22:23:10 GMT (the reflog's time) it "
 "created the local branch `lean/m2-north-edge-history-shortest-gap-2026-12-10` at the verified commit, alone in "
 "its command (the commission: \"" + QE + "\"). At 22:23:17 GMT: HEAD unchanged, on the new branch; 17 status "
 "entries, all untracked; nothing staged; no tracked file modified; 114 local branches; 11,732 entries in the tree "
 "of HEAD. Between this commission's arrival and this record the session made ONE Lean run: from 22:22:25 to "
 "22:22:29 GMT, one `lake env lean` command under `nice` on a scratch file of its own that holds its two fixed target "
 "propositions (F1 and F2 of the commission, written out) as `#check (… : Prop)` lines; Lean elaborated both "
 "against the compiled modules of the baseline (exit status 0, empty standard error); the file proves nothing, "
 "defines nothing and evaluates nothing (the commission: \"" + QF + "\"), and the status showed the same 17 entries "
 "after the run. It ran no Lake build and no verifier, driver, exporter or nanoda command, and used the network "
 "only for the push and the `ls-remote` checks that followed it. Of the repository's files it displayed in that time: "
 "`AGENTS.md` whole, `lean-toolchain`, the header of the verbatim record of the paper audit of 2026-12-10, and, to "
 "fix the wording of its two target propositions, passages of Lean sources outside the six closed replay modules, "
 "among them the statement and proof of `topRight_cell_shares_iff_visit`, the declaration list and three theorem "
 "heads of the shortest-gap module of 2026-12-09, the definition of `historyParity`, the column identity the "
 "commission cites in `TurmiteLean/Parity/VisitFluxHistory.lean`, and the first lines of declarations the "
 "commission names; it displayed no report and no line of the audit in that time.")
text = '\n\n'.join(P) + '\n\n---\n'
assert text.count('@@NOW@@') == 1
open(out, 'x', encoding='utf-8').write(text)
print('header template: %d lines, %d bytes, %d words' % (text.count('\n'), len(text.encode()), len(text.split())))
print('title of the commission (first pasted line): %s' % T)
