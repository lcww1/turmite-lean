# make_v2c.py -- the third build of the report's second version (Phase 5). Starts no process.
# (1) A/final_work/main_text_v2c_template.md from main_text_v2b_template.md by fifteen exact replacements (each
#     asserted to occur exactly once; the new template must not exist yet);
# (2) the current A/final/main_text_v2.md (the build from template v2b; its sha256 is asserted) kept as
#     A/final_work/main_text_v2_draft_b.md (which must not exist yet);
# (3) the build: build_text_v1c.py's code with its template and output paths replaced (the same five insertions by
#     script: snapshot, statements, F1, inventory, inventory line).
import hashlib
import os

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
W = A + '/final_work'
V2B_BUILD_SHA = 'bef59e059dec7405a407b79f01a986d125384d7e903526f244bcefd42651782b'

REPL = [
    ("R-a 4: node 11 'gives' (v1 wording back)",
     ("node 11 is a mask cell on a companion at u + 3, against the",),
     ("node 11 gives a mask cell on a companion at u + 3, against the",)),
    ("R-b 4: 'through' (v1 wording back)",
     ("F3, forward, via `terminal_alternatives`:",),
     ("F3, forward, through `terminal_alternatives`:",)),
    ("R-c 5.1: the build-log clause of v1 restored",
     ("error; the driver builds the new modules explicitly. The accepted verifier's run (5.5) ends with the same build",
      "before PASS (M; line 1181 of its output). The pinned toolchain shows in the subagent's `lake env lean --version`",
      "(19:37:15) and in `focused/toolchain.txt`, both \"Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit",
      "5045d0056413266e57c625dcd7c365b10e377c52, Release)\"."),
     ("error; its log names no PlateauSlideFailure module, and the driver builds the new modules explicitly. The accepted",
      "verifier's run (5.5) ends with the same build before PASS (M; line 1181 of its output). The pinned toolchain shows in",
      "the subagent's `lake env lean --version` (19:37:15) and in `focused/toolchain.txt`, both \"Lean (version 4.34.1,",
      "arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)\".")),
    ("R-d 5.2: the W11 sentence removed (said in 5.3 and 7 a)",
     ("the targets after its stated normalisation, 3 of 3 (C3). W11 pins the signatures to",
      "`scripts/plateau_slide_failure/expected_theorem_statements.txt`."),
     ("the targets after its stated normalisation, 3 of 3 (C3).",)),
    ("R-e 5.3: the pinned file named as W11's",
     ("(W1–W11); `expected_theorem_statements.txt` holds the pinned signatures; `verify_plateau_slide_failure.sh` runs it all",
      "into a fresh destination."),
     ("(W1–W11); `expected_theorem_statements.txt` holds the signatures W11 pins; `verify_plateau_slide_failure.sh` runs it",
      "all into a fresh destination.")),
    ("R-f 5.3: the session's samples, one attribution instead of two",
     ("as required. The session's first sample (16 cases) of the first checker, which implemented the session's",
      "specification as written, found it too loose: an extra public record `<target>.extra_user` and a text naming another",
      "constant were accepted, and four source-scan cases (E1). These were faults of the session's specification; after two",
      "further phases the session's samples gave 27 of 27 and 32 of 32 as wanted, and the session ran the final checker",
      "itself on the run of record (E2)."),
     ("as required. The session's first sample (16 cases) found the first checker too loose: an extra public record",
      "`<target>.extra_user` and a text naming another constant were accepted, and four source-scan cases: faults of the",
      "session's specification, which the checker implemented as written (E1). After two further phases its samples gave",
      "27 of 27 and 32 of 32 as wanted, and the session ran the final checker itself on the run of record (E2).")),
    ("R-g 5.4: the independence sentence shortened",
     ("The tools are the reviewed audit's (D6). Independence: nanoda checks without Lean's kernel, but the session ran it;",
      "it is neither independent of the session nor a third party's."),
     ("The tools are the reviewed audit's (D6). Independence: nanoda checks without Lean's kernel, but the check is the",
      "session's own, not a third party's.")),
    ("R-h 5.5: whose check F1 is",
     ("`docs/m2_independent_inventory_case_mode_fallback_evidence/`, in the working tree and as committed (by the subagent",
      "and by the session, F1: 14 of 14 each way); the run output equals its `verify_parity_output.txt` byte for byte. The"),
     ("`docs/m2_independent_inventory_case_mode_fallback_evidence/`, in the working tree and as committed (14 of 14 each way:",
      "by the subagent, and by the session, F1); the run output equals its `verify_parity_output.txt` byte for byte. The")),
    ("R-i 5.5: the position of line 372, shorter",
     ("terminal-sliding audit, before the terminal-sliding signatures and the final checks, and before PASS (line 1182).",),
     ("terminal-sliding audit, before the terminal-sliding signatures, the final checks and PASS (line 1182).",)),
    ("R-j 6: the tree comparison sentence, shorter",
     ("of every inherited path) can only follow the commit: it is the session's check after the commit, reported to the",
      "author, and cannot be in this report. The last recheck of the author's untracked digest before the commit is in"),
     ("of every inherited path) can only follow the commit: the session makes it then and reports it to the author outside",
      "this report. The last recheck of the author's untracked digest before the commit is in")),
    ("R-k 6: the read-only paragraph, the subagent's statement from its logs",
     ("The commission's \"Keep Turmites and vant-hunts read-only.\": the subagent's tool calls read and wrote nothing in either",
      "tree; the session's script audits count no Bash command of the subagent naming either tree in its phases 1 to 4 (N),",
      "and its command check counts none of its own naming either as a path in shell code (N). Both shells start, by the",
      "harness, in a folder of the Turmites tree; every subagent command began by changing to the repository (H)."),
     ("The commission's \"Keep Turmites and vant-hunts read-only.\": the subagent's logs record no step of its own touching",
      "either tree; the session's script audits count no Bash command of the subagent naming either tree in Phases 1 to 4,",
      "and its command check none of its own naming either as a path in shell code (N). The harness starts both parties'",
      "shells in a folder of the Turmites tree; the audits find no subagent command without the leading change to the",
      "repository (H).")),
    ("R-l 7 c: the answer to the refused command's question (moved from 5.2)",
     ("settled by C2 and C5. Phase 1 steps 4 to 6 were not run by the subagent: the session ran the state check, and the",
      "focused driver replaced the inventory and the scan."),
     ("settled by C2 and C5: `MaskArcs`'s import closure holds a second `blank`, `TurmiteLean.Highways.blank`. Phase 1",
      "steps 4 to 6 were not run by the subagent: the session ran the state check, and the focused driver replaced the",
      "inventory and the scan.")),
    ("R-m 7 d: the Phase 5 compaction notice",
     ("faulty comparison loop in Phase 3, rerun into new files; a compaction notice before Phase 2, after which it re-read",
      "its rules. Later entries are in `subagent/logs/conduct.txt` and `subagent/logs/failures.txt`. The session's own",
      "failures and faults are listed in order in `process/my_failures.txt`."),
     ("faulty comparison loop in Phase 3, rerun into new files; two compaction notices (before Phase 2, in Phase 5), each",
      "followed by re-reading its rules. Later entries are in `subagent/logs/conduct.txt` and `subagent/logs/failures.txt`.",
      "The session's own failures and faults are listed in order in `process/my_failures.txt`.")),
    ("R-n 7 e: 'audited' (the subagent read inherited sources it used)",
     ("(e) Neither party re-read the proofs of inherited theorems",),
     ("(e) Neither party audited the proofs of inherited theorems",)),
    ("R-o 7 f: both parties' tampered copies (L)",
     ("and the tampered module copies of",
      "the controls were scanned as text, never compiled (L); the driver's scan found none of its forbidden tokens. The",
      "session reports no `#eval`, `#reduce` or stage evaluation of its own (K)."),
     ("and the tampered module copies",
      "(controls and samples) were scanned as text, never compiled (L); the driver's scan found none of its forbidden tokens.",
      "The session reports no `#eval`, `#reduce` or stage evaluation of its own (K).")),
]

src = open(W + '/main_text_v2b_template.md', encoding='utf-8').read()
for label, old_lines, new_lines in REPL:
    old = '\n'.join(old_lines)
    new = '\n'.join(new_lines)
    n = src.count(old)
    assert n == 1, (label, n)
    src = src.replace(old, new)
    print('applied:', label)
dst = W + '/main_text_v2c_template.md'
assert not os.path.exists(dst), dst
with open(dst, 'x', encoding='utf-8') as f:
    f.write(src)
print('template written:', dst)

cur = A + '/final/main_text_v2.md'
data = open(cur, 'rb').read()
assert hashlib.sha256(data).hexdigest() == V2B_BUILD_SHA, 'A/final/main_text_v2.md is not the v2b build'
keep = W + '/main_text_v2_draft_b.md'
with open(keep, 'xb') as f:
    f.write(data)
print('kept the v2b build as', keep)

code = open(W + '/build_text_v1c.py', encoding='utf-8').read()
for old, new in (("TEMPLATE = A + '/final_work/main_text_v1_template_c.md'",
                  "TEMPLATE = A + '/final_work/main_text_v2c_template.md'"),
                 ("OUT = A + '/final/main_text_v1.md'", "OUT = A + '/final/main_text_v2.md'")):
    assert code.count(old) == 1, old
    code = code.replace(old, new)
exec(compile(code, W + '/make_v2c.py (build from build_text_v1c.py)', 'exec'),
     {'__name__': '__main__', '__file__': W + '/make_v2c.py'})
