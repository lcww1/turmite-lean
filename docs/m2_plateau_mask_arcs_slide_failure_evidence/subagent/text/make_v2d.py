# make_v2d.py -- the fourth build of the report's second version (Phase 5). Starts no process.
# (1) A/final_work/main_text_v2d_template.md from main_text_v2c_template.md by two exact replacements (each asserted
#     to occur once; the new template must not exist yet): 7 f states the scope of the session's search L as L's own
#     folder list gives it (this milestone's folders; the nanoda snapshot's copies of repository modules are not
#     among the 89: A/final_work/p5_taskb_facts_1.txt), and section 3 drops "with fully qualified names" (the block
#     shows them) to stay within 2,850 words;
# (2) the current A/final/main_text_v2.md (the build from template v2c; sha256 asserted) kept as
#     A/final_work/main_text_v2_draft_c.md (must not exist yet);
# (3) the build: build_text_v1c.py's code with its template and output paths replaced.
import hashlib
import os

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
W = A + '/final_work'
V2C_BUILD_SHA = '9773615892f327a4757e44a6d4b2edd7c889e3d273f4b3ddcc55526239b210b8'

REPL = [
    ("R-p 3: 'with fully qualified names' dropped (word limit; the block shows them)",
     ("The statements as Lean prints them, with fully qualified names, in the run of record",),
     ("The statements as Lean prints them in the run of record",)),
    ("R-q 7 f: the scope of L as its folder list gives it",
     ("prove index arithmetic; the session's search found no `#eval` or `#reduce` in any of 89 files ending in `.lean` under",
      "both parties' scratch folders, nor in the four new Lean files of the repository, and the tampered module copies",
      "(controls and samples) were scanned as text, never compiled (L); the driver's scan found none of its forbidden tokens.",
      "The session reports no `#eval`, `#reduce` or stage evaluation of its own (K)."),
     ("prove index arithmetic; the session's search found no `#eval` or `#reduce` in the 89 files ending in `.lean` of both",
      "parties' scratch folders for this milestone, the nanoda snapshot aside, nor in the four new Lean files, and the",
      "tampered module copies (controls and samples) were scanned as text, never compiled (L); the driver's scan found none",
      "of its forbidden tokens. The session reports no `#eval`, `#reduce` or stage evaluation of its own (K).")),
]

src = open(W + '/main_text_v2c_template.md', encoding='utf-8').read()
for label, old_lines, new_lines in REPL:
    old = '\n'.join(old_lines)
    new = '\n'.join(new_lines)
    n = src.count(old)
    assert n == 1, (label, n)
    src = src.replace(old, new)
    print('applied:', label)
dst = W + '/main_text_v2d_template.md'
assert not os.path.exists(dst), dst
with open(dst, 'x', encoding='utf-8') as f:
    f.write(src)
print('template written:', dst)

cur = A + '/final/main_text_v2.md'
data = open(cur, 'rb').read()
assert hashlib.sha256(data).hexdigest() == V2C_BUILD_SHA, 'A/final/main_text_v2.md is not the v2c build'
keep = W + '/main_text_v2_draft_c.md'
with open(keep, 'xb') as f:
    f.write(data)
print('kept the v2c build as', keep)

code = open(W + '/build_text_v1c.py', encoding='utf-8').read()
for old, new in (("TEMPLATE = A + '/final_work/main_text_v1_template_c.md'",
                  "TEMPLATE = A + '/final_work/main_text_v2d_template.md'"),
                 ("OUT = A + '/final/main_text_v1.md'", "OUT = A + '/final/main_text_v2.md'")):
    assert code.count(old) == 1, old
    code = code.replace(old, new)
exec(compile(code, W + '/make_v2d.py (build from build_text_v1c.py)', 'exec'),
     {'__name__': '__main__', '__file__': W + '/make_v2d.py'})
