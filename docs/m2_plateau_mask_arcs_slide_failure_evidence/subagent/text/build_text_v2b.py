# build_text_v2b.py -- assemble A/final/main_text_v2.md from main_text_v2b_template.md (the trimmed second-version
# template): build_text_v1c.py's code, unchanged except for its template and output paths (the same five insertions
# by script: snapshot, statements, F1, inventory, inventory line). Starts no process.
A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
code = open(A + '/final_work/build_text_v1c.py', encoding='utf-8').read()
for old, new in (("TEMPLATE = A + '/final_work/main_text_v1_template_c.md'",
                  "TEMPLATE = A + '/final_work/main_text_v2b_template.md'"),
                 ("OUT = A + '/final/main_text_v1.md'", "OUT = A + '/final/main_text_v2.md'")):
    assert code.count(old) == 1, old
    code = code.replace(old, new)
exec(compile(code, A + '/final_work/build_text_v2b.py (from build_text_v1c.py)', 'exec'),
     {'__name__': '__main__', '__file__': A + '/final_work/build_text_v2b.py'})
