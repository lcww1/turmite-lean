# make_controls_3.py -- build the Phase 2c control inputs under A/controls_3/, from COPIES of a genuine development
# destination (A/dev_evidence_3). The second-round controls C1-C13, C15-C21, C27-C33 are rebuilt with the same changes
# as in make_controls_2.py (that script's code, unchanged except for the target folder); C35 is new. It reads the
# genuine files and writes new files under A/controls_3 only; it starts no process.
# Usage: python3 -I make_controls_3.py GENUINE_EVIDENCE_DIR
import os
import sys

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
SOURCE = A + '/make_controls_2.py'
code = open(SOURCE, encoding='utf-8').read()
old = "CONTROLS = A + '/controls_2'"
assert code.count(old) == 1
code = code.replace(old, "CONTROLS = A + '/controls_3'")
marker = "with open(CONTROLS + '/inputs.txt', 'w', encoding='utf-8') as handle:"
assert code.count(marker) == 1
c35 = '''for tag, line in {
        'C35a': 'run_elab pure ()',
        'C35b': 'run_meta pure ()',
        'C35c': 'builtin_initialize pure ()',
        'C35d': '#compile extra'}.items():
    mask_copy(tag, last_print, line)

'''
code = code.replace(marker, c35 + marker)
namespace = {'__name__': '__main__', '__file__': A + '/make_controls_3.py'}
exec(compile(code, A + '/make_controls_3.py (from make_controls_2.py)', 'exec'), namespace)
