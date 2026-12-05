#!/usr/bin/env python3
"""Orchestrator (trf): copy tools of the archived plateau mask-arcs round (review_psf) into review_trf with exact
textual replacements; each tool is checked afterwards for left-over constants of the old round. Text only.
usage: python3 -I adapt_tools_trf.py <tool> [<tool> ...]      (names of the table below)"""
import pathlib, sys
SRC = pathlib.Path('/Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites/scratch-archive/'
                   'm2-plateau-mask-arcs-slide-failure-2026-12-01/review_psf')
DST = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad/review_trf')
OLD_SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
          'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
NEW_SP = '/private/tmp/claude-501/s/287161708042/scratchpad'
COMMON = [(OLD_SP, NEW_SP), ('plateau mask arcs and slide failure', 'the top-right footprint cell and first contact'),
          ('psf_nanoda', 'trf_nanoda'), ('review_psf', 'review_trf'), ('psf_orch_evidence', 'trf_orch_evidence'),
          ('olean_compare_psf', 'olean_compare_trf'), ('extra_checks_psf', 'extra_checks_trf')]
TABLE = {
    'extra_checks_psf.py': ('extra_checks_trf.py', []),
    'olean_compare_psf.lean': ('olean_compare_trf.lean', []),
    'stage_nanoda.py': ('stage_nanoda.py', []),
}
for name in sys.argv[1:]:
    new, reps = TABLE[name]
    t = (SRC / name).read_text(encoding='utf-8')
    n = 0
    for old, rep in COMMON + reps:
        n += t.count(old)
        t = t.replace(old, rep)
    left = [b for b in ('psf', 'd6dcfc3d', 'PlateauSlideFailure', 'slide failure', 'efe781ad') if b in t]
    out = DST / new
    assert not out.exists(), out
    out.write_text(t, encoding='utf-8')
    print('%-26s -> %-26s replacements applied %d | left-over old constants: %s' % (name, new, n, left))
