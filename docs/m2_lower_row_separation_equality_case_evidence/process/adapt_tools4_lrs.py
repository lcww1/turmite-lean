#!/usr/bin/env python3
"""Orchestrator (lrs): make subagent_process_commands_lrs.py, my_process_commands_lrs.py, privacy_counts_lrs.py and
my_name_check_lrs.py from the previous Lean round's scripts by replacements with asserted counts. Text only; runs
nothing. usage: python3 -I adapt_tools4_lrs.py"""
import pathlib
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
S, D = SP / 'review_trf', SP / 'review_lrs'
HEAD = ('(the top-right footprint cell and first contact)', '(lower-row separation and the equality case)', 1)


def make(stem, reps, banned=('trf', 'top_right_cell', 'PlateauTopRightCell')):
    src, dst = stem + '_trf.py', stem + '_lrs.py'
    t = (S / src).read_text(encoding='utf-8')
    assert not (D / dst).exists()
    k = t.count(src)
    assert k >= 1, src
    t = t.replace(src, dst)
    for old, new, n in [HEAD] + reps:
        assert t.count(old) == n, (src, old[:60], t.count(old), n)
        t = t.replace(old, new)
    for b in banned:
        assert b not in t, (dst, b, [l for l in t.split('\n') if b in l][:3])
    (D / dst).write_text(t, encoding='utf-8')
    print('written', dst, len(t.splitlines()), 'lines; own name replaced', k, 'x')


make('subagent_process_commands', [])
make('my_process_commands', [])
make('privacy_counts', [
    ("OWN = ('TurmiteLean/Highways/PlateauTopRightCell', 'docs/m2_top_right_cell_first_contact', 'scripts/plateau_top_right_cell')",
     "OWN = ('TurmiteLean/Highways/PlateauLowerRowSeparation', 'docs/m2_lower_row_separation_equality_case', 'scripts/plateau_lower_row_separation')", 1),
    ("'baseline_trf/untracked.sha256'", "'baseline_lrs/untracked.sha256'", 1),
    ("'review_trf/agent_id.txt'", "'review_lrs/agent_id.txt'", 1),
])
make('my_name_check', [])
