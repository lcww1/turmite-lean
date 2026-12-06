#!/usr/bin/env python3
"""Orchestrator (lrs): make record_run_writes_check_lrs.sh and no_eval_check_lrs.sh from the previous Lean round's
two scripts by replacements with asserted counts. Text only; runs nothing. usage: python3 -I adapt_tools2_lrs.py"""
import pathlib
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
S, D = SP / 'review_trf', SP / 'review_lrs'


def make(src, dst, reps, banned):
    t = (S / src).read_text(encoding='utf-8')
    assert not (D / dst).exists()
    for old, new, n in reps:
        assert t.count(old) == n, (src, old[:50], t.count(old), n)
        t = t.replace(old, new)
    for b in banned:
        assert b not in t, (dst, b)
    (D / dst).write_text(t, encoding='utf-8')
    print('written', dst, len(t.splitlines()), 'lines')


HEAD = ('(the top-right footprint cell and first contact)', '(lower-row separation and the equality case)', 1)
make('record_run_writes_check_trf.sh', 'record_run_writes_check_lrs.sh', [
    HEAD, ('record_run_writes_check_trf.sh', 'record_run_writes_check_lrs.sh', 1),
    ('BASE=d1a25f270b56f988d84e54ae7ff584ecab3006e4', 'BASE=487ffcd11f38bab625d25d65bd7c666d5d6701fd', 1),
    ('2026-12-05 15:35:05 GMT', '2026-12-06 11:40:48 GMT', 1), ("'2026-12-05 15:35:05'", "'2026-12-06 11:40:48'", 1),
], ('trf', 'd1a25f27', '2026-12-05'))
RX1 = "'^(trf|review_trf|trf_inputs_[a-z0-9]+|trf_record|trf_orch_checks|trf_orch_sample_[0-9]+|trf_orch_evidence|trf_orch_stage_inputs|trf_stage_[0-9]+)$'"
RX2 = "'^(trf|review_trf|trf_inputs_[a-z0-9]+|trf_orch_checks|trf_orch_sample_[0-9]+|trf_orch_evidence|trf_orch_stage_inputs|trf_stage_[0-9]+)$'"
make('no_eval_check_trf.sh', 'no_eval_check_lrs.sh', [
    HEAD, ('no_eval_check_trf.sh', 'no_eval_check_lrs.sh', 1),
    (RX1, RX1.replace('trf', 'lrs'), 1), (RX2, RX2.replace('trf', 'lrs'), 1),
    ('trf_nanoda/coverage trf_nanoda/configs', 'lrs_nanoda/coverage lrs_nanoda/configs', 1),
    ('TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean scripts/plateau_top_right_cell/KernelAudit.lean scripts/plateau_top_right_cell/TheoremStatements.lean',
     'TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean scripts/plateau_lower_row_separation/KernelAudit.lean scripts/plateau_lower_row_separation/TheoremStatements.lean', 1),
    ('"$REPO/scripts/plateau_top_right_cell/check_outputs.py" "$REPO/scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh"',
     '"$REPO/scripts/plateau_lower_row_separation/check_outputs.py" "$REPO/scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh"', 1),
], ('trf', 'top_right_cell', 'PlateauTopRightCell', 'FirstContact'))
