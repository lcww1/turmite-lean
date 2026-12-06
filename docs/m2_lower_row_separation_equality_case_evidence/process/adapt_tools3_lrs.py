#!/usr/bin/env python3
"""Orchestrator (lrs): make check_subagent_stage_lrs.py and compare_placed_lrs.py from the previous Lean round's
scripts by replacements with asserted counts. Text only; runs nothing. usage: python3 -I adapt_tools3_lrs.py"""
import pathlib, re
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
S, D = SP / 'review_trf', SP / 'review_lrs'


def make(src, dst, reps, banned):
    t = (S / src).read_text(encoding='utf-8')
    assert not (D / dst).exists()
    for old, new, n in reps:
        assert t.count(old) == n, (src, old[:60], t.count(old), n)
        t = t.replace(old, new)
    for b in banned:
        assert b not in t, (dst, b)
    (D / dst).write_text(t, encoding='utf-8')
    print('written', dst, len(t.splitlines()), 'lines')
    return t


make('check_subagent_stage_trf.py', 'check_subagent_stage_lrs.py', [
    ('Orchestrator (trf)', 'Orchestrator (lrs)', 1),
    ('check_subagent_stage_trf.py', 'check_subagent_stage_lrs.py', 1),
    ("EV = 'docs/m2_top_right_cell_first_contact_evidence/'", "EV = 'docs/m2_lower_row_separation_equality_case_evidence/'", 1),
    ("AGREED = ('verify_parity_output.txt', 'focused_f2_f3/', 'focused_f2_f3_run/', 'focused/', 'focused_run/', 'parity_run/', 'subagent/')",
     "AGREED = ('verify_parity_output.txt', 'focused_f2_f3/', 'focused_f2_f3_run/', 'focused_top_right_cell/',\n"
     "          'focused_top_right_cell_run/', 'focused/', 'focused_run/', 'parity_run/', 'subagent/')", 1),
], ('trf', 'top_right_cell_first_contact'))

old_frozen = re.search(r"FROZEN = \{\n.*?\n\}\n", (S / 'compare_placed_trf.py').read_text(encoding='utf-8'), re.S).group(0)
NEW_FROZEN = """FROZEN = {
    'docs/m2_lower_row_separation_equality_case_instruction_verbatim.md': '6912325395e2c439d632f73900a5f85367447f6b80adf1f8b5818ebcf78b4e03',
    'TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean': 'b22d39e34bb106c2319cf2d593f03914e8ced3af2d47efeabc820d6be6d857df',
    'scripts/plateau_lower_row_separation/KernelAudit.lean': '9da54d28c4c18aea6ca328f4a7cbd765deb85cd474b499ba1a95abcfa6a10f31',
    'scripts/plateau_lower_row_separation/TheoremStatements.lean': 'e2276e17c5d08357d9dc9d995556130cee290e5d8f1ed9455cb77f8888f08305',
    'scripts/plateau_lower_row_separation/check_outputs.py': 'fbaf252c42816e3a7daf3ceba1400fb11c8ffe9d8a426b8fc83c86f781ca939f',
    'scripts/plateau_lower_row_separation/expected_theorem_statements.txt': '4981a0b6644f0e9155545b2ead58384c76c7b293e08bbb1a86862904c2206db8',
    'scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh': 'aeb95456f14cd8c222e696bcbfe5f03beee11e8977074831d49841925bf5011a',
}
"""
make('compare_placed_trf.py', 'compare_placed_lrs.py', [
    ('Orchestrator (the top-right footprint cell and first contact)', 'Orchestrator (lower-row separation and the equality case)', 1),
    ('compare_placed_trf.py <staging root (.../trf_stage_<N>)>', 'compare_placed_lrs.py <staging root (.../lrs_stage_<N>)>', 1),
    (old_frozen, NEW_FROZEN, 1),
    ("EV = 'docs/m2_top_right_cell_first_contact_evidence'", "EV = 'docs/m2_lower_row_separation_equality_case_evidence'", 1),
    ("REPORT = 'docs/m2_top_right_cell_first_contact_report.md'", "REPORT = 'docs/m2_lower_row_separation_equality_case_report.md'", 1),
    ("OWN = ['TurmiteLean/Highways/PlateauTopRightCell', 'scripts/plateau_top_right_cell', EV, REPORT,\n"
     "       'docs/m2_top_right_cell_first_contact_instruction_verbatim.md']",
     "OWN = ['TurmiteLean/Highways/PlateauLowerRowSeparation', 'scripts/plateau_lower_row_separation', EV, REPORT,\n"
     "       'docs/m2_lower_row_separation_equality_case_instruction_verbatim.md']", 1),
], ('trf', 'top_right_cell', 'PlateauTopRightCell', 'FirstContact', 'ae0c51e0'))
