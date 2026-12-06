#!/usr/bin/env python3
"""Orchestrator (lrs): make verify_commit_lrs.py from review_trf/verify_commit_trf.py by replacements with asserted
counts. Text only; runs nothing. usage: python3 -I adapt_verify_commit_lrs.py"""
import pathlib
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
t = (SP / 'review_trf/verify_commit_trf.py').read_text(encoding='utf-8')
OUT = SP / 'review_lrs/verify_commit_lrs.py'
assert not OUT.exists()
REPS = [
    ('Orchestrator (the top-right footprint cell and first contact)', 'Orchestrator (lower-row separation and the equality case)', 1),
    ('verify_commit_trf.py', 'verify_commit_lrs.py', 1),
    ('BASE = "d1a25f270b56f988d84e54ae7ff584ecab3006e4"', 'BASE = "487ffcd11f38bab625d25d65bd7c666d5d6701fd"', 1),
    ('GRAND = "0b4e7273aab33e7ae6c0e531bb8128e4a28eac67"', 'GRAND = "7a95453df0f53d9198a1a13a4c63502d37d3c60f"', 1),
    ('REC = "docs/m2_top_right_cell_first_contact_instruction_verbatim.md"', 'REC = "docs/m2_lower_row_separation_equality_case_instruction_verbatim.md"', 1),
    ('REC_SHA = "2de459a065124d6f06d277c97dd4b5bf8b6a65d582331c5f6137639e695663be"', 'REC_SHA = "6912325395e2c439d632f73900a5f85367447f6b80adf1f8b5818ebcf78b4e03"', 1),
    ('MODULE = "TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean"', 'MODULE = "TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean"', 1),
    ('MODULE_SHA = "ae0c51e0a7cd452c47d2fd8108ea4d7090bf1d032ace0cb3718bfe3759b0fb64"', 'MODULE_SHA = "b22d39e34bb106c2319cf2d593f03914e8ced3af2d47efeabc820d6be6d857df"', 1),
    ('EV = "docs/m2_top_right_cell_first_contact_evidence/"', 'EV = "docs/m2_lower_row_separation_equality_case_evidence/"', 1),
    ('/baseline_trf/', '/baseline_lrs/', 2),
    ('(BASE, "d1a25f27"), (GRAND, "0b4e7273"), ',
     '(BASE, "487ffcd1"), (GRAND, "7a95453d"), ("d1a25f270b56f988d84e54ae7ff584ecab3006e4", "d1a25f27"), ("0b4e7273aab33e7ae6c0e531bb8128e4a28eac67", "0b4e7273"), ', 1),
    ('              ("AGENTS.md", lambda p: p == "AGENTS.md"))',
     '              ("AGENTS.md", lambda p: p == "AGENTS.md"),\n'
     '              ("the earlier audit and its record (docs/m2_top_right_first_contact_shared_base_curve_*.md)",\n'
     '               lambda p: p in ("docs/m2_top_right_first_contact_shared_base_curve_audit.md",\n'
     '                               "docs/m2_top_right_first_contact_shared_base_curve_instruction_verbatim.md")))', 1),
]
for old, new, n in REPS:
    assert t.count(old) == n, (old, t.count(old))
    t = t.replace(old, new)
for left in ('trf', 'top_right_cell', 'PlateauTopRightCell', 'FirstContact'):
    assert left not in t, left
OUT.write_text(t, encoding='utf-8')
print('written', OUT, len(t.splitlines()), 'lines')
