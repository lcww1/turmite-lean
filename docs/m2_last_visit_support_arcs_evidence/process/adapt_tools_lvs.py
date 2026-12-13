#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): copy tools of the previous Lean round (review_neh) into
review_lvs with textual replacements; afterwards each tool is listed with its left-over constants of the old round,
for a reading by hand. Refuses to overwrite. Text only. In every tool: the token neh becomes lvs; the old subject
head becomes this round's; the repository path becomes the isolated worktree's; the old round's stems become this
round's; then the job's own replacements, each of which must occur.
usage: python3 -I adapt_tools_lvs.py <job> [<job> ...]    (a key of JOBS, or 'generic:<old name>')"""
import pathlib, re, sys
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC, DST = SP / 'review_neh', SP / 'review_lvs'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
BASE_OLD, BASE_NEW = '0145710df90a1a7da935e727d1d2a663ade05bcd', 'a3d09ee7552b9c49e2bb9e47fb9b5db48547c471'
TOKEN = re.compile(r'(?<![A-Za-z0-9])neh(?![A-Za-z0-9])')
HEAD = 'Orchestrator (neh, the north-edge history criterion at the shortest strict gap)'
SUBJECT = 'Orchestrator (lvs, last visit and two support arcs)'
COMMON = [
    ('/Users/liamwelsh/Claude/turmite-lean', WT),
    ('m2_north_edge_history_shortest_gap', 'm2_last_visit_support_arcs'),
    ('TurmiteLean/Highways/PlateauNorthEdgeHistory', 'TurmiteLean/Highways/PlateauLastVisitSupportArcs'),
    ('scripts/plateau_north_edge_history', 'scripts/plateau_last_visit_support_arcs'),
    ("'PlateauNorthEdgeHistory' in path", "'PlateauLastVisitSupportArcs' in path"),
]
FILE_NAMES = [('ColumnHistory.lean', 'LastVisit.lean'), ('GapThreeCriterion.lean', 'SupportArcs.lean'),
              ('verify_plateau_north_edge_history.sh', 'verify_plateau_last_visit_support_arcs.sh')]
JOBS = {
    'cite_check_lvs.py': ('cite_check_neh.py', 'cite_check_lvs.py', [
        ("lvs_inputs_open/commission_lvs.txt'", "lvs_inputs_open/commission_lvs.txt'"),
        ('the commission (56 lines)', 'the commission (93 lines)'),
    ]),
    'decl_cite_check_lvs.py': ('decl_cite_check_neh.py', 'decl_cite_check_lvs.py', []),
    'compare_placed_lvs.py': ('compare_placed_neh.py', 'compare_placed_lvs.py', FILE_NAMES + [
        ('(in this round the\naccepted verifier ran in a disposable checkout, so its fourteen outputs reach the folder through the staging tree)',
         '(the\naccepted verifier ran in a disposable checkout, so its fourteen outputs reach the folder through the staging tree)'),
    ]),
    'verify_commit_lvs.py': ('verify_commit_neh.py', 'verify_commit_lvs.py', FILE_NAMES + [
        ('BASE = "0145710df90a1a7da935e727d1d2a663ade05bcd"', 'BASE = "a3d09ee7552b9c49e2bb9e47fb9b5db48547c471"'),
        ('GRAND = "de9e66fe2d18c6b47dfeeffcb2a1b62f6803e509"', 'GRAND = "757cc56e45ef3dccad6243ed64e2ae40917d91c4"'),
        ('BEV = "docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence/"', 'BEV = "docs/m2_north_edge_history_shortest_gap_evidence/"'),
        ('BREP = "docs/m2_all_gap_visit_criterion_next_lap_sharing_report.md"', 'BREP = "docs/m2_north_edge_history_shortest_gap_report.md"'),
        ('STD44', 'STD49'),
        ('                      ("focused/", "plateau_all_gap_sharing")):',
         '                      ("focused_all_gap_sharing/", "plateau_all_gap_sharing"), ("focused/", "plateau_north_edge_history")):'),
        ('assert len(STD49) == 44', 'assert len(STD49) == 49'),
        ('the 44 standard outputs (14 at its root, 5 in each of six focused folders)', 'the 49 standard outputs (14 at its root, 5 in each of seven focused folders)'),
        ('the evidence folder that the commission names for the 44 outputs', 'the evidence folder that the commission names for the 49 outputs'),
        ('"docs/m2_strict_gap_visit_forcing_audit.md"', '"docs/m2_p3_north_edge_history_forcing_audit.md"'),
        ('"docs/m2_strict_gap_visit_forcing_instruction_verbatim.md"', '"docs/m2_p3_north_edge_history_forcing_instruction_verbatim.md"'),
        ('("the accepted modules\' directories TurmiteLean/Highways/PlateauSouthSupportSide/, PlateauFirstContactVisitCount/ and PlateauAllGapSharing/",',
         '("the accepted modules\' directories TurmiteLean/Highways/PlateauSouthSupportSide/, PlateauFirstContactVisitCount/, PlateauAllGapSharing/, PlateauFirstContact/ and PlateauNorthEdgeHistory/",'),
        ('"TurmiteLean/Highways/PlateauAllGapSharing/"))),',
         '"TurmiteLean/Highways/PlateauAllGapSharing/", "TurmiteLean/Highways/PlateauFirstContact/", "TurmiteLean/Highways/PlateauNorthEdgeHistory/"))),'),
        ('("the model driver scripts/plateau_all_gap_sharing/ (five files)", lambda p: p.startswith("scripts/plateau_all_gap_sharing/")))',
         '("the model driver scripts/plateau_north_edge_history/ (five files)", lambda p: p.startswith("scripts/plateau_north_edge_history/")))'),
        ('"the last Lean round\'s report (docs/m2_all_gap_visit_criterion_next_lap_sharing_report.md) and its verbatim record"',
         '"the last Lean round\'s report (docs/m2_north_edge_history_shortest_gap_report.md) and its verbatim record"'),
        ('(BASE, "0145710d"), (GRAND, "de9e66fe"), ("0a9680affec2892970485187bed6015164346875", "0a9680af")',
         '(BASE, "a3d09ee7"), (GRAND, "757cc56e"), ("0145710df90a1a7da935e727d1d2a663ade05bcd", "0145710d"), ("0a9680affec2892970485187bed6015164346875", "0a9680af")'),
    ]),
    'outputs_identity_check_lvs.py': ('outputs_identity_check_neh.py', 'outputs_identity_check_lvs.py', [
        ("BASE = '0145710df90a1a7da935e727d1d2a663ade05bcd'", "BASE = 'a3d09ee7552b9c49e2bb9e47fb9b5db48547c471'"),
        ("OLDD = 'docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence/'", "OLDD = 'docs/m2_north_edge_history_shortest_gap_evidence/'"),
        ('eight runs of record', 'nine runs of record'),
        ('docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence/ (its root), both as blobs of the parent commit\n0145710d',
         'docs/m2_north_edge_history_shortest_gap_evidence/ (its root), both as blobs of the parent commit\na3d09ee7'),
        ('of each of the SIX inherited', 'of each of the SEVEN inherited'),
        ('focused_south_support_side/, focused_first_contact_visit_count/ and focused/, as parent blobs',
         'focused_south_support_side/, focused_first_contact_visit_count/, focused_all_gap_sharing/ and focused/, as parent blobs'),
        ('assert len(sys.argv) in (10, 11), __doc__', 'assert len(sys.argv) in (11, 12), __doc__'),
        ("        ('all-gap-sharing', 8, 'focused/', 'plateau_all_gap_sharing'))",
         "        ('all-gap-sharing', 8, 'focused_all_gap_sharing/', 'plateau_all_gap_sharing'),\n        ('north-edge-history', 9, 'focused/', 'plateau_north_edge_history'))"),
        ("STEM = 'plateau_north_edge_history'", "STEM = 'plateau_last_visit_support_arcs'"),
        ("d3 = sys.argv[9].rstrip('/') + '/'", "d3 = sys.argv[10].rstrip('/') + '/'"),
        ("dev = (sys.argv[10].rstrip('/') + '/') if len(sys.argv) > 10 else None", "dev = (sys.argv[11].rstrip('/') + '/') if len(sys.argv) > 11 else None"),
        ('toolchain.txt of the eight destinations equal', 'toolchain.txt of the nine destinations equal'),
        ('<first-contact-visit-count ru', '<first-contact-visit-count ru'),
    ]),
    'check_subagent_stage_lvs.py': ('check_subagent_stage_neh.py', 'check_subagent_stage_lvs.py', [
        ("          'focused_all_gap_sharing/', 'focused_all_gap_sharing_run/',\n",
         "          'focused_all_gap_sharing/', 'focused_all_gap_sharing_run/',\n"
         "          'focused_north_edge_history/', 'focused_north_edge_history_run/',\n"),
    ]),
}
LEFT = re.compile(r'neh|0145710d|de9e66fe|north_edge|north-edge|NorthEdge|11,?732|10,?980|(?<![0-9a-f])116(?![0-9a-f])|'
                  r'ColumnHistory|GapThreeCriterion|Claude/turmite-lean|\bseven\b|\bsix\b|\beight\b|\b44\b|(?<![0-9])56(?![0-9])|2026-12-1[01]')
for job in sys.argv[1:]:
    if job.startswith('generic:'):
        src = job.split(':', 1)[1]; new, reps = TOKEN.sub('lvs', src), []
    else:
        src, new, reps = JOBS[job]
    t = (SRC / src).read_text(encoding='utf-8')
    n = len(TOKEN.findall(t)); t = TOKEN.sub('lvs', t)
    n += t.count(HEAD.replace('neh', 'lvs', 1)); t = t.replace(HEAD.replace('neh', 'lvs', 1), SUBJECT)
    for old, rep in COMMON:
        n += t.count(old); t = t.replace(old, rep)
    for old, rep in reps:
        k = t.count(old); assert k >= 1, (job, old[:80]); n += k; t = t.replace(old, rep)
    out = DST / new
    assert not out.exists(), out
    out.write_text(t, encoding='utf-8')
    print('%-34s <- %-34s replacements %3d | lines %4d' % (new, src, n, t.count('\n')))
    for i, line in enumerate(t.split('\n'), 1):
        if LEFT.search(line):
            print('      left-over, line %d: %s' % (i, line.strip()[:200]))
