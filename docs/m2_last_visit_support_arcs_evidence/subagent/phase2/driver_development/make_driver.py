"""Make the four program files of the focused driver scripts/plateau_last_visit_support_arcs/ from the model
scripts/plateau_north_edge_history/ (maker: the Phase 1/2 subagent). Text processing only; it starts no process.

Every change is an exact textual replacement whose number of applications is asserted. The global name replacements
(class (a)) are applied first, then the specific replacements (classes (b) to (e)) on the result, so that text inserted
by (d) and (e) (which names docs/m2_p3_north_edge_history_forcing_audit.md and scripts/plateau_north_edge_history/) is
never touched by (a). Each new file is written once (exclusive creation, mode 0o644). The table of every replacement is
written to the file named by the second argument.

Usage: python3 -I make_driver.py NEW_DIRECTORY TABLE_FILE
"""
import os
import sys
import textwrap

WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
MODEL = WT + '/scripts/plateau_north_edge_history'
NEW = sys.argv[1]
TABLE = sys.argv[2]
assert NEW == WT + '/scripts/plateau_last_visit_support_arcs', NEW

TARGETS = ['topRight_cell_north_history_eq_natParity_last_pass', 'topRight_cell_last_pass_exchanged',
           'topRight_cell_side_history_eq_natParity_last_pass', 'not_both_entry_sides_support_of_gap_three']
NS = 'TurmiteLean.Highways.PlateauLastVisitSupportArcs'

# The words of (d) for the theorems, the milestone and the sources (Phase 2 brief, D4 (d)), ASCII.
D_WHICH = ('for the top-right footprint cell c of a pair of odd returns u < v with equal blank return data, that some '
           'lap k < u visits c, no lap strictly between k and u visits c, and the history label at the return u of the '
           'south side of the north neighbour of c is the parity of k + 1; that every such lap k exchanges c; that the '
           'history label at the return u of every side of c is the parity of k + 1; and, at the gap v = u + rho + 3, '
           'that at no cell of the lattice both entry sides carry the label difference 1 (the lemma proposed at lines '
           '124 to 137 of docs/m2_p3_north_edge_history_forcing_audit.md, two consequences derived on paper in its '
           'section 3, and an argument stated in the commission of this milestone)')
D_MILESTONE = ('the M2 milestone of 2026-12-12 on the last visit to the top-right cell and the exclusion of two support '
               'arcs')
assert D_WHICH.isascii() and D_MILESTONE.isascii()

GLOBAL = [('PlateauNorthEdgeHistory', 'PlateauLastVisitSupportArcs'),
          ('plateau_north_edge_history', 'plateau_last_visit_support_arcs'),
          ('north-edge-history', 'last-visit-support-arcs')]
GLOBAL_COUNTS = {'KernelAudit.lean': (7, 5, 1), 'TheoremStatements.lean': (4, 0, 1),
                 'check_outputs.py': (5, 15, 8), 'verify_plateau_north_edge_history.sh': (8, 24, 1)}
NEW_NAMES = {'KernelAudit.lean': 'KernelAudit.lean', 'TheoremStatements.lean': 'TheoremStatements.lean',
             'check_outputs.py': 'check_outputs.py',
             'verify_plateau_north_edge_history.sh': 'verify_plateau_last_visit_support_arcs.sh'}

IMPORTS_OLD = ('import TurmiteLean.Highways.PlateauLastVisitSupportArcs.ColumnHistory\n'
               'import TurmiteLean.Highways.PlateauLastVisitSupportArcs.GapThreeCriterion\n')
IMPORTS_NEW = ('import TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit\n'
               'import TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs\n')


def specifics(name, text):
    """The (b) to (e) replacements of one file, on its text after (a): a list of (old, new, count, class)."""
    lines = text.split('\n')
    if name == 'KernelAudit.lean':
        return [
            (IMPORTS_OLD, IMPORTS_NEW, 1, 'b'),
            ('-- The three helpers are taken unchanged from scripts/plateau_all_gap_sharing/KernelAudit.lean.',
             '-- The three helpers are taken unchanged from scripts/plateau_north_edge_history/KernelAudit.lean.', 1, 'd'),
        ]
    if name == 'TheoremStatements.lean':
        comment_old = lines[3] + '\n'
        assert comment_old.startswith('-- The signatures of the two public plateau last-visit-support-arcs theorems '
                                      '(which prove, ')
        assert comment_old.endswith('full implicit parameters included.\n')
        comment_new = ('-- The signatures of the four public plateau last-visit-support-arcs theorems (which prove, '
                       + D_WHICH + '), full implicit parameters included.\n')
        blocks_old = ('set_option pp.proofs true in\n'
                      '#check @TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_even_and_south_history_eq_north_history\n'
                      'set_option pp.proofs true in\n'
                      '#check @TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_visit_iff_north_history_odd_of_gap_three\n')
        assert '\n'.join(lines[4:8]) + '\n' == blocks_old
        blocks_new = ''.join('set_option pp.proofs true in\n#check @' + NS + '.' + t + '\n' for t in TARGETS)
        return [
            (IMPORTS_OLD, IMPORTS_NEW, 1, 'b'),
            (comment_old, comment_new, 1, 'e'),
            (blocks_old, blocks_new, 1, 'e'),
        ]
    if name == 'check_outputs.py':
        return [
            ('must be one of the two target short names', 'must be one of the four target short names', 1, 'c'),
            ('and no public theorem other than the two targets.', 'and no public theorem other than the four targets.',
             1, 'c'),
            ('one of topRight_cell_even_and_south_history_eq_north_history, '
             'topRight_cell_visit_iff_north_history_odd_of_gap_three, is a record\'s identity.',
             'one of ' + ', '.join(TARGETS) + ', is a record\'s identity.', 1, 'c'),
            ('holds exactly two signature blocks,', 'holds exactly four signature blocks,', 1, 'c'),
            ('declarations: 2 public theorems, P private', 'declarations: 4 public theorems, P private', 1, 'c'),
            ('Declarations by defining module: ColumnHistory n1, GapThreeCriterion n2.',
             'Declarations by defining module: LastVisit n1, SupportArcs n2.', 1, 'b'),
            ('Signatures captured for 2 public theorems;', 'Signatures captured for 4 public theorems;', 1, 'c'),
            ("TARGET_NAMES = ('topRight_cell_even_and_south_history_eq_north_history', "
             "'topRight_cell_visit_iff_north_history_odd_of_gap_three')",
             'TARGET_NAMES = (' + ', '.join("'" + t + "'" for t in TARGETS) + ')', 1, 'c'),
        ]
    if name == 'verify_plateau_north_edge_history.sh':
        header_old = '\n'.join(lines[1:9]) + '\n'
        assert lines[1] == ('# The focused driver for the plateau last-visit-support-arcs declarations: the new modules '
                            'TurmiteLean.Highways.'), lines[1]
        assert lines[8] == '# section 6 of docs/m2_strict_gap_visit_forcing_audit.md).', lines[8]
        body = ('PlateauLastVisitSupportArcs.LastVisit and .SupportArcs of ' + D_MILESTONE + ', which prove, '
                + D_WHICH + '.')
        wrapped = textwrap.wrap(body, width=118, break_on_hyphens=False, break_long_words=False)
        header_new = lines[1] + '\n' + ''.join('# ' + w + '\n' for w in wrapped)
        for w in header_new.split('\n'):
            assert len(w) <= 120, w
        joined = ' '.join(w[2:] for w in header_new.split('\n')[1:] if w)
        assert D_MILESTONE in joined and D_WHICH in joined
        return [
            (header_old, header_new, 1, 'd'),
            ('lake build TurmiteLean.Highways.PlateauLastVisitSupportArcs.ColumnHistory '
             'TurmiteLean.Highways.PlateauLastVisitSupportArcs.GapThreeCriterion',
             'lake build TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit '
             'TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs', 1, 'b'),
            ('of the two public theorems (TheoremStatements.lean)', 'of the four public theorems (TheoremStatements.lean)',
             1, 'c'),
            ('# surface is exactly the two theorems topRight_cell_even_and_south_history_eq_north_history and\n'
             '# topRight_cell_visit_iff_north_history_odd_of_gap_three, in the sense that the module sources declare no '
             'public\n'
             '# theorem other than these two\n',
             '# surface is exactly the four theorems topRight_cell_north_history_eq_natParity_last_pass,\n'
             '# topRight_cell_last_pass_exchanged, topRight_cell_side_history_eq_natParity_last_pass and\n'
             '# not_both_entry_sides_support_of_gap_three, in the sense that the module sources declare no public\n'
             '# theorem other than these four\n', 1, 'c'),
            ('and the captured signatures of the two equal, byte for', 'and the captured signatures of the four equal, byte for',
             1, 'c'),
        ]
    raise AssertionError(name)


def show(s):
    return repr(s) if len(s) <= 300 else repr(s[:150]) + ' ... ' + repr(s[-120:]) + f' ({len(s)} characters)'


rows = []
outputs = {}
for name in ['KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'verify_plateau_north_edge_history.sh']:
    with open(os.path.join(MODEL, name), 'rb') as handle:
        data = handle.read()
    text = data.decode('utf-8')
    for (old, new), expected in zip(GLOBAL, GLOBAL_COUNTS[name]):
        found = text.count(old)
        assert found == expected, (name, old, found, expected)
        text = text.replace(old, new)
        rows.append((name, 'a', found, old, new))
    for old, new, expected, cls in specifics(name, text):
        found = text.count(old)
        assert found == expected, (name, cls, show(old), found, expected)
        text = text.replace(old, new)
        rows.append((name, cls, found, old, new))
    outputs[NEW_NAMES[name]] = text

# Residues: nothing of the model's modules or targets may remain outside the texts that (d) inserts on purpose.
for new_name, text in outputs.items():
    for residue in ('NorthEdgeHistory', 'ColumnHistory', 'GapThreeCriterion', 'even_and_south_history',
                    'visit_iff_north_history', 'strict_gap_visit', '(F1)', '(F2)', '2026-12-10', 'two public',
                    '2 public', 'two target', 'these two', 'exactly two'):
        assert residue not in text, (new_name, residue)
    for t in TARGETS:
        assert t in text or new_name in ('KernelAudit.lean',), (new_name, t)

os.makedirs(NEW, exist_ok=False) if not os.path.isdir(NEW) else None
for new_name, text in outputs.items():
    path = os.path.join(NEW, new_name)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    with os.fdopen(fd, 'wb') as handle:
        handle.write(text.encode('utf-8'))

with open(TABLE, 'x', encoding='utf-8') as handle:
    handle.write('file | class | count | old text | new text\n')
    for name, cls, found, old, new in rows:
        handle.write(f'{name} | ({cls}) | {found} | {show(old)} | {show(new)}\n')
    per = {}
    for name, cls, found, _, _ in rows:
        per[(name, cls)] = per.get((name, cls), 0) + found
    handle.write('\nApplications per file and class:\n')
    for (name, cls), total in sorted(per.items()):
        handle.write(f'{name} ({cls}): {total}\n')
print('written:', sorted(outputs))
for (name, cls), total in sorted(per.items()) if False else []:
    pass
