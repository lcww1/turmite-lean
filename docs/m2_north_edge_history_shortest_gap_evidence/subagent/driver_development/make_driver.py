"""Text processing only: make the four program files of the focused driver
/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_north_edge_history/ from the BYTES of the model
/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_all_gap_sharing/ (Phase 2 of the north-edge history milestone,
D4 and D5 of the orchestrating session's brief).

It reads the four model program files (never changed), creates the new directory (it must not exist) and writes each
new file ONCE, by exclusive creation: KernelAudit.lean, TheoremStatements.lean, check_outputs.py and
verify_plateau_north_edge_history.sh. The fifth file, expected_theorem_statements.txt, is NOT made here: it is Lean's
output (D5). It also writes the table /private/tmp/claude-501/s/287161708042/scratchpad/neh/driver_replacements.txt
(exclusive creation).

Every change is an exact substring replacement. Before it is applied, the number of occurrences of its old text in
the CURRENT text of the file is asserted to equal the number written in the list below; the replacements of one file
are applied in the listed order (the order matters only where a later old text would occur in an earlier new text,
which the final assertions exclude). After all replacements, the script asserts that no old name survives except where
a listed replacement put it on purpose. It starts no process and touches nothing else.
"""
import hashlib
import os
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODEL = REPO + '/scripts/plateau_all_gap_sharing'
NEW = REPO + '/scripts/plateau_north_edge_history'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'

T1 = 'topRight_cell_even_and_south_history_eq_north_history'
T2 = 'topRight_cell_visit_iff_north_history_odd_of_gap_three'

# The words of (d) of the brief, verbatim after "which prove,".
D_WORDS = ('which prove, for the top-right footprint cell c of a pair of odd returns u < v with equal blank return '
           'data, that the symbol of c at the return u is even and that the history labels at the return u of the '
           'south side of c and of the south side of its north neighbour are equal, and, at the gap v = u + rho + 3, '
           'that the lap u + rho visits a cell of the base curve of the south side of c exactly when the history label '
           'at the return u of the south side of the north neighbour of c is 1 (the statements (F1) and (F2) of section '
           '6 of docs/m2_strict_gap_visit_forcing_audit.md)')

SHELL_HEADER_OLD = (
    '# The focused driver for the plateau all-gap-sharing declarations: the new modules TurmiteLean.Highways.\n'
    '# PlateauAllGapSharing.VisitCriterion and .NextLapSharing of the M2 milestone of 2026-12-09 on the all-gap\n'
    '# visit criterion, which prove, at every admissible gap, that a first-contact cell shares the base curve of the south\n'
    '# side of the top-right footprint cell exactly when the lap u + rho visits a cell of that curve (the criterion of\n'
    '# section 4 of docs/m2_larger_gap_first_contact_shared_curve_audit.md), and that it does so if that south side lies\n'
    '# on the origin curve of the lap u + rho + 1.\n')
SHELL_HEADER_NEW = (
    '# The focused driver for the plateau north-edge-history declarations: the new modules TurmiteLean.Highways.\n'
    '# PlateauNorthEdgeHistory.ColumnHistory and .GapThreeCriterion of the M2 milestone of 2026-12-10 on the north-edge\n'
    '# history criterion at the shortest strict gap, which prove, for the top-right footprint cell c of a pair of odd\n'
    '# returns u < v with equal blank return data, that the symbol of c at the return u is even and that the history\n'
    '# labels at the return u of the south side of c and of the south side of its north neighbour are equal, and, at the\n'
    '# gap v = u + rho + 3, that the lap u + rho visits a cell of the base curve of the south side of c exactly when the\n'
    '# history label at the return u of the south side of the north neighbour of c is 1 (the statements (F1) and (F2) of\n'
    '# section 6 of docs/m2_strict_gap_visit_forcing_audit.md).\n')
SHELL_TARGETS_OLD = (
    '# surface is exactly the two theorems topRight_cell_shares_iff_visit and topRight_cell_shares_of_onGamma_succ, in the\n'
    '# sense that the module sources declare no public theorem other than these two\n')
SHELL_TARGETS_NEW = (
    '# surface is exactly the two theorems topRight_cell_even_and_south_history_eq_north_history and\n'
    '# topRight_cell_visit_iff_north_history_odd_of_gap_three, in the sense that the module sources declare no public\n'
    '# theorem other than these two\n')
SHELL_BUILD_OLD = ('lake build TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion '
                   'TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing\n')
SHELL_BUILD_NEW = ('lake build TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory '
                   'TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion\n')
STATEMENTS_COMMENT_OLD = (
    '(at every admissible gap, a first-contact cell shares the base curve of the south side of the top-right footprint '
    'cell exactly when the lap u + rho visits a cell of that curve, the criterion of section 4 of '
    'docs/m2_larger_gap_first_contact_shared_curve_audit.md, and it does so if that south side lies on the origin curve '
    'of the lap u + rho + 1)')
STATEMENTS_COMMENT_NEW = '(' + D_WORDS + ')'
KERNEL_TAKEN_OLD = ('-- The three helpers are taken unchanged from '
                    'scripts/plateau_first_contact_visit_count/KernelAudit.lean.\n')
KERNEL_TAKEN_NEW = '-- The three helpers are taken unchanged from scripts/plateau_all_gap_sharing/KernelAudit.lean.\n'

# (new file name, model file name, [(old, new, asserted count, class), ...] in order of application)
PLAN = [
    ('KernelAudit.lean', 'KernelAudit.lean', [
        ('VisitCriterion', 'ColumnHistory', 1, '(b)'),
        ('NextLapSharing', 'GapThreeCriterion', 1, '(b)'),
        ('PlateauAllGapSharing', 'PlateauNorthEdgeHistory', 7, '(a)'),
        ('plateau_all_gap_sharing', 'plateau_north_edge_history', 5, '(a)'),
        ('all-gap-sharing', 'north-edge-history', 1, '(a)'),
        (KERNEL_TAKEN_OLD, KERNEL_TAKEN_NEW, 1, '(d)'),
    ]),
    ('TheoremStatements.lean', 'TheoremStatements.lean', [
        ('VisitCriterion', 'ColumnHistory', 1, '(b)'),
        ('NextLapSharing', 'GapThreeCriterion', 1, '(b)'),
        (STATEMENTS_COMMENT_OLD, STATEMENTS_COMMENT_NEW, 1, '(e)'),
        ('PlateauAllGapSharing', 'PlateauNorthEdgeHistory', 4, '(a)'),
        ('all-gap-sharing', 'north-edge-history', 1, '(a)'),
        ('topRight_cell_shares_iff_visit', T1, 1, '(e)'),
        ('topRight_cell_shares_of_onGamma_succ', T2, 1, '(e)'),
    ]),
    ('check_outputs.py', 'check_outputs.py', [
        ('NextLapSharing n1, VisitCriterion n2', 'ColumnHistory n1, GapThreeCriterion n2', 1, '(b)'),
        ('topRight_cell_shares_iff_visit', T1, 2, '(c)'),
        ('topRight_cell_shares_of_onGamma_succ', T2, 2, '(c)'),
        ('PlateauAllGapSharing', 'PlateauNorthEdgeHistory', 5, '(a)'),
        ('plateau_all_gap_sharing', 'plateau_north_edge_history', 15, '(a)'),
        ('all-gap-sharing', 'north-edge-history', 8, '(a)'),
    ]),
    ('verify_plateau_north_edge_history.sh', 'verify_plateau_all_gap_sharing.sh', [
        (SHELL_HEADER_OLD, SHELL_HEADER_NEW, 1, '(d) [the header: milestone, modules (b), source]'),
        (SHELL_TARGETS_OLD, SHELL_TARGETS_NEW, 1, '(c)'),
        (SHELL_BUILD_OLD, SHELL_BUILD_NEW, 1, '(b) [the one lake build line, names of (a) included]'),
        ('PlateauAllGapSharing', 'PlateauNorthEdgeHistory', 5, '(a)'),
        ('plateau_all_gap_sharing', 'plateau_north_edge_history', 24, '(a)'),
    ]),
]

# Text that must not survive in the new file (old names), and what may survive on purpose.
FORBIDDEN_AFTER = ['PlateauAllGapSharing', 'VisitCriterion', 'NextLapSharing', 'all-gap-sharing', 'all-gap',
                   'topRight_cell_shares_iff_visit', 'topRight_cell_shares_of_onGamma_succ', '2026-12-09',
                   'm2_larger_gap_first_contact_shared_curve_audit']
ALLOWED_SURVIVORS = {'KernelAudit.lean': {'plateau_all_gap_sharing': 1}}


def die(message):
    sys.exit('make_driver.py: ' + message)


def main():
    for new_name, model_name, _ in PLAN:
        if not os.path.isfile(MODEL + '/' + model_name):
            die('model file missing: ' + model_name)
    if os.path.lexists(NEW):
        die('the new directory exists already: ' + NEW)
    results = []
    rows = []
    for new_name, model_name, replacements in PLAN:
        model_bytes = open(MODEL + '/' + model_name, 'rb').read()
        text = model_bytes.decode('utf-8')
        for old, new, expected, cls in replacements:
            found = text.count(old)
            if found != expected:
                die(f'{new_name}: {old[:70]!r} occurs {found} times, asserted {expected}')
            text = text.replace(old, new)
            rows.append((new_name, old, new, expected, cls))
        for word in FORBIDDEN_AFTER:
            if word in text:
                die(f'{new_name}: {word!r} survives')
        survivors = ALLOWED_SURVIVORS.get(new_name, {})
        for word in ('plateau_all_gap_sharing',):
            if text.count(word) != survivors.get(word, 0):
                die(f'{new_name}: {word!r} occurs {text.count(word)} times, expected {survivors.get(word, 0)}')
        if model_bytes.isascii() and not text.isascii():
            die(f'{new_name}: the model is ASCII and the new file is not')
        results.append((new_name, model_name, model_bytes, text.encode('utf-8')))
    os.mkdir(NEW)
    for new_name, model_name, model_bytes, new_bytes in results:
        with open(NEW + '/' + new_name, 'xb') as handle:
            handle.write(new_bytes)
    with open(A + '/driver_replacements.txt', 'x', encoding='utf-8') as handle:
        handle.write('Replacements applied by /private/tmp/claude-501/s/287161708042/scratchpad/neh/make_driver.py, in '
                     'order of application per file (old and new text as Python literals; count = the asserted and '
                     'found number of occurrences in the current text).\n')
        for number, (new_name, old, new, expected, cls) in enumerate(rows, 1):
            handle.write(f'R{number:02d} | {new_name} | count {expected} | {cls}\n    old: {old!r}\n    new: {new!r}\n')
        handle.write('\nPer file and class:\n')
        for new_name, _, _ in PLAN:
            per = {}
            for name, _, _, expected, cls in rows:
                if name == new_name:
                    key = cls.split(' ')[0]
                    per[key] = per.get(key, 0) + 1
            handle.write(f'  {new_name}: ' + ', '.join(f'{k} {v} replacement(s)' for k, v in sorted(per.items()))
                         + f'; occurrences replaced {sum(e for n, _, _, e, _ in rows if n == new_name)}\n')
    for new_name, model_name, model_bytes, new_bytes in results:
        print(f'{new_name}: from {model_name}; lines {new_bytes.count(b"\n")}, bytes {len(new_bytes)}, sha256 '
              f'{hashlib.sha256(new_bytes).hexdigest()}; model lines {model_bytes.count(b"\n")}, bytes '
              f'{len(model_bytes)}; ASCII model {model_bytes.isascii()}, new {new_bytes.isascii()}')
    print(f'replacements applied: {len(rows)}; table written: {A}/driver_replacements.txt')


main()
