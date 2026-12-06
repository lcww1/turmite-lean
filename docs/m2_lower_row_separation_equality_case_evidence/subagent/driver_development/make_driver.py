"""Make the four program files of scripts/plateau_lower_row_separation/ from the model's bytes (Phase 2, D4).

Text processing only: python3 -I make_driver.py plan|write. It starts no process.
  plan   prints, for every replacement in order, how often its old text occurs in the evolving text of its file and on
         which lines, and writes nothing;
  write  applies the replacements in order, asserting each count, creates the new directory (it must not exist) and
         each new file once (O_EXCL, mode 0644), and writes the table driver_replacements.txt under A (O_EXCL).
The model is scripts/plateau_top_right_cell/ of the repository; nothing in it is changed. The fifth new file,
expected_theorem_statements.txt, is not made here: it is the output of Lean (D5).
"""

import hashlib
import os
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODEL = REPO + '/scripts/plateau_top_right_cell'
NEW = REPO + '/scripts/plateau_lower_row_separation'
TABLE = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs/driver_replacements.txt'

A_NAMES = [
    ('PlateauTopRightCell', 'PlateauLowerRowSeparation'),
    ('plateau_top_right_cell', 'plateau_lower_row_separation'),
    ('top-right-cell', 'lower-row-separation'),
]

T1 = 'topRight_cell_not_connected_lower_support'
T2 = 'singlePass_support_side'

# (file in the model, file in the new folder, ordered list of (old, new, expected count, class))
FILES = [
    ('KernelAudit.lean', 'KernelAudit.lean', [
        ('PlateauTopRightCell', 'PlateauLowerRowSeparation', 6, 'a'),
        ('plateau_top_right_cell', 'plateau_lower_row_separation', 5, 'a'),
        ('top-right-cell', 'lower-row-separation', 1, 'a'),
        ('import TurmiteLean.Highways.PlateauLowerRowSeparation.FirstContact\n',
         'import TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell\n', 1, 'b'),
        ('-- The three helpers are taken unchanged from scripts/plateau_slide_failure/KernelAudit.lean.\n',
         '-- The three helpers are taken unchanged from scripts/plateau_top_right_cell/KernelAudit.lean.\n', 1, 'd'),
    ]),
    ('TheoremStatements.lean', 'TheoremStatements.lean', [
        ('PlateauTopRightCell', 'PlateauLowerRowSeparation', 2, 'a'),
        ('top-right-cell', 'lower-row-separation', 1, 'a'),
        ('import TurmiteLean.Highways.PlateauLowerRowSeparation.FirstContact\n',
         'import TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell\n', 1, 'b'),
        ('-- The signature of the public plateau lower-row-separation theorem (the cell inequality of Section 1 of '
         'docs/m2_rho_ge_four_audit_corrections_note.md), full implicit parameters included.\n',
         '-- The signatures of the two public plateau lower-row-separation theorems (the lower-row separation of '
         'Section 3 of docs/m2_top_right_first_contact_shared_base_curve_audit.md), full implicit parameters '
         'included.\n', 1, 'c, d'),
        ('set_option pp.proofs true in\n#check @TurmiteLean.Highways.PlateauLowerRowSeparation.'
         'topRight_cell_ne_first_contact\n',
         'set_option pp.proofs true in\n#check @TurmiteLean.Highways.PlateauLowerRowSeparation.' + T1 + '\n'
         'set_option pp.proofs true in\n#check @TurmiteLean.Highways.PlateauLowerRowSeparation.' + T2 + '\n', 1,
         'e'),
    ]),
    ('check_outputs.py', 'check_outputs.py', [
        ('PlateauTopRightCell', 'PlateauLowerRowSeparation', 5, 'a'),
        ('plateau_top_right_cell', 'plateau_lower_row_separation', 15, 'a'),
        ('top-right-cell', 'lower-row-separation', 8, 'a'),
        ("must match [A-Za-z][A-Za-z0-9_']*, without it it must be the target short name; a line holds\n",
         "must match [A-Za-z][A-Za-z0-9_']*, without it it must be one of the two target short names; a line holds\n",
         1, 'c'),
        ('    So the module declares theorems only, and no public theorem other than the target. The stripper does\n',
         '    So the module declares theorems only, and no public theorem other than the two targets. The stripper does\n',
         1, 'c'),
        ('    W4 The required target, the identity of the string components TurmiteLean, Highways, '
         'PlateauLowerRowSeparation and\n       topRight_cell_ne_first_contact, is a record\'s identity.\n',
         '    W4 Each required target, the identity of the string components TurmiteLean, Highways, '
         'PlateauLowerRowSeparation and\n       one of ' + T1 + ', ' + T2 + ', is a record\'s identity.\n', 1, 'c'),
        ('holds exactly one signature block, the\n       block of the required target (TheoremStatements.lean).',
         'holds exactly two signature blocks,\n       one per required target in the order of TheoremStatements.lean.',
         1, 'c'),
        ('       the first line of the file must be the start of the block.\n',
         '       the first line of the file must be the start of the first block.\n', 1, 'c'),
        ('declarations: 1 public theorem, P private\n', 'declarations: 2 public theorems, P private\n', 1, 'c'),
        ('      Declarations by defining module: FirstContact n1.\n',
         '      Declarations by defining module: TopRightCell n1.\n', 1, 'b'),
        ('      Signatures captured for 1 public theorem; it equals the expected statement byte for byte.\n',
         '      Signatures captured for 2 public theorems; they equal the expected statements byte for byte.\n', 1, 'c'),
        ("TARGET_NAMES = ('topRight_cell_ne_first_contact',)\n",
         "TARGET_NAMES = ('" + T1 + "', '" + T2 + "')\n", 1, 'c'),
        ("declarations: {public} public theorem, '\n", "declarations: {public} public theorems, '\n", 1, 'c'),
        ("    print(f'Signatures captured for {len(starts)} public theorem; it equals the expected statement byte for "
         "byte.')\n",
         "    print(f'Signatures captured for {len(starts)} public theorems; they equal the expected statements byte "
         "for byte.')\n", 1, 'c'),
    ]),
    ('verify_plateau_top_right_cell.sh', 'verify_plateau_lower_row_separation.sh', [
        ('PlateauTopRightCell', 'PlateauLowerRowSeparation', 7, 'a'),
        ('plateau_top_right_cell', 'plateau_lower_row_separation', 24, 'a'),
        ('top-right-cell', 'lower-row-separation', 1, 'a'),
        ('# PlateauLowerRowSeparation.FirstContact of the M2 milestone of 2026-12-05, which formalises the cell '
         'inequality of Section 1\n# of docs/m2_rho_ge_four_audit_corrections_note.md.\n',
         '# PlateauLowerRowSeparation.TopRightCell of the M2 milestone of 2026-12-06, which formalises the lower-row '
         'separation of\n# Section 3 of docs/m2_top_right_first_contact_shared_base_curve_audit.md.\n', 1, 'b, d'),
        ('lake build TurmiteLean.Highways.PlateauLowerRowSeparation.FirstContact\n',
         'lake build TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell\n', 1, 'b'),
        ('(viii) captures the signature\n# of the public theorem (TheoremStatements.lean);',
         '(viii) captures the signatures\n# of the two public theorems (TheoremStatements.lean);', 1, 'c'),
        ('# surface is exactly the one theorem topRight_cell_ne_first_contact, in the sense that the module source '
         'declares no\n# public theorem other than this one\n',
         '# surface is exactly the two theorems ' + T1 + ' and ' + T2 + ', in the\n# sense that the module source '
         'declares no public theorem other than these two\n', 1, 'c'),
        ('and the captured signature of the theorem equals, byte for\n',
         'and the captured signatures of the two equal, byte for\n', 1, 'c'),
    ]),
]

CHECK_ABSENT = ['PlateauTopRightCell', 'plateau_slide_failure', 'FirstContact', 'topRight_cell_ne_first_contact',
                '2026-12-05', 'cell inequality', 'm2_rho_ge_four']


def line_numbers(text, old):
    numbers, start = [], 0
    while True:
        k = text.find(old, start)
        if k < 0:
            return numbers
        numbers.append(text.count('\n', 0, k) + 1)
        start = k + 1


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ('plan', 'write'):
        print('usage: make_driver.py plan|write', file=sys.stderr)
        return 2
    write = sys.argv[1] == 'write'
    results, problems, rows = [], [], []
    for model_name, new_name, steps in FILES:
        raw = open(MODEL + '/' + model_name, 'rb').read()
        text = raw.decode('utf-8')
        for old, new, expected, cls in steps:
            found = text.count(old)
            where = line_numbers(text, old)
            short = old if len(old) <= 60 else old[:57] + '...'
            print('%s: %r found %d (expected %d) at lines %s [%s]' % (new_name, short, found, expected, where, cls))
            if found != expected:
                problems.append((new_name, short, found, expected))
            text = text.replace(old, new)
            rows.append((new_name, old, new, found, cls))
        leftovers = [(word, line_numbers(text, word)) for word in CHECK_ABSENT if word in text]
        # The (d) replacement of KernelAudit.lean reintroduces the model's own folder name on purpose.
        leftovers = [(w, l) for w, l in leftovers if not (new_name == 'KernelAudit.lean' and w == 'plateau_slide_failure')]
        if leftovers:
            print('%s: remaining old words %r' % (new_name, leftovers))
        results.append((model_name, new_name, raw, text.encode('utf-8'), leftovers))
    if problems:
        print('COUNT MISMATCHES: %r' % (problems,))
        return 1
    if not write:
        print('plan only: nothing written')
        return 0
    if any(r[4] for r in results):
        print('refusing to write: remaining old words')
        return 1
    os.mkdir(NEW)
    for model_name, new_name, raw, data, _ in results:
        fd = os.open(NEW + '/' + new_name, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
        with os.fdopen(fd, 'wb') as handle:
            handle.write(data)
        print('written %s/%s: %d bytes, sha256 %s (model %s: %d bytes, sha256 %s)'
              % (NEW, new_name, len(data), hashlib.sha256(data).hexdigest(), model_name, len(raw),
                 hashlib.sha256(raw).hexdigest()))
    with open(TABLE, 'x', encoding='utf-8') as handle:
        handle.write('file\tclass\tcount\told text\tnew text\n')
        for new_name, old, new, found, cls in rows:
            handle.write('%s\t(%s)\t%d\t%r\t%r\n' % (new_name, cls, found, old, new))
    print('table written: ' + TABLE + ' (' + str(len(rows)) + ' replacements)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
