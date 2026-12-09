"""Scratch generator (subagent, Phase 2, step 1): text processing only, run as `python3 -I make_driver.py`.

It reads the BYTES of the four program files of the model driver scripts/plateau_south_support_side/ (read-only),
applies exact textual replacements in a fixed order, each asserting the number of times it applies, checks the
results, and only then creates the new directory scripts/plateau_first_contact_visit_count/ (os.mkdir, which fails if
it exists) and writes each new file ONCE (O_CREAT | O_EXCL, mode 0644). It writes the table of every replacement to
/private/tmp/claude-501/s/287161708042/scratchpad/fcv/driver_replacements.txt (O_EXCL as well). It starts no process.
The fifth file, expected_theorem_statements.txt, is not written here: it is Lean's output (D5).
"""

import os
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODEL = REPO + '/scripts/plateau_south_support_side'
NEW = REPO + '/scripts/plateau_first_contact_visit_count'
TABLE = '/private/tmp/claude-501/s/287161708042/scratchpad/fcv/driver_replacements.txt'

EIGHT = ['firstContact_later_visits_pos', 'firstContact_later_visits_mod_four',
         'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three',
         'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ',
         'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ']

NAME_A = ('PlateauSouthSupportSide', 'PlateauFirstContactVisitCount')
TAG_A = ('plateau_south_support_side', 'plateau_first_contact_visit_count')
WORD_A = ('south-support-side', 'first-contact-visit-count')

IMPORT_VC = ('import TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide\n',
             'import TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount\n')
IMPORT_SG = ('import TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve\n',
             'import TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap\n')

KERNEL_AUDIT = [
    (IMPORT_VC[0], IMPORT_VC[1], 1, '(b)'),
    (IMPORT_SG[0], IMPORT_SG[1], 1, '(b)'),
    (NAME_A[0], NAME_A[1], 5, '(a)'),
    (TAG_A[0], TAG_A[1], 5, '(a)'),
    (WORD_A[0], WORD_A[1], 1, '(a)'),
    ('taken unchanged from scripts/plateau_lower_row_separation/KernelAudit.lean.',
     'taken unchanged from scripts/plateau_south_support_side/KernelAudit.lean.', 1, '(d)'),
]

OLD_STATEMENTS_COMMENT = (
    '-- The signatures of the two public plateau south-support-side theorems (the label 1 at the south side of a '
    'prescribed top-right footprint cell and the shared-curve corollary at v = u + rho + 2 of section 5 of '
    'docs/m2_lower_row_separation_equality_case_report.md), full implicit parameters included.\n')
NEW_STATEMENTS_COMMENT = (
    '-- The signatures of the eight public plateau first-contact-visit-count theorems (the visit-count law of a '
    'first-contact cell, two short-gap consequences of it, and the sharing equivalence at v = u + rho + 3 with its '
    'complementary statement and the exclusive alternatives; the count law and the equivalence are paper deductions in '
    'section 6 of docs/m2_larger_gap_first_contact_shared_curve_audit.md), full implicit parameters included.\n')
OLD_CHECKS = ('set_option pp.proofs true in\n'
              '#check @TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_south_support_side\n'
              'set_option pp.proofs true in\n'
              '#check @TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_shared_base_curve\n')
NEW_CHECKS = ''.join('set_option pp.proofs true in\n#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.'
                     + name + '\n' for name in EIGHT)

THEOREM_STATEMENTS = [
    (IMPORT_VC[0], IMPORT_VC[1], 1, '(b)'),
    (IMPORT_SG[0], IMPORT_SG[1], 1, '(b)'),
    (OLD_STATEMENTS_COMMENT, NEW_STATEMENTS_COMMENT, 1, '(c)+(d)'),
    (OLD_CHECKS, NEW_CHECKS, 1, '(e)'),
]

CHECK_OUTPUTS = [
    ('it must be one of the two target short names;', 'it must be one of the eight target short names;', 1, '(c)'),
    ('no public theorem other than the two targets.', 'no public theorem other than the eight targets.', 1, '(c)'),
    ("       one of topRight_cell_south_support_side, topRight_cell_shared_base_curve, is a record's identity.\n",
     '       one of firstContact_later_visits_pos, firstContact_later_visits_mod_four,\n'
     '       firstContact_four_le_later_visits_of_not_exchanged, firstContact_exchanged_of_gap_three,\n'
     '       firstContact_later_counts_of_gap_four_of_not_exchanged, topRight_cell_shares_iff_onGamma_succ,\n'
     "       topRight_cell_not_shares_iff_onGamma_succ_succ, topRight_cell_onGamma_succ_xor_succ_succ, is a record's "
     'identity.\n', 1, '(c)'),
    ('holds exactly two signature blocks,', 'holds exactly eight signature blocks,', 1, '(c)'),
    ('declarations: 2 public theorems, P private', 'declarations: 8 public theorems, P private', 1, '(c)'),
    ('Declarations by defining module: SharedBaseCurve n1, SouthSide n2.',
     'Declarations by defining module: ShortestGap n1, VisitCount n2.', 1, '(b)'),
    ('Signatures captured for 2 public theorems;', 'Signatures captured for 8 public theorems;', 1, '(c)'),
    ("TARGET_NAMES = ('topRight_cell_south_support_side', 'topRight_cell_shared_base_curve')\n",
     "TARGET_NAMES = ('firstContact_later_visits_pos', 'firstContact_later_visits_mod_four',\n"
     "                'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three',\n"
     "                'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ',\n"
     "                'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ')\n",
     1, '(c)'),
    (TAG_A[0], TAG_A[1], 15, '(a)'),
    (NAME_A[0], NAME_A[1], 5, '(a)'),
    (WORD_A[0], WORD_A[1], 8, '(a)'),
]

OLD_HEADER = (
    '# The focused driver for the plateau south-support-side declarations: the new modules TurmiteLean.Highways.\n'
    '# PlateauSouthSupportSide.SouthSide and .SharedBaseCurve of the M2 milestone of 2026-12-06, which formalise the '
    'label 1\n'
    '# at the south side of a prescribed top-right footprint cell and the shared-curve corollary at v = u + rho + 2 of\n'
    '# section 5 of docs/m2_lower_row_separation_equality_case_report.md.\n')
NEW_HEADER = (
    '# The focused driver for the plateau first-contact-visit-count declarations: the new modules TurmiteLean.Highways.\n'
    '# PlateauFirstContactVisitCount.VisitCount and .ShortestGap of the M2 milestone of 2026-12-09, which prove the\n'
    '# visit-count law of a first-contact cell, two short-gap consequences of it, and the sharing equivalence at\n'
    '# v = u + rho + 3 with its complementary statement and the exclusive alternatives (the count law and the '
    'equivalence\n'
    '# are paper deductions in section 6 of docs/m2_larger_gap_first_contact_shared_curve_audit.md).\n')
OLD_SURFACE = (
    '# surface is exactly the two theorems topRight_cell_south_support_side and topRight_cell_shared_base_curve, in the\n'
    '# sense that the module sources declare no public theorem other than these two\n'
    '# (the scan) and every other audited constant is private or carries a generated-auxiliary name '
    '<theorem>._proof_<i>_<j>\n'
    "# (check_outputs.py check, W9, a test of the name's shape); and the captured signatures of the two equal, byte for\n"
    '# byte, the expected text kept beside the driver in expected_theorem_statements.txt (W11).\n')
NEW_SURFACE = (
    '# surface is exactly the eight theorems firstContact_later_visits_pos, firstContact_later_visits_mod_four,\n'
    '# firstContact_four_le_later_visits_of_not_exchanged, firstContact_exchanged_of_gap_three,\n'
    '# firstContact_later_counts_of_gap_four_of_not_exchanged, topRight_cell_shares_iff_onGamma_succ,\n'
    '# topRight_cell_not_shares_iff_onGamma_succ_succ and topRight_cell_onGamma_succ_xor_succ_succ, in the\n'
    '# sense that the module sources declare no public theorem other than these eight\n'
    '# (the scan) and every other audited constant is private or carries a generated-auxiliary name '
    '<theorem>._proof_<i>_<j>\n'
    "# (check_outputs.py check, W9, a test of the name's shape); and the captured signatures of the eight equal, byte "
    'for\n'
    '# byte, the expected text kept beside the driver in expected_theorem_statements.txt (W11).\n')
OLD_BUILD = ('lake build TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide '
             'TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve\n')
NEW_BUILD = ('lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount '
             'TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap\n')

SHELL = [
    (OLD_HEADER, NEW_HEADER, 1, '(a)+(b)+(d)'),
    ('# of the two public theorems (TheoremStatements.lean); (ix)',
     '# of the eight public theorems (TheoremStatements.lean); (ix)', 1, '(c)'),
    (OLD_SURFACE, NEW_SURFACE, 1, '(c)'),
    (OLD_BUILD, NEW_BUILD, 1, '(b)'),
    (TAG_A[0], TAG_A[1], 24, '(a)'),
    (NAME_A[0], NAME_A[1], 5, '(a)'),
]

FILES = [
    ('KernelAudit.lean', 'KernelAudit.lean', KERNEL_AUDIT),
    ('TheoremStatements.lean', 'TheoremStatements.lean', THEOREM_STATEMENTS),
    ('check_outputs.py', 'check_outputs.py', CHECK_OUTPUTS),
    ('verify_plateau_south_support_side.sh', 'verify_plateau_first_contact_visit_count.sh', SHELL),
]

# Strings that must not remain anywhere in a new file, and the one model reference that (d) puts back.
GONE = ['PlateauSouthSupportSide', 'south-support-side', 'SouthSide', 'SharedBaseCurve', '2026-12-06',
        'topRight_cell_south_support_side', 'topRight_cell_shared_base_curve', 'u + rho + 2',
        'm2_lower_row_separation_equality_case_report', 'plateau_lower_row_separation']
ALLOWED_TAG = {'KernelAudit.lean': 1}


def main():
    if os.path.exists(NEW):
        raise SystemExit('the new directory exists already: ' + NEW)
    outputs, table = [], []
    for model_name, new_name, replacements in FILES:
        with open(os.path.join(MODEL, model_name), 'rb') as handle:
            data = handle.read()
        text = data.decode('utf-8')
        model_ascii = all(ord(c) < 128 for c in text)
        for old, new, expected, cls in replacements:
            found = text.count(old)
            if found != expected:
                raise SystemExit(f'{model_name}: {old!r} occurs {found} times, not {expected}')
            text = text.replace(old, new)
            table.append((new_name, cls, expected, old, new))
        for gone in GONE:
            if gone in text:
                raise SystemExit(f'{new_name}: {gone!r} remains')
        if text.count(TAG_A[0]) != ALLOWED_TAG.get(new_name, 0):
            raise SystemExit(f'{new_name}: {TAG_A[0]!r} occurs {text.count(TAG_A[0])} times')
        if model_ascii and not all(ord(c) < 128 for c in text):
            raise SystemExit(f'{new_name}: the model is ASCII and the new file is not')
        outputs.append((new_name, text.encode('utf-8'), model_ascii))
    os.mkdir(NEW, 0o755)
    for new_name, data, _ in outputs:
        descriptor = os.open(os.path.join(NEW, new_name), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
        with os.fdopen(descriptor, 'wb') as handle:
            handle.write(data)
    descriptor = os.open(TABLE, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    with os.fdopen(descriptor, 'w', encoding='utf-8') as handle:
        handle.write('file\tclass\tcount\told text\tnew text\n')
        for row in table:
            handle.write(f'{row[0]}\t{row[1]}\t{row[2]}\t{row[3]!r}\t{row[4]!r}\n')
    for new_name, data, model_ascii in outputs:
        print(new_name, 'bytes', len(data), 'lines', data.count(b'\n'), 'model ASCII', model_ascii)
    per_class = {}
    for row in table:
        key = (row[0], row[1])
        per_class[key] = per_class.get(key, 0) + 1
    for key in sorted(per_class):
        print('replacements', key[0], key[1], per_class[key])
    print('replacement rows', len(table))
    return 0


if __name__ == '__main__':
    sys.exit(main())
