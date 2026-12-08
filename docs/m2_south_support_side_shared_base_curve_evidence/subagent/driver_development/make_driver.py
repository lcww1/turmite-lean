"""Text processing only (Phase 2 subagent scratch): make the four program files of the focused driver
scripts/plateau_south_support_side/ from the BYTES of the model scripts/plateau_lower_row_separation/ by exact textual
replacements, each with the number of times it must apply asserted, and write each new file ONCE (exclusive creation).
It writes the replacement table into the scratch folder. It reads four model files, writes four new files and one
table, prints a summary, and starts no process."""
import hashlib
import os

MODEL = '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_lower_row_separation/'
NEW = '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_south_support_side/'
TABLE = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc/driver_replacements.txt'

D_TEXT = ('the label 1 at the south side of a prescribed top-right footprint cell and the shared-curve corollary at '
          'v = u + rho + 2 of section 5 of docs/m2_lower_row_separation_equality_case_report.md')

A1 = ('PlateauLowerRowSeparation', 'PlateauSouthSupportSide')
A2 = ('plateau_lower_row_separation', 'plateau_south_support_side')
A3 = ('lower-row-separation', 'south-support-side')
C1 = ('topRight_cell_not_connected_lower_support', 'topRight_cell_south_support_side')
C2 = ('singlePass_support_side', 'topRight_cell_shared_base_curve')
IMPORT_OLD = 'import TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell\n'
IMPORT_NEW = ('import TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide\n'
              'import TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve\n')

# For each file: (model name, new name, [(old, new, count, class), ...]) applied in this order.
PLAN = [
    ('KernelAudit.lean', 'KernelAudit.lean', [
        (IMPORT_OLD, IMPORT_NEW, 1, '(b)'),
        (A1[0], A1[1], 5, '(a)'),
        (A2[0], A2[1], 5, '(a)'),
        (A3[0], A3[1], 1, '(a)'),
        ('-- The three helpers are taken unchanged from scripts/plateau_top_right_cell/KernelAudit.lean.',
         '-- The three helpers are taken unchanged from scripts/plateau_lower_row_separation/KernelAudit.lean.', 1,
         '(d)'),
    ]),
    ('TheoremStatements.lean', 'TheoremStatements.lean', [
        (IMPORT_OLD, IMPORT_NEW, 1, '(b)'),
        ('(the lower-row separation of Section 3 of docs/m2_top_right_first_contact_shared_base_curve_audit.md)',
         '(' + D_TEXT + ')', 1, '(d)'),
        (A1[0], A1[1], 2, '(a)'),
        (A3[0], A3[1], 1, '(a)'),
        (C1[0], C1[1], 1, '(c)/(e)'),
        (C2[0], C2[1], 1, '(c)/(e)'),
    ]),
    ('check_outputs.py', 'check_outputs.py', [
        ('So the module declares theorems only, and no public theorem other than the two targets.',
         'So the two modules declare theorems only, and no public theorem other than the two targets.', 1, '(b)'),
        ('(the module holds no character literal)', '(the two modules hold no character literal)', 1, '(b)'),
        ('Declarations by defining module: TopRightCell n1.',
         'Declarations by defining module: SharedBaseCurve n1, SouthSide n2.', 1, '(b)'),
        (C1[0], C1[1], 2, '(c)'),
        (C2[0], C2[1], 2, '(c)'),
        (A1[0], A1[1], 5, '(a)'),
        (A2[0], A2[1], 15, '(a)'),
        (A3[0], A3[1], 8, '(a)'),
    ]),
    ('verify_plateau_lower_row_separation.sh', 'verify_plateau_south_support_side.sh', [
        ('# The focused driver for the plateau lower-row-separation declarations: the new module TurmiteLean.Highways.\n'
         '# PlateauLowerRowSeparation.TopRightCell of the M2 milestone of 2026-12-06, which formalises the lower-row '
         'separation of\n'
         '# Section 3 of docs/m2_top_right_first_contact_shared_base_curve_audit.md.\n',
         '# The focused driver for the plateau south-support-side declarations: the new modules TurmiteLean.Highways.\n'
         '# PlateauSouthSupportSide.SouthSide and .SharedBaseCurve of the M2 milestone of 2026-12-06, which formalise '
         'the label 1\n'
         '# at the south side of a prescribed top-right footprint cell and the shared-curve corollary at v = u + rho + '
         '2 of\n'
         '# section 5 of docs/m2_lower_row_separation_equality_case_report.md.\n', 1, '(b)+(d), with the (a) word'),
        ('(iv) builds the new module\n', '(iv) builds the two new modules\n', 1, '(b)'),
        ('the new module builds and compiles; its source holds no forbidden',
         'the two new modules build and compile; their sources hold no forbidden', 1, '(b)'),
        ('the module source declares no public theorem', 'the module sources declare no public theorem', 1, '(b)'),
        ('lake build TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell\n',
         'lake build TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide '
         'TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve\n', 1, '(b)'),
        (C1[0], C1[1], 1, '(c)'),
        (C2[0], C2[1], 1, '(c)'),
        (A1[0], A1[1], 5, '(a)'),
        (A2[0], A2[1], 24, '(a)'),
    ]),
]

GONE = ['PlateauLowerRowSeparation', 'TopRightCell', 'topRight_cell_not_connected_lower_support',
        'singlePass_support_side', 'lower-row-separation', 'lower-row separation', 'plateau_top_right_cell',
        'm2_top_right_first_contact_shared_base_curve_audit']
GONE_VERIFY = ['new module ', 'module source ', 'its source']

assert os.path.isdir(NEW), NEW
rows = []
summary = []
for model_name, new_name, replacements in PLAN:
    with open(MODEL + model_name, 'rb') as handle:
        data = handle.read()
    text = data.decode('utf-8')
    model_ascii = text.isascii()
    for old, new, expected, cls in replacements:
        found = text.count(old)
        assert found == expected, (model_name, old, found, expected)
        text = text.replace(old, new)
        rows.append((new_name, cls, expected, old, new))
    for word in GONE + (GONE_VERIFY if new_name.endswith('.sh') else []):
        assert word not in text, (new_name, word)
    left = text.count('plateau_lower_row_separation')
    assert left == (1 if new_name == 'KernelAudit.lean' else 0), (new_name, left)
    if model_ascii:
        assert text.isascii(), new_name
    out = text.encode('utf-8')
    with open(NEW + new_name, 'xb') as handle:
        handle.write(out)
    summary.append((new_name, len(replacements), sum(r[2] for r in replacements), text.count('\n'), len(out),
                    hashlib.sha256(out).hexdigest(), model_ascii))

with open(TABLE, 'x', encoding='utf-8') as handle:
    handle.write('file | class | count | old text | new text  (texts as Python repr; applied in this order per file)\n')
    for new_name, cls, expected, old, new in rows:
        handle.write('%s | %s | %d | %r | %r\n' % (new_name, cls, expected, old, new))

for new_name, kinds, total, lines, size, digest, ascii_model in summary:
    print('%s: %d replacement entries, %d applications; %d lines, %d bytes, sha256 %s; model ASCII %s' % (
        new_name, kinds, total, lines, size, digest, ascii_model))
print('table rows', len(rows))
