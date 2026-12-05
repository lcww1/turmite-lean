"""Phase 2, step 1: make the four program files of the focused driver for the top-right-cell module from the BYTES of
the model /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_slide_failure/ by exact textual replacements.

Text processing only. Every replacement asserts the number of times its old text occurs in the text as it stands
when the replacement is applied (specific replacements first, then the generic renamings). All four new texts are
computed and checked in memory before any file is written; each new file is then created once (exclusive open, mode
from the umask, checked to be 0644). The replacement table goes to
/private/tmp/claude-501/s/287161708042/scratchpad/trf/driver_replacements.txt (created once).
"""
import hashlib
import os
import stat
import sys

MODEL = '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_slide_failure/'
NEW = '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_top_right_cell/'
TABLE = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/driver_replacements.txt'

GEN_A = [('PlateauSlideFailure', 'PlateauTopRightCell'), ('plateau_slide_failure', 'plateau_top_right_cell'),
         ('slide-failure', 'top-right-cell')]

PLAN = {}

# ---------------------------------------------------------------------------------------------- KernelAudit.lean
PLAN['KernelAudit.lean'] = ('KernelAudit.lean', [
    ('b', 'import TurmiteLean.Highways.PlateauSlideFailure.MaskArcs\n'
          'import TurmiteLean.Highways.PlateauSlideFailure.SlideFailure\n',
          'import TurmiteLean.Highways.PlateauTopRightCell.FirstContact\n', 1),
    ('a', 'PlateauSlideFailure', 'PlateauTopRightCell', 5),
    ('a', 'plateau_slide_failure', 'plateau_top_right_cell', 5),
    ('a', 'slide-failure', 'top-right-cell', 1),
    ('d', '-- The three helpers are taken unchanged from scripts/plateau_terminal_sliding/KernelAudit.lean.',
          '-- The three helpers are taken unchanged from scripts/plateau_slide_failure/KernelAudit.lean.', 1),
])

# ---------------------------------------------------------------------------------------- TheoremStatements.lean
PLAN['TheoremStatements.lean'] = ('TheoremStatements.lean', [
    ('b', 'import TurmiteLean.Highways.PlateauSlideFailure.MaskArcs\n'
          'import TurmiteLean.Highways.PlateauSlideFailure.SlideFailure\n',
          'import TurmiteLean.Highways.PlateauTopRightCell.FirstContact\n', 1),
    ('c+d', '-- The signatures of the three public plateau slide-failure theorems (F2, F3 order-free, F3 ordered), full '
            'implicit parameters included.\n',
            '-- The signature of the public plateau top-right-cell theorem (the cell inequality of Section 1 of '
            'docs/m2_rho_ge_four_audit_corrections_note.md), full implicit parameters included.\n', 1),
    ('c+e', '#check @TurmiteLean.Highways.PlateauSlideFailure.returnMask_arcs_before_firstSinglePass\n'
            '#check @TurmiteLean.Highways.PlateauSlideFailure.two_step_slide_fails_iff\n'
            '#check @TurmiteLean.Highways.PlateauSlideFailure.two_step_slide_fails_iff_of_lt\n',
            'set_option pp.proofs true in\n'
            '#check @TurmiteLean.Highways.PlateauTopRightCell.topRight_cell_ne_first_contact\n', 1),
])

# --------------------------------------------------------------------------------------------- check_outputs.py
PLAN['check_outputs.py'] = ('check_outputs.py', [
    ('c', 'without it it must be one of the three target short names;',
          'without it it must be the target short name;', 1),
    ('c', 'So the two modules declare theorems only, and no public theorem other than the three targets.',
          'So the module declares theorems only, and no public theorem other than the target.', 1),
    ('c', '(the two modules hold no character literal)', '(the module holds no character literal)', 1),
    ('c', '    W4 Each required target, the identity of the string components TurmiteLean, Highways, PlateauSlideFailure '
          'and one\n'
          '       of returnMask_arcs_before_firstSinglePass, two_step_slide_fails_iff, two_step_slide_fails_iff_of_lt, '
          'is a\n'
          "       record's identity.\n",
          '    W4 The required target, the identity of the string components TurmiteLean, Highways, PlateauTopRightCell '
          'and\n'
          "       topRight_cell_ne_first_contact, is a record's identity.\n", 1),
    ('c', 'holds exactly three signature blocks,\n'
          '       one per required target in the order of TheoremStatements.lean.',
          'holds exactly one signature block, the\n'
          '       block of the required target (TheoremStatements.lean).', 1),
    ('c', 'must be the start of the first block.', 'must be the start of the block.', 1),
    ('c', 'declarations: 3 public theorems, P private', 'declarations: 1 public theorem, P private', 1),
    ('b', 'Declarations by defining module: MaskArcs n1, SlideFailure n2.',
          'Declarations by defining module: FirstContact n1.', 1),
    ('c', 'Signatures captured for 3 public theorems; they equal the expected statements byte for byte.',
          'Signatures captured for 1 public theorem; it equals the expected statement byte for byte.', 1),
    ('c', "TARGET_NAMES = ('returnMask_arcs_before_firstSinglePass', 'two_step_slide_fails_iff', "
          "'two_step_slide_fails_iff_of_lt')",
          "TARGET_NAMES = ('topRight_cell_ne_first_contact',)", 1),
    ('c', "{public} public theorems, '", "{public} public theorem, '", 1),
    ('c', 'Signatures captured for {len(starts)} public theorems; they equal the expected statements byte for byte.',
          'Signatures captured for {len(starts)} public theorem; it equals the expected statement byte for byte.', 1),
    ('a', 'PlateauSlideFailure', 'PlateauTopRightCell', 4),
    ('a', 'plateau_slide_failure', 'plateau_top_right_cell', 15),
    ('a', 'slide-failure', 'top-right-cell', 8),
])

# ------------------------------------------------------------------------------ verify_plateau_slide_failure.sh
PLAN['verify_plateau_top_right_cell.sh'] = ('verify_plateau_slide_failure.sh', [
    ('d', '# The focused driver for the plateau slide-failure declarations: the new modules TurmiteLean.Highways.\n'
          '# PlateauSlideFailure.MaskArcs and .SlideFailure of the M2 milestone of 2026-12-01, which formalise F2 and F3 '
          'of section\n'
          '# B9 of docs/m2_verifier_repair_terminal_contact_report.md.\n',
          '# The focused driver for the plateau top-right-cell declarations: the new module TurmiteLean.Highways.\n'
          '# PlateauTopRightCell.FirstContact of the M2 milestone of 2026-12-05, which formalises the cell inequality of '
          'Section 1\n'
          '# of docs/m2_rho_ge_four_audit_corrections_note.md.\n', 1),
    ('c', '(iv) builds the two new modules\n# explicitly with lake;', '(iv) builds the new module\n# explicitly with lake;', 1),
    ('c', '(viii) captures the signatures\n# of the three public theorems (TheoremStatements.lean);',
          '(viii) captures the signature\n# of the public theorem (TheoremStatements.lean);', 1),
    ('c', '# What it establishes: with the pinned toolchain the two new modules build and compile; their sources hold no '
          'forbidden\n',
          '# What it establishes: with the pinned toolchain the new module builds and compiles; its source holds no '
          'forbidden\n', 1),
    ('c', '# surface is exactly the three theorems returnMask_arcs_before_firstSinglePass, two_step_slide_fails_iff and\n'
          '# two_step_slide_fails_iff_of_lt, in the sense that the module sources declare no public theorem other than '
          'these three\n',
          '# surface is exactly the one theorem topRight_cell_ne_first_contact, in the sense that the module source '
          'declares no\n'
          '# public theorem other than this one\n', 1),
    ('c', 'and the captured signatures of the three equal, byte for\n# byte, the expected text',
          'and the captured signature of the theorem equals, byte for\n# byte, the expected text', 1),
    ('b', 'lake build TurmiteLean.Highways.PlateauSlideFailure.MaskArcs TurmiteLean.Highways.PlateauSlideFailure.'
          'SlideFailure\n',
          'lake build TurmiteLean.Highways.PlateauTopRightCell.FirstContact\n', 1),
    ('a', 'PlateauSlideFailure', 'PlateauTopRightCell', 5),
    ('a', 'plateau_slide_failure', 'plateau_top_right_cell', 24),
])

# Strings that must not survive in any new file.
GONE = ['PlateauSlideFailure', 'plateau_slide_failure', 'slide-failure', 'Slide', 'slide', 'MaskArcs',
        'returnMask_arcs_before_firstSinglePass', 'two_step_slide_fails_iff', 'F2', 'F3', '2026-12-01', 'B9',
        'm2_verifier_repair_terminal_contact_report', 'plateau_terminal_sliding']
ALLOWED = {'KernelAudit.lean': ['scripts/plateau_slide_failure/KernelAudit.lean']}


def main():
    results = {}
    table = ['file\tclass\tcount\told\tnew']
    for new_name, (model_name, steps) in PLAN.items():
        model_path = MODEL + model_name
        raw = open(model_path, 'rb').read()
        text = raw.decode('utf-8')
        print('model', model_path, len(raw), 'bytes, sha256', hashlib.sha256(raw).hexdigest())
        for cls, old, new, expected in steps:
            found = text.count(old)
            assert found == expected, (new_name, cls, old, found, expected)
            text = text.replace(old, new)
            table.append('%s\t%s\t%d\t%r\t%r' % (new_name, cls, expected, old, new))
        # The one model path that (d) itself introduces is taken out before the test of the vanished strings.
        checked = text
        for allowed in ALLOWED.get(new_name, []):
            assert checked.count(allowed) == 1, (new_name, allowed)
            checked = checked.replace(allowed, '')
        for word in GONE:
            assert word not in checked, (new_name, word)
        results[new_name] = text
    if sys.argv[1:] == ['--check']:
        print('--check: every replacement count and every vanished-string test held; nothing written')
        return
    assert sys.argv[1:] == ['--write'], sys.argv
    # Nothing is written unless every assertion above held.
    for new_name, text in results.items():
        path = NEW + new_name
        with open(path, 'x', encoding='utf-8', newline='') as handle:
            handle.write(text)
        mode = stat.S_IMODE(os.stat(path).st_mode)
        data = open(path, 'rb').read()
        print('wrote %s: %d lines (LF), %d bytes, sha256 %s, mode %o' % (
            path, data.count(b'\n'), len(data), hashlib.sha256(data).hexdigest(), mode))
        assert mode == 0o644, (path, oct(mode))
    with open(TABLE, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(table) + '\n')
    print('replacements:', len(table) - 1, 'rows written to', TABLE)


main()
