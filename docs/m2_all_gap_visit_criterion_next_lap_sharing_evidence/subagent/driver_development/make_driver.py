"""make_driver.py (subagent scratch, Phase 2, step 1). Text processing only: it reads the four program files of the
model driver /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_first_contact_visit_count/ as BYTES, applies exact
textual replacements in a fixed order, each with the number of times it must apply ASSERTED before it is applied, and
(mode `write`) creates the new directory /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_all_gap_sharing/ and
writes each new file ONCE (exclusive creation, mode 644). It starts no process.

Usage (always with python3 -I):
  make_driver.py dry-run                 check every assertion, print the table and the residual counts; write nothing
  make_driver.py write                   the same checks; then create the directory, the four program files and the
                                         table /private/tmp/claude-501/s/287161708042/scratchpad/agv/driver_replacements.txt
  make_driver.py copy-expected SOURCE    copy SOURCE (the Lean output written into the scratch folder by redirection)
                                         ONCE into the new directory as expected_theorem_statements.txt

Classes of the replacements (brief of Phase 2, D4): (a) names, (b) modules, (c) targets, (d) descriptive text,
(e) the two signatures of TheoremStatements.lean (D5)."""
import hashlib
import os
import sys

MODEL = '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_first_contact_visit_count'
NEW = '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_all_gap_sharing'
TABLE = '/private/tmp/claude-501/s/287161708042/scratchpad/agv/driver_replacements.txt'

OLD_TARGETS = ['firstContact_later_visits_pos', 'firstContact_later_visits_mod_four',
               'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three',
               'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ',
               'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ']
NEW_TARGETS = ['topRight_cell_shares_iff_visit', 'topRight_cell_shares_of_onGamma_succ']

A_UNDERSCORE = ('plateau_first_contact_visit_count', 'plateau_all_gap_sharing')
A_HYPHEN = ('first-contact-visit-count', 'all-gap-sharing')
A_CAMEL = ('PlateauFirstContactVisitCount', 'PlateauAllGapSharing')
B_IMPORT_1 = ('import TurmiteLean.Highways.PlateauAllGapSharing.VisitCount\n',
              'import TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion\n')
B_IMPORT_2 = ('import TurmiteLean.Highways.PlateauAllGapSharing.ShortestGap\n',
              'import TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing\n')

# (file of the model, file of the new driver, [(class, old, new, asserted count), ...] in the order of application)
PLAN = [
    ('KernelAudit.lean', 'KernelAudit.lean', [
        ('a', A_CAMEL[0], A_CAMEL[1], 7),
        ('a', A_UNDERSCORE[0], A_UNDERSCORE[1], 5),
        ('a', A_HYPHEN[0], A_HYPHEN[1], 1),
        ('b', B_IMPORT_1[0], B_IMPORT_1[1], 1),
        ('b', B_IMPORT_2[0], B_IMPORT_2[1], 1),
        ('d', 'taken unchanged from scripts/plateau_south_support_side/KernelAudit.lean.',
              'taken unchanged from scripts/plateau_first_contact_visit_count/KernelAudit.lean.', 1),
    ]),
    ('TheoremStatements.lean', 'TheoremStatements.lean', [
        ('e', ''.join('set_option pp.proofs true in\n#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.'
                      + name + '\n' for name in OLD_TARGETS),
              ''.join('set_option pp.proofs true in\n#check @TurmiteLean.Highways.PlateauAllGapSharing.'
                      + name + '\n' for name in NEW_TARGETS), 1),
        ('c', 'The signatures of the eight public plateau', 'The signatures of the two public plateau', 1),
        ('a', A_HYPHEN[0], A_HYPHEN[1], 1),
        ('d', '(the visit-count law of a first-contact cell, two short-gap consequences of it, and the sharing '
              'equivalence at v = u + rho + 3 with its complementary statement and the exclusive alternatives; the '
              'count law and the equivalence are paper deductions in section 6 of '
              'docs/m2_larger_gap_first_contact_shared_curve_audit.md)',
              '(at every admissible gap, a first-contact cell shares the base curve of the south side of the '
              'top-right footprint cell exactly when the lap u + rho visits a cell of that curve, the criterion of '
              'section 4 of docs/m2_larger_gap_first_contact_shared_curve_audit.md, and it does so if that south side '
              'lies on the origin curve of the lap u + rho + 1)', 1),
        ('a', A_CAMEL[0], A_CAMEL[1], 2),
        ('b', B_IMPORT_1[0], B_IMPORT_1[1], 1),
        ('b', B_IMPORT_2[0], B_IMPORT_2[1], 1),
    ]),
    ('check_outputs.py', 'check_outputs.py', [
        ('a', A_UNDERSCORE[0], A_UNDERSCORE[1], 15),
        ('a', A_HYPHEN[0], A_HYPHEN[1], 8),
        ('a', A_CAMEL[0], A_CAMEL[1], 5),
        ('c', 'one of the eight target short names', 'one of the two target short names', 1),
        ('c', 'no public theorem other than the eight targets.', 'no public theorem other than the two targets.', 1),
        ('c', "       one of firstContact_later_visits_pos, firstContact_later_visits_mod_four,\n"
              "       firstContact_four_le_later_visits_of_not_exchanged, firstContact_exchanged_of_gap_three,\n"
              "       firstContact_later_counts_of_gap_four_of_not_exchanged, topRight_cell_shares_iff_onGamma_succ,\n"
              "       topRight_cell_not_shares_iff_onGamma_succ_succ, topRight_cell_onGamma_succ_xor_succ_succ, is a "
              "record's identity.\n",
              "       one of topRight_cell_shares_iff_visit, topRight_cell_shares_of_onGamma_succ, is a record's "
              "identity.\n", 1),
        ('c', 'holds exactly eight signature blocks', 'holds exactly two signature blocks', 1),
        ('c', 'declarations: 8 public theorems, P private', 'declarations: 2 public theorems, P private', 1),
        ('b', 'Declarations by defining module: ShortestGap n1, VisitCount n2.',
              'Declarations by defining module: NextLapSharing n1, VisitCriterion n2.', 1),
        ('c', 'Signatures captured for 8 public theorems;', 'Signatures captured for 2 public theorems;', 1),
        ('c', "TARGET_NAMES = ('firstContact_later_visits_pos', 'firstContact_later_visits_mod_four',\n"
              "                'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three',\n"
              "                'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ',\n"
              "                'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ')\n",
              "TARGET_NAMES = ('topRight_cell_shares_iff_visit', 'topRight_cell_shares_of_onGamma_succ')\n", 1),
    ]),
    ('verify_plateau_first_contact_visit_count.sh', 'verify_plateau_all_gap_sharing.sh', [
        ('a', A_UNDERSCORE[0], A_UNDERSCORE[1], 24),
        ('a', A_CAMEL[0], A_CAMEL[1], 8),
        ('a', A_HYPHEN[0], A_HYPHEN[1], 1),
        ('b', 'PlateauAllGapSharing.VisitCount and .ShortestGap of the M2 milestone',
              'PlateauAllGapSharing.VisitCriterion and .NextLapSharing of the M2 milestone', 1),
        ('d', ' of the M2 milestone of 2026-12-09, which prove the\n'
              '# visit-count law of a first-contact cell, two short-gap consequences of it, and the sharing equivalence at\n'
              '# v = u + rho + 3 with its complementary statement and the exclusive alternatives (the count law and the '
              'equivalence\n'
              '# are paper deductions in section 6 of docs/m2_larger_gap_first_contact_shared_curve_audit.md).\n',
              ' of the M2 milestone of 2026-12-09 on the all-gap\n'
              '# visit criterion, which prove, at every admissible gap, that a first-contact cell shares the base curve '
              'of the south\n'
              '# side of the top-right footprint cell exactly when the lap u + rho visits a cell of that curve (the '
              'criterion of\n'
              '# section 4 of docs/m2_larger_gap_first_contact_shared_curve_audit.md), and that it does so if that '
              'south side lies\n'
              '# on the origin curve of the lap u + rho + 1.\n', 1),
        ('c', 'of the eight public theorems (TheoremStatements.lean)',
              'of the two public theorems (TheoremStatements.lean)', 1),
        ('c', 'surface is exactly the eight theorems firstContact_later_visits_pos, firstContact_later_visits_mod_four,\n'
              '# firstContact_four_le_later_visits_of_not_exchanged, firstContact_exchanged_of_gap_three,\n'
              '# firstContact_later_counts_of_gap_four_of_not_exchanged, topRight_cell_shares_iff_onGamma_succ,\n'
              '# topRight_cell_not_shares_iff_onGamma_succ_succ and topRight_cell_onGamma_succ_xor_succ_succ, in the\n'
              '# sense that the module sources declare no public theorem other than these eight\n',
              'surface is exactly the two theorems topRight_cell_shares_iff_visit and '
              'topRight_cell_shares_of_onGamma_succ, in the\n'
              '# sense that the module sources declare no public theorem other than these two\n', 1),
        ('c', 'the captured signatures of the eight equal', 'the captured signatures of the two equal', 1),
        ('b', 'lake build TurmiteLean.Highways.PlateauAllGapSharing.VisitCount '
              'TurmiteLean.Highways.PlateauAllGapSharing.ShortestGap\n',
              'lake build TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion '
              'TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing\n', 1),
    ]),
]

RESIDUAL_PATTERNS = ['eight', 'Eight', 'VisitCount', 'ShortestGap', 'firstContact_', 'FirstContactVisitCount',
                     'first_contact_visit_count', 'first-contact-visit-count', 'onGamma_succ_succ', 'gap_three',
                     'gap_four', 'taken unchanged', 'rho + 3', 'section 6']


def build():
    results = []
    ok = True
    for model_name, new_name, replacements in PLAN:
        with open(os.path.join(MODEL, model_name), 'rb') as handle:
            raw = handle.read()
        text = raw.decode('utf-8')
        rows = []
        for step, (cls, old, new, asserted) in enumerate(replacements, 1):
            found = text.count(old)
            good = found == asserted
            ok = ok and good
            rows.append((step, cls, old, new, asserted, found, good))
            if good:
                text = text.replace(old, new)
        data = text.encode('utf-8')
        model_ascii = all(b < 128 for b in raw)
        new_ascii = all(b < 128 for b in data)
        if model_ascii and not new_ascii:
            ok = False
        results.append((model_name, new_name, raw, data, rows, model_ascii, new_ascii))
    return ok, results


def report(results):
    for model_name, new_name, raw, data, rows, model_ascii, new_ascii in results:
        print(f'== {model_name} -> {new_name}')
        print(f'   model: {len(raw)} bytes, {raw.count(b"\n")} lines, sha256 {hashlib.sha256(raw).hexdigest()}, '
              f'ASCII {model_ascii}')
        print(f'   new:   {len(data)} bytes, {data.count(b"\n")} lines, sha256 {hashlib.sha256(data).hexdigest()}, '
              f'ASCII {new_ascii}')
        for step, cls, old, new, asserted, found, good in rows:
            print(f'   step {step} ({cls}) asserted {asserted}, found {found}: {"OK" if good else "MISMATCH"} | '
                  f'old {old[:70]!r}{"..." if len(old) > 70 else ""}')
        text = data.decode('utf-8')
        residual = {p: text.count(p) for p in RESIDUAL_PATTERNS if text.count(p)}
        print(f'   residual occurrences in the new text (for review): {residual}')
        per_class = {}
        for _, cls, _, _, _, found, _ in rows:
            per_class[cls] = per_class.get(cls, 0) + 1
        print(f'   replacements per class (entries of the table): {dict(sorted(per_class.items()))}; '
              f'applications in all: {sum(found for *_, found, good in rows if good)}')


def write_table(results):
    lines = ['driver_replacements.txt: every replacement applied by '
             '/private/tmp/claude-501/s/287161708042/scratchpad/agv/make_driver.py, in the order of application per '
             'file; the count is the asserted number of occurrences, found equal before the replacement; old and new '
             'are Python string literals (repr).',
             'columns: new file | step | class | count | old | new', '']
    for model_name, new_name, raw, data, rows, model_ascii, new_ascii in results:
        for step, cls, old, new, asserted, found, good in rows:
            lines.append(f'{new_name} | {step} | ({cls}) | {asserted} | {old!r} | {new!r}')
        lines.append('')
    payload = ('\n'.join(lines) + '\n').encode('utf-8')
    with open(TABLE, 'xb') as handle:
        handle.write(payload)
    print(f'written {TABLE}: {len(payload)} bytes')


def create(path, data):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    try:
        os.fchmod(fd, 0o644)
        view = memoryview(data)
        while view:
            written = os.write(fd, view)
            view = view[written:]
    finally:
        os.close(fd)
    with open(path, 'rb') as handle:
        back = handle.read()
    if back != data:
        sys.exit(f'read-back differs for {path}')
    print(f'created {path}: {len(data)} bytes, {data.count(b"\n")} lines, mode {oct(os.stat(path).st_mode & 0o777)}, '
          f'sha256 {hashlib.sha256(data).hexdigest()}')


def main(argv):
    if len(argv) == 2 and argv[1] in ('dry-run', 'write'):
        ok, results = build()
        report(results)
        if not ok:
            print('ASSERTION FAILED: nothing written')
            return 1
        if argv[1] == 'dry-run':
            print('dry run: every assertion holds; nothing written')
            return 0
        os.mkdir(NEW)
        print(f'created directory {NEW}, mode {oct(os.stat(NEW).st_mode & 0o777)}')
        for model_name, new_name, raw, data, rows, model_ascii, new_ascii in results:
            create(os.path.join(NEW, new_name), data)
        write_table(results)
        return 0
    if len(argv) == 3 and argv[1] == 'copy-expected':
        with open(argv[2], 'rb') as handle:
            data = handle.read()
        print(f'source {argv[2]}: {len(data)} bytes, sha256 {hashlib.sha256(data).hexdigest()}')
        create(os.path.join(NEW, 'expected_theorem_statements.txt'), data)
        return 0
    print(__doc__)
    return 2


sys.exit(main(sys.argv))
