"""Scratch preparation of the Phase 2 controls (subagent): text processing only, run as
`python3 -I controls_prep.py EVIDENCE_DIR`.

It reads the five outputs of a successful development run (EVIDENCE_DIR, never modified), the two frozen modules and
the files of the new driver folder (each by its full name), and creates /private/tmp/claude-501/s/287161708042/
scratchpad/fcv/controls (which must not exist) with one directory per control: for a `check` control the copied or
altered outputs in <id>/ev, the source directory in <id>/src, the checker in <id>/checker, the description in
<id>/what and the requirement in <id>/expect; for a `scan` control the two module copies <id>/VisitCount.lean and
<id>/ShortestGap.lean (one of them altered) with <id>/what and <id>/expect. Every altered stream, transcript and table
is rebuilt from the parsed records, so indices and totals stay consistent unless the control alters them on purpose;
the genuine records are rebuilt first and must reproduce the genuine files byte for byte. It starts no process.
"""

import os
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/fcv'
OUT = A + '/controls'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODULE_DIR = REPO + '/TurmiteLean/Highways/PlateauFirstContactVisitCount'
DRIVER = REPO + '/scripts/plateau_first_contact_visit_count'
CHECKER = DRIVER + '/check_outputs.py'
TAG = 'plateau_first_contact_visit_count'
STREAM = TAG + '_kernel_identities.txt'
TRANSCRIPT = TAG + '_kernel_axiom_audit.txt'
TABLE = TAG + '_kernel_declarations.txt'
SIGNATURES = TAG + '_theorem_statements.txt'
NS = ['TurmiteLean', 'Highways', 'PlateauFirstContactVisitCount']
EIGHT = ['firstContact_later_visits_pos', 'firstContact_later_visits_mod_four',
         'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three',
         'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ',
         'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ']


def hexs(text):
    return text.encode('utf-8').hex()


def ident(components):
    """The stream encoding of a name given as a list of string components."""
    return '/'.join([str(len(components))] + ['s:' + hexs(c) for c in components])


def read(path):
    with open(path, 'rb') as handle:
        return handle.read()


def write(path, data):
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    with os.fdopen(descriptor, 'wb') as handle:
        handle.write(data if isinstance(data, bytes) else data.encode('utf-8'))


def parse(ev):
    stream = read(os.path.join(ev, STREAM)).decode('ascii').split('\n')
    assert stream[-1] == ''
    records = []
    for line in stream[1:-2]:
        fields = line.split(' ')
        d = int(fields[3])
        records.append({'name': fields[2], 'deps': fields[4:4 + d], 'text': bytes.fromhex(fields[-1]).decode('utf-8')})
    table = read(os.path.join(ev, TABLE)).decode('ascii').split('\n')
    assert table[-1] == ''
    rows = []
    for line in table[1:-2]:
        fields = line.split(' ')
        rows.append({'kind': fields[2], 'module': fields[3], 'name': fields[4]})
    return records, rows


def build(records, rows, n_table=None, trailer_d_offset=0):
    n = len(records)
    stream = ['turmite-lean-kernel-identities 1 ' + TAG + ' ' + str(n)]
    for i, r in enumerate(records):
        stream.append(' '.join(['D', str(i), r['name'], str(len(r['deps']))] + r['deps'] + [hexs(r['text'])]))
    stream.append('end %d %d %d' % (n, sum(len(r['deps']) for r in records) + trailer_d_offset,
                                     sum(len(r['text'].encode('utf-8')) for r in records)))
    transcript = ''.join(r['text'] + '\n' for r in records)
    m = len(rows) if n_table is None else n_table
    table = ['turmite-lean-kernel-declarations 1 ' + TAG + ' ' + str(m)]
    for i, row in enumerate(rows):
        table.append(' '.join(['I', str(i), row['kind'], row['module'], row['name']]))
    table.append('end ' + str(m))
    return ('\n'.join(stream) + '\n').encode('ascii'), transcript.encode('utf-8'), ('\n'.join(table) + '\n').encode('ascii')


def blocks(signatures):
    """The signature blocks of the signatures text: lists of lines, a block starting at a line without leading space."""
    lines = signatures.split('\n')
    assert lines[-1] == ''
    result = []
    for line in lines[:-1]:
        if line[:1].isspace():
            result[-1].append(line)
        else:
            result.append([line])
    return result


def join_blocks(parts):
    return ''.join(line + '\n' for block in parts for line in block)


MANIFEST = []


def check_control(cid, what, expect, stream, transcript, table, signatures, toolchain, src, checker=CHECKER):
    base = os.path.join(OUT, 'check', cid)
    os.makedirs(os.path.join(base, 'ev'))
    write(os.path.join(base, 'ev', STREAM), stream)
    write(os.path.join(base, 'ev', TRANSCRIPT), transcript)
    write(os.path.join(base, 'ev', TABLE), table)
    write(os.path.join(base, 'ev', SIGNATURES), signatures)
    write(os.path.join(base, 'ev', 'toolchain.txt'), toolchain)
    write(os.path.join(base, 'src'), src)
    write(os.path.join(base, 'checker'), checker)
    write(os.path.join(base, 'what'), what)
    write(os.path.join(base, 'expect'), expect)
    MANIFEST.append((cid, 'check', expect, what))


def scan_control(cid, what, expect, vc, sg):
    base = os.path.join(OUT, 'scan', cid)
    os.makedirs(base)
    write(os.path.join(base, 'VisitCount.lean'), vc)
    write(os.path.join(base, 'ShortestGap.lean'), sg)
    write(os.path.join(base, 'what'), what)
    write(os.path.join(base, 'expect'), expect)
    MANIFEST.append((cid, 'scan', expect, what))


def insert_before(text, marker, line):
    assert text.count(marker) >= 1, marker
    position = text.index(marker)
    return text[:position] + line + '\n' + text[position:]


def insert_after_line(text, marker_line, line):
    assert text.count(marker_line + '\n') == 1, marker_line
    return text.replace(marker_line + '\n', marker_line + '\n' + line + '\n', 1)


def main(argv):
    ev = argv[1]
    if os.path.exists(OUT):
        raise SystemExit('the controls directory exists already: ' + OUT)
    genuine = {name: read(os.path.join(ev, name)) for name in (STREAM, TRANSCRIPT, TABLE, SIGNATURES, 'toolchain.txt')}
    records, rows = parse(ev)
    rebuilt = build(records, rows)
    assert rebuilt == (genuine[STREAM], genuine[TRANSCRIPT], genuine[TABLE]), 'the rebuild does not reproduce the outputs'
    signatures = genuine[SIGNATURES].decode('utf-8')
    sig_blocks = blocks(signatures)
    assert len(sig_blocks) == 8
    assert join_blocks(sig_blocks) == signatures
    vc = read(MODULE_DIR + '/VisitCount.lean').decode('utf-8')
    sg = read(MODULE_DIR + '/ShortestGap.lean').decode('utf-8')
    toolchain = genuine['toolchain.txt']

    os.makedirs(OUT)
    for sub, files in (('src_genuine', {'VisitCount.lean': vc, 'ShortestGap.lean': sg}),
                       ('src_extra', {'VisitCount.lean': vc, 'ShortestGap.lean': sg,
                                      'Extra.lean': '-- a scratch file of control C12a; never compiled\n'}),
                       ('src_only_vc', {'VisitCount.lean': vc}),
                       ('src_only_sg', {'ShortestGap.lean': sg})):
        os.makedirs(os.path.join(OUT, sub))
        for name, content in files.items():
            write(os.path.join(OUT, sub, name), content)
    os.makedirs(os.path.join(OUT, 'driver_copy'))
    for name in ('KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py',
                 'verify_plateau_first_contact_visit_count.sh'):
        write(os.path.join(OUT, 'driver_copy', name), read(os.path.join(DRIVER, name)))
    src = OUT + '/src_genuine'
    g = (genuine[STREAM], genuine[TRANSCRIPT], genuine[TABLE])

    # C1: the genuine copy.
    check_control('C01', 'the genuine copy of the development outputs', 'pass', *g, genuine[SIGNATURES], toolchain, src)

    # C2: one hex digit of the text of record 0 changed in the stream only (the quote 27 becomes 28).
    lines = genuine[STREAM].decode('ascii').split('\n')
    fields = lines[1].split(' ')
    assert fields[-1].startswith('27')
    fields[-1] = '28' + fields[-1][2:]
    lines[1] = ' '.join(fields)
    check_control('C02', 'record 0: the first hex pair of its text 27 -> 28 in the stream only', 'fail W5 or W1',
                  '\n'.join(lines).encode('ascii'), genuine[TRANSCRIPT], genuine[TABLE], genuine[SIGNATURES],
                  toolchain, src)

    # C3: one dependency (propext) of the first record that has it replaced by sorryAx; text, transcript, totals made
    # consistent.
    propext = ident(['propext'])
    sorry_ax = ident(['sorryAx'])
    k = next(i for i, r in enumerate(records) if propext in r['deps'])
    altered = [dict(r, deps=list(r['deps'])) for r in records]
    altered[k]['deps'] = [sorry_ax if dep == propext else dep for dep in altered[k]['deps']]
    head, sep, tail = altered[k]['text'].partition("' depends on axioms: [")
    assert sep and 'propext' in tail
    altered[k]['text'] = head + sep + tail.replace('propext', 'sorryAx')
    check_control('C03', f'record {k}: dependency propext replaced by sorryAx, text and totals consistent', 'fail W3',
                  *build(altered, rows), genuine[SIGNATURES], toolchain, src)

    # C4: each target's record removed from the stream, the transcript and the table together.
    for t, name in enumerate(EIGHT, 1):
        target = ident(NS + [name])
        idx = [i for i, r in enumerate(records) if r['name'] == target]
        assert len(idx) == 1, name
        keep = [r for i, r in enumerate(records) if i != idx[0]]
        keep_rows = [row for i, row in enumerate(rows) if i != idx[0]]
        check_control(f'C04_{t}', f'the record of target {t} ({name}, index {idx[0]}) removed, consistently',
                      'fail W4', *build(keep, keep_rows), genuine[SIGNATURES], toolchain, src)

    module_vc = ident(NS + ['VisitCount'])

    # C5 and C6: a record added consistently for a ninth public name, and for a name outside the namespace.
    for cid, components in (('C05', NS + ['extra_public']), ('C06', ['TurmiteLean', 'Parity', 'extra_outside'])):
        name = ident(components)
        text = "'" + '.'.join(components) + "' does not depend on any axioms"
        added = records + [{'name': name, 'deps': [], 'text': text}]
        added_rows = rows + [{'kind': 'thm', 'module': module_vc, 'name': name}]
        check_control(cid, f'a record added consistently for {".".join(components)} (kind thm, module VisitCount)',
                      'fail W9', *build(added, added_rows), genuine[SIGNATURES], toolchain, src)

    # C7: one table row's module changed to TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.
    changed = [dict(row) for row in rows]
    changed[0]['module'] = ident(['TurmiteLean', 'Highways', 'PlateauSouthSupportSide', 'SharedBaseCurve'])
    check_control('C07', 'table row 0: module -> TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve',
                  'fail W8', *build(records, changed), genuine[SIGNATURES], toolchain, src)

    # C8: one table row's kind changed to opaque (the first private record).
    k8 = next(i for i, r in enumerate(records) if r['name'].split('/')[1] == 's:' + hexs('_private'))
    changed = [dict(row) for row in rows]
    changed[k8]['kind'] = 'opaque'
    check_control('C08', f'table row {k8} (the first private record): kind -> opaque', 'fail W9',
                  *build(records, changed), genuine[SIGNATURES], toolchain, src)

    # C9: the order of table rows 0 and 1 swapped (the whole lines).
    tlines = genuine[TABLE].decode('ascii').split('\n')
    tlines[1], tlines[2] = tlines[2], tlines[1]
    check_control('C09', 'table rows 0 and 1 swapped (whole lines)', 'fail W7', genuine[STREAM], genuine[TRANSCRIPT],
                  '\n'.join(tlines).encode('ascii'), genuine[SIGNATURES], toolchain, src)

    # C10: the signatures file with one block removed (each), a ninth block appended, two blocks swapped.
    for b in range(8):
        parts = [block for i, block in enumerate(sig_blocks) if i != b]
        check_control(f'C10_remove_{b + 1}', f'signature block {b + 1} removed', 'fail W10', *g,
                      join_blocks(parts), toolchain, src)
    check_control('C10_ninth', 'a ninth block appended (a copy of block 1)', 'fail W10', *g,
                  join_blocks(sig_blocks + [sig_blocks[0]]), toolchain, src)
    for a, b in ((4, 5), (0, 1)):
        parts = list(sig_blocks)
        parts[a], parts[b] = parts[b], parts[a]
        check_control(f'C10_swap_{a + 1}_{b + 1}', f'signature blocks {a + 1} and {b + 1} in the opposite order',
                      'fail W10', *g, join_blocks(parts), toolchain, src)

    # C11: one byte changed inside each block (the first letter of its second line, u -> w or similar), and the
    # checker of a driver-folder copy without expected_theorem_statements.txt.
    for b in range(8):
        parts = [list(block) for block in sig_blocks]
        line = parts[b][1]
        position = next(i for i, c in enumerate(line) if c.isascii() and c.isalnum())
        old = line[position]
        new = 'w' if old != 'w' else 'x'
        parts[b][1] = line[:position] + new + line[position + 1:]
        check_control(f'C11_byte_{b + 1}', f'block {b + 1}, line 2: one byte {old!r} -> {new!r}', 'fail W11', *g,
                      join_blocks(parts), toolchain, src)
    check_control('C11_noexpected', 'the checker of a scratch copy of the driver folder without '
                  'expected_theorem_statements.txt, on the genuine copy', 'fail W11', *g, genuine[SIGNATURES],
                  toolchain, src, checker=OUT + '/driver_copy/check_outputs.py')

    # C12: the module source directory with a third file, and with one module only.
    check_control('C12_extra', 'MODULE_SOURCE_DIR with a third file Extra.lean beside the two modules', 'fail W8', *g,
                  genuine[SIGNATURES], toolchain, OUT + '/src_extra')
    check_control('C12_only_vc', 'MODULE_SOURCE_DIR with VisitCount.lean only', 'fail W8', *g, genuine[SIGNATURES],
                  toolchain, OUT + '/src_only_vc')
    check_control('C12_only_sg', 'MODULE_SOURCE_DIR with ShortestGap.lean only', 'fail W8', *g, genuine[SIGNATURES],
                  toolchain, OUT + '/src_only_sg')

    # C17 (check part): the signature block of the theorem made private (block 1 of VisitCount, block 6 of
    # ShortestGap) absent from a development copy.
    for b, label in ((0, 'vc'), (5, 'sg')):
        parts = [block for i, block in enumerate(sig_blocks) if i != b]
        check_control(f'C17_check_{label}', f'signature block {b + 1} ({EIGHT[b]}) absent', 'fail (W10 expected)', *g,
                      join_blocks(parts), toolchain, src)

    # C19 to C23, added: W2, W6, W1 totals, W9 auxiliary shape, W7 header count.
    k19 = 5
    duplicated = records[:k19 + 1] + [dict(records[k19])] + records[k19 + 1:]
    duplicated_rows = rows[:k19 + 1] + [dict(rows[k19])] + rows[k19 + 1:]
    check_control('C19', f'record {k19} duplicated consistently in all three files', 'fail W2',
                  *build(duplicated, duplicated_rows), genuine[SIGNATURES], toolchain, src)
    k20 = next(i for i, r in enumerate(records) if r['deps'])
    wrong = [dict(r) for r in records]
    wrong[k20]['text'] = wrong[k20]['text'].split("' depends on axioms:")[0] + "' does not depend on any axioms"
    check_control('C20', f'record {k20}: text says no axioms although it lists dependencies (transcript and totals '
                  'consistent)', 'fail W6', *build(wrong, rows), genuine[SIGNATURES], toolchain, src)
    check_control('C21', 'stream trailer: the dependency total plus one', 'fail W1',
                  build(records, rows, trailer_d_offset=1)[0], genuine[TRANSCRIPT], genuine[TABLE],
                  genuine[SIGNATURES], toolchain, src)
    aux = next(i for i, r in enumerate(records) if r['name'].endswith('/s:' + hexs('_proof_1_1')))
    renamed = [dict(r) for r in records]
    renamed_rows = [dict(row) for row in rows]
    old_name = renamed[aux]['name']
    new_name = old_name[:-len(hexs('_proof_1_1'))] + hexs('_proofx_1')
    renamed[aux]['name'] = new_name
    renamed[aux]['text'] = renamed[aux]['text'].replace('._proof_1_1', '._proofx_1')
    renamed_rows[aux]['name'] = new_name
    check_control('C22', f'record {aux}: a generated auxiliary _proof_1_1 renamed _proofx_1 consistently', 'fail W9',
                  *build(renamed, renamed_rows), genuine[SIGNATURES], toolchain, src)
    check_control('C23', 'table header and last line N + 1 (rows unchanged)', 'fail W7', genuine[STREAM],
                  genuine[TRANSCRIPT], build(records, rows, n_table=len(rows) + 1)[2], genuine[SIGNATURES], toolchain,
                  src)

    # C13 needs no copies (the genuine modules and driver files are scanned in place).
    # C14: scan controls.
    open_line = 'open TurmiteLean.Parity PlateauSeparation PlateauFirstContact'
    first_print = '#print axioms'
    scan_control('C14_1', 'VisitCount: a comment line "-- sorry" after the open line', 'fail',
                 insert_after_line(vc, open_line, '-- sorry'), sg)
    scan_control('C14_2', 'VisitCount: a tactic line "  native_decide" after the line "  rfl" of symbol_succ', 'fail',
                 insert_after_line(vc, '  rfl', '  native_decide'), sg)
    scan_control('C14_3', 'VisitCount: a line "set_option maxHeartbeats 400000 in" before the first public theorem',
                 'fail', insert_before(vc, 'theorem firstContact_later_visits_pos',
                                       'set_option maxHeartbeats 400000 in'), sg)
    scan_control('C14_4', 'VisitCount: a line "def extra : Nat := 0" after the open line', 'fail',
                 insert_after_line(vc, open_line, 'def extra : Nat := 0'), sg)
    scan_control('C14_5', 'VisitCount: a ninth public theorem "theorem extra_public : True := True.intro"', 'fail',
                 insert_before(vc, first_print, 'theorem extra_public : True := True.intro'), sg)
    scan_control('C14_6', 'VisitCount: a line "@[simp] private theorem extra_attr : True := True.intro"', 'fail',
                 insert_before(vc, first_print, '@[simp] private theorem extra_attr : True := True.intro'), sg)
    scan_control('C14_7', 'VisitCount: a docstring line "instance" after the line "/-!" (nothing else changed)', 'pass',
                 insert_after_line(vc, '/-!', 'instance'), sg)
    scan_control('C14_8', 'ShortestGap: a ninth public theorem "theorem extra_public : True := True.intro"', 'fail',
                 vc, insert_before(sg, first_print, 'theorem extra_public : True := True.intro'))
    # C17 (scan part): one public theorem made private in each module.
    assert vc.count('\ntheorem firstContact_later_visits_pos ') == 1
    scan_control('C17_scan_vc', 'VisitCount: "theorem firstContact_later_visits_pos" made private', 'report',
                 vc.replace('\ntheorem firstContact_later_visits_pos ', '\nprivate theorem firstContact_later_visits_pos ',
                            1), sg)
    assert sg.count('\ntheorem topRight_cell_shares_iff_onGamma_succ ') == 1
    scan_control('C17_scan_sg', 'ShortestGap: "theorem topRight_cell_shares_iff_onGamma_succ" made private', 'report',
                 vc, sg.replace('\ntheorem topRight_cell_shares_iff_onGamma_succ ',
                                '\nprivate theorem topRight_cell_shares_iff_onGamma_succ ', 1))
    # C18: a public theorem with a target name of the other module added to VisitCount.
    scan_control('C18', 'VisitCount: "theorem topRight_cell_shares_iff_onGamma_succ : True := True.intro" added',
                 'report', insert_before(vc, first_print,
                                         'theorem topRight_cell_shares_iff_onGamma_succ : True := True.intro'), sg)

    write(os.path.join(OUT, 'manifest.tsv'), ''.join('\t'.join(row) + '\n' for row in MANIFEST))
    print('controls prepared:', len(MANIFEST), '(check', sum(1 for r in MANIFEST if r[1] == 'check'), '; scan',
          sum(1 for r in MANIFEST if r[1] == 'scan'), ')')
    print('records', len(records), 'rows', len(rows), 'C3 record', k, 'C8 row', k8, 'C20 record', k20, 'C22 record',
          aux)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
