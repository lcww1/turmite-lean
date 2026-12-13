"""Prepare the scratch inputs of the controls C1 to C24 (maker: the Phase 2 subagent). Text processing only; it starts
no process and writes only under /private/tmp/claude-501/s/287161708042/scratchpad/lvs/controls/.

It reads the four outputs of a successful development run of scripts/plateau_last_visit_support_arcs/ (never
modifying them), the two new modules and the new driver files, and writes, each into a new directory:
  check inputs (the four outputs, modified as a control requires; stream, transcript and table kept consistent where
  the control says so), module-source directories (file names for W8), scan copies of the modules and drivers, and a
  copy of the driver folder without expected_theorem_statements.txt (C11b).
Usage: python3 -I controls_prepare.py DEV_EVIDENCE_DIRECTORY
"""
import os
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs'
C = A + '/controls'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
MODS = WT + '/TurmiteLean/Highways/PlateauLastVisitSupportArcs'
DRV = WT + '/scripts/plateau_last_visit_support_arcs'
DEV = sys.argv[1]
assert DEV.startswith(A + '/dev_evidence_')
TAG = 'plateau_last_visit_support_arcs'
STREAM, TRANSCRIPT = TAG + '_kernel_identities.txt', TAG + '_kernel_axiom_audit.txt'
TABLE, SIGS = TAG + '_kernel_declarations.txt', TAG + '_theorem_statements.txt'
NS = [('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauLastVisitSupportArcs')]
TARGETS = ['topRight_cell_north_history_eq_natParity_last_pass', 'topRight_cell_last_pass_exchanged',
           'topRight_cell_side_history_eq_natParity_last_pass', 'not_both_entry_sides_support_of_gap_three']
TARGET_MODULE = {TARGETS[0]: 'LastVisit', TARGETS[1]: 'LastVisit', TARGETS[2]: 'LastVisit', TARGETS[3]: 'SupportArcs'}
DEP_NAMES = {'propext': [('s', 'propext')], 'Classical.choice': [('s', 'Classical'), ('s', 'choice')],
             'Quot.sound': [('s', 'Quot'), ('s', 'sound')], 'sorryAx': [('s', 'sorryAx')]}


def enc(components):
    return '/'.join([str(len(components))] + [('s:' + v.encode('utf-8').hex()) if k == 's' else ('n:' + v)
                                              for k, v in components])


def dec(field):
    parts = field.split('/')
    assert int(parts[0]) == len(parts) - 1
    return [('s', bytes.fromhex(p[2:]).decode('utf-8')) if p.startswith('s:') else ('n', p[2:]) for p in parts[1:]]


def dotted(components):
    return '.'.join(v for _, v in components)


def render(name, deps):
    if not deps:
        return "'" + dotted(name) + "' does not depend on any axioms"
    return "'" + dotted(name) + "' depends on axioms: [" + ', '.join(dotted(d) for d in deps) + ']'


def read(name, binary=False):
    with open(os.path.join(DEV, name), 'rb') as handle:
        data = handle.read()
    return data if binary else data.decode('utf-8')


def load():
    lines = read(STREAM).split('\n')
    assert lines[-1] == ''
    lines = lines[:-1]
    recs = []
    for line in lines[1:-1]:
        f = line.split(' ')
        d = int(f[3])
        recs.append({'name': dec(f[2]), 'deps': [dec(x) for x in f[4:4 + d]],
                     'text': bytes.fromhex(f[-1]).decode('utf-8')})
    tlines = read(TABLE).split('\n')[:-1]
    rows = []
    for line in tlines[1:-1]:
        f = line.split(' ')
        rows.append({'kind': f[2], 'module': dec(f[3]), 'name': dec(f[4])})
    assert len(rows) == len(recs) and all(r['name'] == s['name'] for r, s in zip(rows, recs))
    return recs, rows, read(SIGS, binary=True)


def stream_text(recs, n=None, totals=None):
    n = len(recs) if n is None else n
    out = [f'turmite-lean-kernel-identities 1 {TAG} {n}']
    for i, r in enumerate(recs):
        out.append(' '.join(['D', str(i), enc(r['name']), str(len(r['deps']))] + [enc(d) for d in r['deps']]
                            + [r['text'].encode('utf-8').hex()]))
    sum_d = sum(len(r['deps']) for r in recs)
    sum_t = sum(len(r['text'].encode('utf-8')) for r in recs)
    if totals is not None:
        sum_d, sum_t = totals(sum_d, sum_t)
    out.append(f'end {len(recs)} {sum_d} {sum_t}')
    return '\n'.join(out) + '\n'


def transcript_text(recs):
    return ''.join(r['text'] + '\n' for r in recs)


def table_text(rows):
    out = [f'turmite-lean-kernel-declarations 1 {TAG} {len(rows)}']
    for i, r in enumerate(rows):
        out.append(' '.join(['I', str(i), r['kind'], enc(r['module']), enc(r['name'])]))
    out.append(f'end {len(rows)}')
    return '\n'.join(out) + '\n'


def write_file(path, data):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    with os.fdopen(fd, 'wb') as handle:
        handle.write(data if isinstance(data, bytes) else data.encode('utf-8'))


def write_set(cid, stream=None, transcript=None, table=None, sigs=None):
    """A check-input directory: the genuine bytes for every file not given."""
    d = os.path.join(C, cid)
    os.makedirs(d)
    write_file(os.path.join(d, STREAM), stream if stream is not None else read(STREAM, True))
    write_file(os.path.join(d, TRANSCRIPT), transcript if transcript is not None else read(TRANSCRIPT, True))
    write_file(os.path.join(d, TABLE), table if table is not None else read(TABLE, True))
    write_file(os.path.join(d, SIGS), sigs if sigs is not None else read(SIGS, True))
    return d


def module_name(stem):
    return NS + [('s', stem)]


def find(recs, name):
    hits = [i for i, r in enumerate(recs) if r['name'] == name]
    assert len(hits) == 1, (dotted(name), hits)
    return hits[0]


def copy_bytes(src, dst):
    with open(src, 'rb') as handle:
        write_file(dst, handle.read())


def sig_blocks(sigs):
    lines = sigs.decode('utf-8')[:-1].split('\n')
    starts = [k for k, line in enumerate(lines) if not line[:1].isspace()]
    assert len(starts) == 4
    bounds = starts + [len(lines)]
    return [lines[bounds[j]:bounds[j + 1]] for j in range(4)]


def sig_bytes(blocks):
    return ('\n'.join(line for block in blocks for line in block) + '\n').encode('utf-8')


def main():
    os.makedirs(C)
    notes = []
    recs, rows, sigs = load()
    genuine_stream, genuine_transcript, genuine_table = read(STREAM), read(TRANSCRIPT), read(TABLE)
    # The loaded data re-render to the genuine bytes (so every rewritten file below differs only where intended).
    assert stream_text(recs) == genuine_stream and transcript_text(recs) == genuine_transcript
    assert table_text(rows) == genuine_table
    assert all(render(r['name'], r['deps']) == r['text'] for r in recs)

    # Module-source directories (W8 reads only the file names *.lean).
    for cid, stems in [('modsrc_genuine', ['LastVisit', 'SupportArcs']),
                       ('modsrc_C12a_extra', ['LastVisit', 'SupportArcs', 'Extra']),
                       ('modsrc_C12b_only_LastVisit', ['LastVisit']),
                       ('modsrc_C12c_only_SupportArcs', ['SupportArcs'])]:
        d = os.path.join(C, cid)
        os.makedirs(d)
        for stem in stems:
            if stem == 'Extra':
                write_file(os.path.join(d, 'Extra.lean'), '-- a third file beside the two modules (control C12a)\n')
            else:
                copy_bytes(os.path.join(MODS, stem + '.lean'), os.path.join(d, stem + '.lean'))

    # C1: the genuine outputs.
    write_set('C1_genuine')

    # C2: one hex digit of the text of record 0 changed in the stream only (the quote 27 becomes 28).
    lines = genuine_stream.split('\n')
    f = lines[1].split(' ')
    assert f[-1].startswith('27')
    f[-1] = '28' + f[-1][2:]
    lines[1] = ' '.join(f)
    write_set('C2_stream_hex_digit', stream='\n'.join(lines))
    notes.append('C2: record 0, first byte of its text 0x27 -> 0x28, stream only')

    # C3: one dependency of one record replaced by sorryAx, text, transcript and totals consistent.
    r3 = [dict(r) for r in recs]
    i3 = next(i for i, r in enumerate(r3) if len(r['deps']) == 3)
    r3[i3] = dict(r3[i3], deps=r3[i3]['deps'][:2] + [DEP_NAMES['sorryAx']])
    r3[i3]['text'] = render(r3[i3]['name'], r3[i3]['deps'])
    write_set('C3_sorryAx_dependency', stream=stream_text(r3), transcript=transcript_text(r3))
    notes.append(f'C3: record {i3} ({dotted(recs[i3]["name"])}), third dependency -> sorryAx')

    # C4: each target's record removed from stream, transcript and table, consistently.
    for j, t in enumerate(TARGETS, 1):
        k = find(recs, NS + [('s', t)])
        r4 = [r for i, r in enumerate(recs) if i != k]
        w4 = [w for i, w in enumerate(rows) if i != k]
        write_set(f'C4{"abcd"[j - 1]}_remove_{t}', stream=stream_text(r4), transcript=transcript_text(r4),
                  table=table_text(w4))
        notes.append(f'C4{"abcd"[j - 1]}: record {k} ({t}) removed')

    # C5, C6: a record added consistently (at the end), kind thm, defining module LastVisit.
    for cid, name in [('C5_extra_public', NS + [('s', 'extra_public')]),
                      ('C6_extra_outside', [('s', 'TurmiteLean'), ('s', 'Parity'), ('s', 'extra_outside')])]:
        deps = [DEP_NAMES['propext']]
        r5 = recs + [{'name': name, 'deps': deps, 'text': render(name, deps)}]
        w5 = rows + [{'kind': 'thm', 'module': module_name('LastVisit'), 'name': name}]
        write_set(cid, stream=stream_text(r5), transcript=transcript_text(r5), table=table_text(w5))
        notes.append(f'{cid}: record {len(recs)} {dotted(name)} added (thm, module LastVisit, depends on propext)')

    # C7: one table row's module changed to TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion.
    w7 = [dict(w) for w in rows]
    w7[0] = dict(w7[0], module=[('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauNorthEdgeHistory'),
                                ('s', 'GapThreeCriterion')])
    write_set('C7_row_module_foreign', table=table_text(w7))
    notes.append('C7: row 0 module -> TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion')

    # C8: one table row's kind changed to opaque (row 1).
    w8 = [dict(w) for w in rows]
    w8[1] = dict(w8[1], kind='opaque')
    write_set('C8_row_kind_opaque', table=table_text(w8))
    notes.append(f'C8: row 1 ({dotted(rows[1]["name"])}) kind -> opaque')

    # C9: the table's rows 0 and 1 swapped (each line kept whole, its index included).
    tl = genuine_table.split('\n')
    tl[1], tl[2] = tl[2], tl[1]
    write_set('C9_rows_swapped', table='\n'.join(tl))
    notes.append('C9: table lines of rows 0 and 1 swapped')

    # C10: signatures: one block removed (each of the four), a fifth block appended, blocks 1 and 2 swapped.
    blocks = sig_blocks(sigs)
    for j in range(4):
        write_set(f'C10{"abcd"[j]}_signature_block_{j + 1}_removed',
                  sigs=sig_bytes([b for i, b in enumerate(blocks) if i != j]))
    write_set('C10e_fifth_block', sigs=sig_bytes(blocks + [blocks[3]]))
    write_set('C10f_blocks_1_2_swapped', sigs=sig_bytes([blocks[1], blocks[0], blocks[2], blocks[3]]))
    notes.append('C10e: a copy of block 4 appended as a fifth block; C10f: blocks 1 and 2 in the opposite order')

    # C11: one byte changed inside each block (the first u of its second line becomes w); and the missing expected file.
    for j in range(4):
        changed = [list(b) for b in blocks]
        line = changed[j][1]
        pos = line.index('u')
        changed[j][1] = line[:pos] + 'w' + line[pos + 1:]
        write_set(f'C11{"abcd"[j]}_signature_byte_block_{j + 1}', sigs=sig_bytes(changed))
    d = os.path.join(C, 'C11e_driver_copy_without_expected', 'plateau_last_visit_support_arcs')
    os.makedirs(d)
    for name in ['KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py',
                 'verify_plateau_last_visit_support_arcs.sh']:
        copy_bytes(os.path.join(DRV, name), os.path.join(d, name))
    notes.append('C11e: copy of the driver folder without expected_theorem_statements.txt; checker run from it')

    # C12 uses C1's inputs with the module-source directories above.

    # C14, C17 (scan), C18: scan copies of the modules, each in its own directory beside the other module.
    def scan_copy(cid, changed_stem, transform):
        dd = os.path.join(C, cid)
        os.makedirs(dd)
        for stem in ['LastVisit', 'SupportArcs']:
            with open(os.path.join(MODS, stem + '.lean'), encoding='utf-8') as handle:
                text = handle.read()
            if stem == changed_stem:
                text = transform(text)
            write_file(os.path.join(dd, stem + '.lean'), text)

    end_line = '\nend TurmiteLean.Highways.PlateauLastVisitSupportArcs\n'

    def before_end(line):
        def transform(text):
            assert text.count(end_line) == 1 and text.endswith(end_line)
            return text.replace(end_line, '\n' + line + end_line)
        return transform

    scan_copy('C14a_comment_bare_word', 'LastVisit', before_end('-- sorry'))
    scan_copy('C14b_native_decide_line', 'LastVisit', before_end('  native_decide'))
    scan_copy('C14c_set_option_line', 'LastVisit', before_end('set_option maxHeartbeats 400000 in'))
    scan_copy('C14d_def_line', 'LastVisit', before_end('def extra : Nat := 0'))
    scan_copy('C14e_fifth_public_theorem', 'LastVisit', before_end('theorem extra_public : True := True.intro'))
    scan_copy('C14f_attribute_line', 'LastVisit', before_end('@[simp] private theorem extra_attr : True := True.intro'))

    def docstring_instance(text):
        anchor = '\n**Setting.** For return indices `u` and `v` of the blank start write t(i) for\n'
        assert text.count(anchor) == 1
        return text.replace(anchor, '\ninstance is the first word of this inserted docstring line\n' + anchor[1:], 1)
    scan_copy('C14g_docstring_line_instance', 'LastVisit', docstring_instance)
    scan_copy('C14h_fifth_public_theorem_in_SupportArcs', 'SupportArcs',
              before_end('theorem extra_public : True := True.intro'))

    for t in TARGETS:
        stem = TARGET_MODULE[t]
        def make_private(text, t=t):
            head = 'theorem ' + t + ' '
            assert text.count('\n' + head) == 1
            return text.replace('\n' + head, '\nprivate ' + head)
        scan_copy(f'C17scan_{t}', stem, make_private)
    scan_copy('C18_other_target_name_in_LastVisit', 'LastVisit',
              before_end('theorem not_both_entry_sides_support_of_gap_three : True := True.intro'))

    # C17 (signatures): the original stream, transcript and table; that theorem's signature block absent.
    for j, t in enumerate(TARGETS):
        write_set(f'C17sig_{t}', sigs=sig_bytes([b for i, b in enumerate(blocks) if i != j]))
    # C17 (inventory): the target's record carries the private name of the same module (constructed, not by Lean).
    for t in TARGETS:
        k = find(recs, NS + [('s', t)])
        private = [('s', '_private')] + module_name(TARGET_MODULE[t]) + [('n', '0')] + NS + [('s', t)]
        assert all(r['name'] != private for r in recs)
        r17 = [dict(r) for r in recs]
        w17 = [dict(w) for w in rows]
        r17[k] = dict(r17[k], name=private)
        r17[k]['text'] = render(private, r17[k]['deps'])
        w17[k] = dict(w17[k], name=private)
        assert w17[k]['module'] == module_name(TARGET_MODULE[t])
        write_set(f'C17inv_{t}', stream=stream_text(r17), transcript=transcript_text(r17), table=table_text(w17))
        notes.append(f'C17inv_{t}: record {k} renamed to {dotted(private)} (kind {w17[k]["kind"]}, '
                     f'{len(r17[k]["deps"])} dependencies, unchanged)')

    # Added controls.
    # C19: record 0 duplicated (stream, transcript, table consistent): W2.
    r19 = [recs[0]] + recs
    w19 = [rows[0]] + rows
    write_set('C19_duplicate_record', stream=stream_text(r19), transcript=transcript_text(r19), table=table_text(w19))
    # C20: a record's text claims no axioms while its dependency fields list three (transcript, totals consistent): W6.
    r20 = [dict(r) for r in recs]
    i20 = next(i for i, r in enumerate(r20) if len(r['deps']) == 3)
    r20[i20] = dict(r20[i20], text="'" + dotted(r20[i20]['name']) + "' does not depend on any axioms")
    write_set('C20_text_contradicts_dependencies', stream=stream_text(r20), transcript=transcript_text(r20))
    notes.append(f'C20: record {i20} text claims no axioms; its three dependency fields kept')
    # C23 (informational): a PUBLIC generated-auxiliary-shaped record under a target, added consistently.
    aux = NS + [('s', TARGETS[1]), ('s', '_proof_1_1')]
    r23 = recs + [{'name': aux, 'deps': [DEP_NAMES['propext']], 'text': render(aux, [DEP_NAMES['propext']])}]
    w23 = rows + [{'kind': 'thm', 'module': module_name('LastVisit'), 'name': aux}]
    write_set('C23_public_auxiliary_of_target', stream=stream_text(r23), transcript=transcript_text(r23),
              table=table_text(w23))
    # C24: the trailer's text total off by one: W1.
    write_set('C24_trailer_total_off_by_one', stream=stream_text(recs, totals=lambda d, t: (d, t + 1)))
    # C21, C22: scan copies of the driver files.
    dd = os.path.join(C, 'C21_driver_bare_word')
    os.makedirs(dd)
    with open(os.path.join(DRV, 'TheoremStatements.lean'), encoding='utf-8') as handle:
        ts = handle.read()
    write_file(os.path.join(dd, 'TheoremStatements.lean'), ts + '-- sorry\n')
    copy_bytes(os.path.join(DRV, 'KernelAudit.lean'), os.path.join(dd, 'KernelAudit.lean'))
    dd = os.path.join(C, 'C22_driver_kind_word')
    os.makedirs(dd)
    write_file(os.path.join(dd, 'TheoremStatements.lean'), ts + '-- an axiom is named here\n')
    copy_bytes(os.path.join(DRV, 'KernelAudit.lean'), os.path.join(dd, 'KernelAudit.lean'))

    write_file(os.path.join(C, 'prepare_notes.txt'), '\n'.join(notes) + '\n')
    print('\n'.join(notes))


if __name__ == '__main__':
    main()
