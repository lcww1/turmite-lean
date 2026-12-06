"""Prepare the scratch copies for the Phase 2 controls (text processing only; python3 -I; starts no process).

It reads the successful development destination dev_evidence_1 (never modified), the frozen module and the new
driver's check_outputs.py, KernelAudit.lean and TheoremStatements.lean, and writes, under A/controls/ (which must not
exist), one directory per control that needs files, plus manifest.txt (control, what was changed, expected exit
status, expected diagnostic label). It runs nothing: the invocations are separate commands.
"""

import os
import shutil
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs'
DEV = A + '/dev_evidence_1'
CTRL = A + '/controls'
MODULE = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean'
DRIVER = '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_lower_row_separation'
P = 'plateau_lower_row_separation'
STREAM, TRANSCRIPT, TABLE, SIGS = (P + '_kernel_identities.txt', P + '_kernel_axiom_audit.txt',
                                   P + '_kernel_declarations.txt', P + '_theorem_statements.txt')


def hexs(s):
    return s.encode('utf-8').hex()


def ident(components):
    parts = [('n:' + c[1:]) if c.startswith('#') else ('s:' + hexs(c)) for c in components]
    return '/'.join([str(len(parts))] + parts)


def unident(field):
    parts = field.split('/')[1:]
    return '.'.join(bytes.fromhex(p[2:]).decode('utf-8') if p.startswith('s:') else p[2:] for p in parts)


def read_dev():
    stream = open(DEV + '/' + STREAM, encoding='ascii').read().split('\n')[:-1]
    table = open(DEV + '/' + TABLE, encoding='ascii').read().split('\n')[:-1]
    records = []
    for line in stream[1:-1]:
        f = line.split(' ')
        d = int(f[3])
        records.append([f[2], f[4:4 + d], bytes.fromhex(f[-1]).decode('utf-8')])
    rows = []
    for line in table[1:-1]:
        f = line.split(' ')
        rows.append([f[2], f[3], f[4]])
    sigs = open(DEV + '/' + SIGS, encoding='utf-8').read()
    return records, rows, sigs


def write_set(name, records, rows, sigs, stream_tag=P, table_tag=P):
    d = CTRL + '/' + name
    os.mkdir(d)
    lines = ['turmite-lean-kernel-identities 1 %s %d' % (stream_tag, len(records))]
    for i, (nm, deps, text) in enumerate(records):
        lines.append(' '.join(['D', str(i), nm, str(len(deps))] + deps + [hexs(text)]))
    lines.append('end %d %d %d' % (len(records), sum(len(r[1]) for r in records),
                                   sum(len(r[2].encode('utf-8')) for r in records)))
    open(d + '/' + STREAM, 'x', encoding='ascii').write('\n'.join(lines) + '\n')
    open(d + '/' + TRANSCRIPT, 'x', encoding='utf-8').write(''.join(r[2] + '\n' for r in records))
    tl = ['turmite-lean-kernel-declarations 1 %s %d' % (table_tag, len(rows))]
    for i, (kind, mod, nm) in enumerate(rows):
        tl.append(' '.join(['I', str(i), kind, mod, nm]))
    tl.append('end %d' % len(rows))
    open(d + '/' + TABLE, 'x', encoding='ascii').write('\n'.join(tl) + '\n')
    open(d + '/' + SIGS, 'x', encoding='utf-8').write(sigs)
    shutil.copyfile(DEV + '/toolchain.txt', d + '/toolchain.txt')
    return d


def copy_raw(name, skip=None):
    d = CTRL + '/' + name
    os.mkdir(d)
    for f in sorted(os.listdir(DEV)):
        if f != skip:
            shutil.copyfile(DEV + '/' + f, d + '/' + f)
    return d


def deps_text(nm_field, deps):
    names = {'1/s:' + hexs('propext'): 'propext', ident(['Classical', 'choice']): 'Classical.choice',
             ident(['Quot', 'sound']): 'Quot.sound', ident(['sorryAx']): 'sorryAx'}
    rendered = unident(nm_field)
    if not deps:
        return "'" + rendered + "' does not depend on any axioms"
    return "'" + rendered + "' depends on axioms: [" + ', '.join(names[x] for x in deps) + ']'


def blocks(sigs):
    lines = sigs[:-1].split('\n')
    starts = [k for k, line in enumerate(lines) if not line[:1].isspace()]
    assert len(starts) == 2 and starts[0] == 0, starts
    return ['\n'.join(lines[starts[0]:starts[1]]) + '\n', '\n'.join(lines[starts[1]:]) + '\n']


def module_copy(name, text):
    d = CTRL + '/' + name
    os.mkdir(d)
    open(d + '/TopRightCell.lean', 'x', encoding='utf-8').write(text)
    return d


def insert_line(text, after_line, new_line):
    lines = text.split('\n')
    return '\n'.join(lines[:after_line] + [new_line] + lines[after_line:])


def main():
    os.mkdir(CTRL)
    records, rows, sigs = read_dev()
    assert len(records) == 5 and len(rows) == 5
    names = [unident(r[0]) for r in records]
    assert names[0].endswith('.singlePass_support_side') and names[1].endswith('.topRight_cell_not_connected_lower_support')
    assert names[2].endswith('._proof_1_1') and names[3].startswith('_private.') and names[4].startswith('_private.')
    b1, b2 = blocks(sigs)
    assert b1 + b2 == sigs
    module_ident = rows[0][1]
    manifest = []

    def note(cid, what, exit_status, label):
        manifest.append('%s\t%s\t%s\t%s' % (cid, what, exit_status, label))

    copy_raw('C1')
    note('C1', 'genuine copy of dev_evidence_1, unchanged', '0', 'PASS lines')

    original = open(DEV + '/' + STREAM, encoding='ascii').read()
    d = copy_raw('C2', skip=STREAM)
    lines = original.split('\n')
    f = lines[1].split(' ')
    assert f[-1][3] == '4'
    f[-1] = f[-1][:3] + '5' + f[-1][4:]
    lines[1] = ' '.join(f)
    open(d + '/' + STREAM, 'x', encoding='ascii').write('\n'.join(lines))
    assert original.count('\n') == '\n'.join(lines).count('\n') and len(original) == len('\n'.join(lines))
    note('C2', 'stream: one hex digit of the text of record 0 changed (4 -> 5: its second byte T becomes U)', '1', 'W5|W1')

    r = [[x[0], list(x[1]), x[2]] for x in records]
    q = ident(['Quot', 'sound'])
    assert r[2][1] == ['1/s:' + hexs('propext'), q]
    r[2][1] = ['1/s:' + hexs('propext'), ident(['sorryAx'])]
    r[2][2] = deps_text(r[2][0], r[2][1])
    write_set('C3', r, rows, sigs)
    note('C3', "stream: record 2's dependency Quot.sound replaced by sorryAx (1/s:" + hexs('sorryAx') +
         '); its text, the transcript and the trailer totals made consistent', '1', 'W3')

    for cid, drop in (('C4a', 0), ('C4b', 1)):
        r = [x for k, x in enumerate(records) if k != drop]
        t = [x for k, x in enumerate(rows) if k != drop]
        write_set(cid, r, t, sigs)
        note(cid, 'record of the target ' + names[drop] + ' removed from stream, transcript and table; indices and '
             'totals consistent', '1', 'W4')

    for cid, comps in (('C5', ['TurmiteLean', 'Highways', 'PlateauLowerRowSeparation', 'extra_public']),
                       ('C6', ['TurmiteLean', 'Parity', 'extra_outside'])):
        nm = ident(comps)
        r = [list(x) for x in records] + [[nm, [], deps_text(nm, [])]]
        t = [list(x) for x in rows] + [['thm', module_ident, nm]]
        write_set(cid, r, t, sigs)
        note(cid, 'a record for ' + '.'.join(comps) + ' added consistently (stream, transcript, table; kind thm, module '
             'TopRightCell, no dependency)', '1', 'W9')

    t = [list(x) for x in rows]
    t[0][1] = ident(['TurmiteLean', 'Highways', 'PlateauTopRightCell', 'FirstContact'])
    write_set('C7', records, t, sigs)
    note('C7', 'table row 0: module changed to TurmiteLean.Highways.PlateauTopRightCell.FirstContact', '1', 'W8')

    t = [list(x) for x in rows]
    t[3][0] = 'opaque'
    write_set('C8', records, t, sigs)
    note('C8', 'table row 3 (a private helper): kind changed to opaque', '1', 'W9')

    t = [list(x) for x in rows]
    t[3], t[4] = t[4], t[3]
    write_set('C9', records, t, sigs)
    note('C9', 'table rows 3 and 4 swapped (their payloads; the index fields stay 3 and 4)', '1', 'W7')

    write_set('C10a', records, rows, b2)
    note('C10a', 'signatures: the first block (topRight_cell_not_connected_lower_support) removed', '1', 'W10')
    write_set('C10b', records, rows, b1)
    note('C10b', 'signatures: the second block (singlePass_support_side) removed', '1', 'W10')
    write_set('C10c', records, rows, b1 + b2 + b2)
    note('C10c', 'signatures: a third block appended (a second copy of the second block)', '1', 'W10')
    write_set('C10d', records, rows, b2 + b1)
    note('C10d', 'signatures: the two blocks in the opposite order', '1', 'W10')

    l1 = b1.split('\n')
    assert l1[1] == '  u % 2 = 1 →'
    l1[1] = '  u % 2 = 3 →'
    write_set('C11a', records, rows, '\n'.join(l1) + b2)
    note('C11a', 'signatures: one byte changed inside the first block (line 2: u % 2 = 1 becomes u % 2 = 3)', '1', 'W11')
    assert b2.endswith('= 1\n')
    write_set('C11b', records, rows, b1 + b2[:-2] + '2\n')
    note('C11b', 'signatures: one byte changed inside the second block (its last line: = 1 becomes = 2)', '1', 'W11')
    copy_raw('C11c')
    os.mkdir(CTRL + '/C11c_driver')
    for f in ('check_outputs.py', 'KernelAudit.lean', 'TheoremStatements.lean', 'verify_plateau_lower_row_separation.sh'):
        shutil.copyfile(DRIVER + '/' + f, CTRL + '/C11c_driver/' + f)
    note('C11c', 'checker run from a scratch copy of the driver folder (C11c_driver) without expected_theorem_statements.txt;'
         ' genuine data', '1', 'W11')

    copy_raw('C12')
    os.mkdir(CTRL + '/C12_src')
    shutil.copyfile(MODULE, CTRL + '/C12_src/TopRightCell.lean')
    open(CTRL + '/C12_src/Extra.lean', 'x', encoding='utf-8').write('-- an extra module file for control C12\n')
    note('C12', 'MODULE_SOURCE_DIR = C12_src holding a copy of TopRightCell.lean and a second file Extra.lean; genuine data',
         '1', 'W8')

    note('C13', 'scan of the genuine module (as module) and the two Lean driver files (as drivers)', '0', 'scan passed')

    mod = open(MODULE, encoding='utf-8').read()
    ml = mod.split('\n')
    assert ml[86].startswith('open TurmiteLean.Parity') and ml[120].startswith('theorem topRight_cell_not_connected')
    assert ml[155].endswith(':= hy.1') and ml[160].startswith('#print axioms') and ml[113].startswith('/-- **Lower-row')
    assert ml[152].startswith('theorem singlePass_support_side')
    for cid, after, line, what in (
            ('C14a', 87, '-- sorry', 'a comment line holding the bare word sorry, after line 87'),
            ('C14b', 156, '  native_decide', 'a tactic line native_decide, after line 156 (in the proof of the second theorem)'),
            ('C14c', 120, 'set_option maxHeartbeats 400000 in', 'a line set_option maxHeartbeats 400000 in, before line 121'),
            ('C14d', 87, 'def extra : Nat := 0', 'a line def extra : Nat := 0, after line 87'),
            ('C14e', 160, 'theorem extra_public : True := True.intro', 'a third public theorem, before line 161'),
            ('C14f', 160, '@[simp] private theorem extra_attr : True := True.intro',
             'a line @[simp] private theorem extra_attr : True := True.intro, before line 161'),
            ('C14g', 114, 'instance: a docstring line that begins with a declaration word.',
             'a docstring line beginning with the word instance, inside the docstring of the first theorem (after line 114)')):
        module_copy(cid, insert_line(mod, after, line))
        note(cid, 'scan of a module copy with ' + what, '0' if cid == 'C14g' else '1',
             'scan passed' if cid == 'C14g' else 'scan: forbidden token')

    note('C15', 'the shell script again with EVIDENCE = dev_evidence_1 (the successful development destination)', '2',
         'refused (exists)')
    note('C16', 'the shell script with EVIDENCE = dev_evidence_1/nested', '2', 'refused (marker)')

    assert mod.count('\ntheorem singlePass_support_side') == 1
    module_copy('C17a', mod.replace('\ntheorem singlePass_support_side', '\nprivate theorem singlePass_support_side'))
    note('C17a', 'scan of a module copy in which singlePass_support_side is private', 'report', 'scan result reported')
    write_set('C17b', records, rows, b1)
    note('C17b', "check of a development copy without singlePass_support_side's signature block", '1', 'W10')
    r = [list(x) for x in records]
    t = [list(x) for x in rows]
    priv = ident(['_private', 'TurmiteLean', 'Highways', 'PlateauLowerRowSeparation', 'TopRightCell', '#0',
                  'TurmiteLean', 'Highways', 'PlateauLowerRowSeparation', 'singlePass_support_side'])
    r[0] = [priv, list(records[0][1]), deps_text(priv, records[0][1])]
    t[0] = ['thm', module_ident, priv]
    write_set('C17c', r, t, b1)
    note('C17c', 'added control: the record of singlePass_support_side renamed to its private shape in stream, transcript '
         'and table (totals consistent) and its signature block removed, as the audit of a module where it is private '
         'would read', '1', 'W4')

    write_set('C18', records, rows, sigs, stream_tag='plateau_top_right_cell')
    note('C18', "added control: the stream header carries the model's tag plateau_top_right_cell", '1', 'W1')
    note('C19', 'added control: the shell script with EVIDENCE empty', '2', 'EVIDENCE must name')

    open(CTRL + '/manifest.txt', 'x', encoding='utf-8').write('\n'.join(manifest) + '\n')
    print('prepared %d controls under %s' % (len(manifest), CTRL))
    return 0


if __name__ == '__main__':
    sys.exit(main())
