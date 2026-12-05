"""Phase 2, step 4: prepare the control inputs under /private/tmp/claude-501/s/287161708042/scratchpad/trf/controls.

Text processing only: it reads the final development destination (dev_evidence_1, never modified), the frozen module
and the new driver files, and writes modified COPIES under controls/ (every directory and file created once). It runs
no checker and starts no process; the controls themselves are run one invocation each from the shell.
"""
import os

T = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/'
DEV = T + 'dev_evidence_1/'
C = T + 'controls/'
MODULE = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean'
DRIVER = '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_top_right_cell/'
P = 'plateau_top_right_cell_'
FILES = ['toolchain.txt', P + 'kernel_identities.txt', P + 'kernel_axiom_audit.txt', P + 'kernel_declarations.txt',
         P + 'theorem_statements.txt']
NOTES = []


def read(path):
    with open(path, 'rb') as handle:
        return handle.read()


def write(path, data):
    with open(path, 'xb') as handle:
        handle.write(data)


def hexs(text):
    return text.encode('utf-8').hex()


def ident(*components):
    return '/'.join([str(len(components))] + ['s:' + hexs(c) for c in components])


def unhex(field):
    return bytes.fromhex(field).decode('utf-8')


GENUINE = {name: read(DEV + name) for name in FILES}


def parse():
    s = GENUINE[P + 'kernel_identities.txt'].decode('ascii').split('\n')[:-1]
    t = GENUINE[P + 'kernel_declarations.txt'].decode('ascii').split('\n')[:-1]
    a = GENUINE[P + 'kernel_axiom_audit.txt'].decode('utf-8').split('\n')[:-1]
    records = [line.split(' ') for line in s[1:-1]]
    rows = [line.split(' ') for line in t[1:-1]]
    return records, rows, a


def assemble(records, rows, transcript):
    """Renumber and rebuild the three files consistently (headers, indices, totals)."""
    out_s = ['turmite-lean-kernel-identities 1 plateau_top_right_cell %d' % len(records)]
    dep_total = text_total = 0
    for i, f in enumerate(records):
        f = list(f)
        f[1] = str(i)
        d = int(f[3])
        dep_total += d
        text_total += len(bytes.fromhex(f[-1]))
        out_s.append(' '.join(f))
    out_s.append('end %d %d %d' % (len(records), dep_total, text_total))
    out_t = ['turmite-lean-kernel-declarations 1 plateau_top_right_cell %d' % len(rows)]
    for i, g in enumerate(rows):
        g = list(g)
        g[1] = str(i)
        out_t.append(' '.join(g))
    out_t.append('end %d' % len(rows))
    return {P + 'kernel_identities.txt': ('\n'.join(out_s) + '\n').encode('ascii'),
            P + 'kernel_declarations.txt': ('\n'.join(out_t) + '\n').encode('ascii'),
            P + 'kernel_axiom_audit.txt': ''.join(x + '\n' for x in transcript).encode('utf-8')}


def evidence_copy(name, changes, note):
    """A control directory holding the five outputs, with the given files replaced."""
    os.mkdir(C + name)
    for f in FILES:
        write(C + name + '/' + f, changes.get(f, GENUINE[f]))
    NOTES.append('%s: %s (files changed: %s)' % (name, note, ', '.join(sorted(changes)) or 'none'))


def main():
    os.mkdir(C)
    records, rows, transcript = parse()
    assert len(records) == len(rows) == len(transcript) == 24
    # Sanity of the genuine files: assemble() reproduces them byte for byte.
    again = assemble(records, rows, transcript)
    for f, data in again.items():
        assert data == GENUINE[f], f
    target = ident('TurmiteLean', 'Highways', 'PlateauTopRightCell', 'topRight_cell_ne_first_contact')
    assert records[0][2] == target and unhex(records[0][-1]).startswith("'TurmiteLean.Highways.PlateauTopRightCell.top")
    propext, sorry_ax = ident('propext'), ident('sorryAx')
    deps0 = records[0][4:4 + int(records[0][3])]
    assert propext in deps0 and len(deps0) == 3

    # C1: the genuine copy.
    evidence_copy('C1', {}, 'genuine copy of dev_evidence_1')

    # C2: one hex digit of record 0's text changed (27 -> 37: the opening quote becomes the digit 7).
    s = GENUINE[P + 'kernel_identities.txt'].decode('ascii').split('\n')
    f0 = s[1].split(' ')
    assert f0[-1].startswith('27')
    f0[-1] = '3' + f0[-1][1:]
    s[1] = ' '.join(f0)
    evidence_copy('C2', {P + 'kernel_identities.txt': '\n'.join(s).encode('ascii')},
                  "stream: first hex digit of record 0's text changed from 2 to 3 (byte 0x27 -> 0x37)")

    # C3: record 0's dependency propext replaced by sorryAx, text and transcript changed alike (same length).
    r3 = [list(f) for f in records]
    k = r3[0].index(propext)
    r3[0][k] = sorry_ax
    text0 = unhex(r3[0][-1])
    assert text0.count('propext') == 1
    r3[0][-1] = hexs(text0.replace('propext', 'sorryAx'))
    t3 = list(transcript)
    t3[0] = t3[0].replace('propext', 'sorryAx')
    evidence_copy('C3', assemble(r3, rows, t3),
                  'record 0: dependency 1/s:hex(propext) replaced by 1/s:hex(sorryAx), text and transcript line '
                  'changed propext -> sorryAx (same byte length), totals recomputed')

    # C4: the target's record removed from the stream, the transcript and the table together.
    evidence_copy('C4', assemble(records[1:], rows[1:], transcript[1:]),
                  "target's record 0 removed from stream, table and transcript; indices, N and totals recomputed")

    # C5 / C6: a record added consistently for a second public name / a name outside the namespace.
    module0 = rows[0][3]
    for name, components in (('C5', ('TurmiteLean', 'Highways', 'PlateauTopRightCell', 'extra_public')),
                             ('C6', ('TurmiteLean', 'Parity', 'extra_outside'))):
        text = "'" + '.'.join(components) + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        assert transcript[0].endswith("' depends on axioms: [propext, Classical.choice, Quot.sound]")
        rec = ['D', '24', ident(*components), '3'] + deps0 + [hexs(text)]
        row = ['I', '24', 'thm', module0, ident(*components)]
        evidence_copy(name, assemble(records + [rec], rows + [row], transcript + [text]),
                      'record 24 added for %s (kind thm, module of row 0, the three foundations), consistently in '
                      'stream, table and transcript' % '.'.join(components))

    # C7: one table row's module changed.
    r7 = [list(g) for g in rows]
    r7[1][3] = ident('TurmiteLean', 'Highways', 'PlateauSlideFailure', 'SlideFailure')
    evidence_copy('C7', {P + 'kernel_declarations.txt': assemble(records, r7, transcript)[P + 'kernel_declarations.txt']},
                  'table row 1: module changed to TurmiteLean.Highways.PlateauSlideFailure.SlideFailure')

    # C8: one table row's kind changed to opaque (row 1, a private helper).
    r8 = [list(g) for g in rows]
    assert r8[1][2] == 'thm'
    r8[1][2] = 'opaque'
    evidence_copy('C8', {P + 'kernel_declarations.txt': assemble(records, r8, transcript)[P + 'kernel_declarations.txt']},
                  'table row 1 (a private helper): kind thm -> opaque')

    # C9: two table rows swapped (whole lines, indices included).
    t9 = GENUINE[P + 'kernel_declarations.txt'].decode('ascii').split('\n')
    t9[2], t9[3] = t9[3], t9[2]
    evidence_copy('C9', {P + 'kernel_declarations.txt': '\n'.join(t9).encode('ascii')},
                  'table: the lines of rows 1 and 2 swapped')

    # C10a / C10b: the signatures file emptied of its block / with a second block appended.
    sig = GENUINE[P + 'theorem_statements.txt']
    evidence_copy('C10a', {P + 'theorem_statements.txt': b''}, 'signatures file emptied (0 bytes)')
    evidence_copy('C10b', {P + 'theorem_statements.txt': sig + sig}, 'signatures file: its block appended a second time')

    # C11a: one byte changed inside the block (line 2, "  u % 2 = 1" -> "  w % 2 = 1").
    marker = b'\n  u % 2 = 1'
    assert sig.count(marker) == 1
    at = sig.index(marker) + 3
    assert sig[at:at + 1] == b'u'
    evidence_copy('C11a', {P + 'theorem_statements.txt': sig[:at] + b'w' + sig[at + 1:]},
                  'signatures file: byte %d (u of line 2) changed to w' % at)

    # C11b: the genuine copy, checked by a scratch copy of the driver folder without the expected file.
    evidence_copy('C11b', {}, 'genuine copy (checked by controls/C11b_driver/check_outputs.py)')
    os.mkdir(C + 'C11b_driver')
    for f in ['KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'verify_plateau_top_right_cell.sh']:
        write(C + 'C11b_driver/' + f, read(DRIVER + f))
    NOTES.append('C11b_driver: copy of the four program files of the new driver folder, expected_theorem_statements.txt '
                 'left out')

    # C12: the genuine copy, with a module source directory holding FirstContact.lean and Extra.lean.
    evidence_copy('C12', {}, 'genuine copy (MODULE_SOURCE_DIR = controls/C12_src)')
    os.mkdir(C + 'C12_src')
    write(C + 'C12_src/FirstContact.lean', read(MODULE))
    write(C + 'C12_src/Extra.lean', b'-- an extra module file for control C12 (never compiled)\n')
    NOTES.append('C12_src: FirstContact.lean (copy of the module) and Extra.lean')

    # C14: scratch copies of the module, each with one inserted line (lines numbered as in the module).
    module_text = read(MODULE).decode('utf-8')
    lines = module_text.split('\n')
    assert lines[71] == 'open TurmiteLean.Parity PlateauSeparation PlateauFirstContact'
    assert lines[80] == '    exact Nat.le_refl _'
    assert lines[281] == '#print axioms topRight_cell_ne_first_contact'
    assert lines[257].startswith('/-- **The top-right footprint cell differs from every first-contact cell.**')
    inserts = [
        ('C14_1', 72, '-- sorry', 'a comment holding the bare word sorry, after line 72'),
        ('C14_2', 81, '    native_decide', 'a tactic line native_decide, after line 81'),
        ('C14_3', 73, 'set_option maxHeartbeats 400000 in', 'a line set_option maxHeartbeats 400000 in, after line 73'),
        ('C14_4', 72, 'def extra : Nat := 0', 'a line def extra : Nat := 0, after line 72'),
        ('C14_5', 280, 'theorem extra_public : True := True.intro', 'a second public theorem, after line 280'),
        ('C14_6', 280, '@[simp] private theorem extra_attr : True := True.intro',
         'an attributed private theorem, after line 280'),
        ('C14_7', 258, 'instance words inside a docstring are not declarations.',
         'a docstring line beginning with the word instance, after line 258 (inside the docstring of the public '
         'theorem)'),
    ]
    for name, after, line, note in inserts:
        os.mkdir(C + name)
        new_lines = lines[:after] + [line] + lines[after:]
        write(C + name + '/FirstContact.lean', '\n'.join(new_lines).encode('utf-8'))
        NOTES.append('%s: copy of the module with %s' % (name, note))

    # C17: a duplicate of record 0 appended (W2); C18: record 1's text claims no dependency (W6);
    # C19: row 1's kind def (reported, not a failure); C20: an auxiliary row's kind def (W9); C22: wrong trailer.
    evidence_copy('C17', assemble(records + [list(records[0])], rows + [list(rows[0])], transcript + [transcript[0]]),
                  'record 0 duplicated as record 24, consistently in stream, table and transcript')
    r18 = [list(f) for f in records]
    name1 = transcript[1][1:transcript[1].index("'", 1)]
    text18 = "'" + name1 + "' does not depend on any axioms"
    r18[1][-1] = hexs(text18)
    t18 = list(transcript)
    t18[1] = text18
    evidence_copy('C18', assemble(r18, rows, t18),
                  "record 1: text set to the no-dependency status while its 3 dependency fields stay; transcript and "
                  "totals made consistent")
    r19 = [list(g) for g in rows]
    r19[1][2] = 'def'
    evidence_copy('C19', {P + 'kernel_declarations.txt': assemble(records, r19, transcript)[P + 'kernel_declarations.txt']},
                  'table row 1 (a private helper): kind thm -> def')
    r20 = [list(g) for g in rows]
    assert unhex(records[4][-1]).split("'")[1].endswith('._proof_1_1')
    r20[4][2] = 'def'
    evidence_copy('C20', {P + 'kernel_declarations.txt': assemble(records, r20, transcript)[P + 'kernel_declarations.txt']},
                  'table row 4 (a generated auxiliary): kind thm -> def')
    s22 = GENUINE[P + 'kernel_identities.txt'].decode('ascii').split('\n')
    end = s22[-2].split(' ')
    end[3] = str(int(end[3]) + 1)
    s22[-2] = ' '.join(end)
    evidence_copy('C22', {P + 'kernel_identities.txt': '\n'.join(s22).encode('ascii')},
                  'stream trailer: text total increased by one')

    # C21: a copy of the new TheoremStatements.lean with a comment holding the word axiom (given as a driver).
    os.mkdir(C + 'C21')
    ts = read(DRIVER + 'TheoremStatements.lean').decode('utf-8').split('\n')
    ts = ts[:1] + ['-- the word axiom in a comment'] + ts[1:]
    write(C + 'C21/TheoremStatements.lean', '\n'.join(ts).encode('utf-8'))
    NOTES.append('C21: copy of the new TheoremStatements.lean with the line "-- the word axiom in a comment" after line 1')

    write(C + 'preparation.txt', ('\n'.join(NOTES) + '\n').encode('utf-8'))
    print('\n'.join(NOTES))


main()
