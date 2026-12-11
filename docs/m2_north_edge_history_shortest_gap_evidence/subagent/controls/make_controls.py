"""Text processing only: prepare the control copies of Phase 2 (C1 to C19) under
/private/tmp/claude-501/s/287161708042/scratchpad/neh/controls/, and list a directory with sizes and digests.

  python3 -I make_controls.py prepare DEV        DEV: a successful development destination (read, never changed)
  python3 -I make_controls.py listing DIR OUT    write a listing of DIR (names, sizes, sha256; recursive) to OUT

It starts no process and deletes nothing. `prepare` reads the four outputs of DEV, the two module sources of the
repository and the five files of the new driver folder, and writes copies (changed as each control requires) under
controls/, each control in a directory of its own, each file created exclusively: a changed file is written fresh,
never copied first and replaced. The invocations themselves (check_outputs.py, the shell script) are run by separate
shell commands, never by this script.
"""
import hashlib
import os
import shutil
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'
C = A + '/controls'
MODULES = REPO + '/TurmiteLean/Highways/PlateauNorthEdgeHistory'
DRIVER = REPO + '/scripts/plateau_north_edge_history'
TAG = 'plateau_north_edge_history'
STREAM = TAG + '_kernel_identities.txt'
TRANSCRIPT = TAG + '_kernel_axiom_audit.txt'
TABLE = TAG + '_kernel_declarations.txt'
SIGNATURES = TAG + '_theorem_statements.txt'
OUTPUTS = (STREAM, TRANSCRIPT, TABLE, SIGNATURES)
NS = ['TurmiteLean', 'Highways', 'PlateauNorthEdgeHistory']
T1 = 'topRight_cell_even_and_south_history_eq_north_history'
T2 = 'topRight_cell_visit_iff_north_history_odd_of_gap_three'
END_LINE = 'end TurmiteLean.Highways.PlateauNorthEdgeHistory\n'
# The name of the constant that Lean uses for an unfinished proof, built from its bytes.
UNFINISHED = bytes.fromhex('736f7272794178').decode('ascii')
FIRST_RULE10_WORD = bytes.fromhex('736f727279').decode('ascii')


def die(message):
    sys.exit('make_controls.py: ' + message)


# ----------------------------------------------------------------------------------------------- names and streams
def hexs(text):
    return text.encode('utf-8').hex()


def encode(components):
    """components: list of ('s', str) or ('n', str); the identity field of the stream."""
    parts = [str(len(components))]
    for kind, value in components:
        parts.append(('s:' + hexs(value)) if kind == 's' else ('n:' + value))
    return '/'.join(parts)


def decode(field):
    parts = field.split('/')
    out = []
    for part in parts[1:]:
        if part.startswith('s:'):
            out.append(('s', bytes.fromhex(part[2:]).decode('utf-8')))
        else:
            out.append(('n', part[2:]))
    return out


def dotted(components):
    return '.'.join(value for _, value in components)


def read_stream(path):
    lines = open(path, encoding='ascii').read().split('\n')
    assert lines[-1] == ''
    lines = lines[:-1]
    header, trailer = lines[0], lines[-1]
    records = []
    for line in lines[1:-1]:
        fields = line.split(' ')
        d = int(fields[3])
        records.append({'name': fields[2], 'deps': fields[4:4 + d],
                        'text': bytes.fromhex(fields[-1]).decode('utf-8')})
    return header, records, trailer


def write_stream(path, records, tag=TAG):
    out = [f'turmite-lean-kernel-identities 1 {tag} {len(records)}']
    for i, r in enumerate(records):
        out.append(' '.join(['D', str(i), r['name'], str(len(r['deps']))] + r['deps'] + [hexs(r['text'])]))
    out.append(f"end {len(records)} {sum(len(r['deps']) for r in records)} "
               f"{sum(len(r['text'].encode('utf-8')) for r in records)}")
    with open(path, 'x', encoding='ascii') as handle:
        handle.write('\n'.join(out) + '\n')


def read_table(path):
    lines = open(path, encoding='ascii').read().split('\n')
    assert lines[-1] == ''
    lines = lines[:-1]
    rows = []
    for line in lines[1:-1]:
        fields = line.split(' ')
        rows.append({'kind': fields[2], 'module': fields[3], 'name': fields[4]})
    return lines[0], rows, lines[-1]


def write_table(path, rows, tag=TAG):
    out = [f'turmite-lean-kernel-declarations 1 {tag} {len(rows)}']
    for i, r in enumerate(rows):
        out.append(' '.join(['I', str(i), r['kind'], r['module'], r['name']]))
    out.append(f'end {len(rows)}')
    with open(path, 'x', encoding='ascii') as handle:
        handle.write('\n'.join(out) + '\n')


def write_transcript(path, records):
    with open(path, 'xb') as handle:
        handle.write(b''.join(r['text'].encode('utf-8') + b'\n' for r in records))


def text_of(components, dep_names):
    if not dep_names:
        return "'" + dotted(components) + "' does not depend on any axioms"
    return "'" + dotted(components) + "' depends on axioms: [" + ', '.join(dep_names) + ']'


def dep_name(field):
    return dotted(decode(field))


# ----------------------------------------------------------------------------------------------- helpers
def new_dir(name):
    path = C + '/' + name
    os.mkdir(path)
    return path


def copy_outputs(dev, name, skip=()):
    """A new control directory with copies of the outputs of DEV, except the files in skip (written by the caller)."""
    path = new_dir(name)
    for f in OUTPUTS:
        if f not in skip:
            shutil.copyfile(dev + '/' + f, path + '/' + f)
    return path


def write_bytes(path, data):
    with open(path, 'xb') as handle:
        handle.write(data)


def module_text(name):
    return open(MODULES + '/' + name, encoding='utf-8').read()


def insert_before_end(text, line):
    if text.count(END_LINE) != 1 or not text.endswith(END_LINE):
        die('module does not end with its namespace end line')
    return text[:-len(END_LINE)] + line + '\n\n' + END_LINE


def module_pair(name, column_text, gap_text):
    path = new_dir(name)
    write_bytes(path + '/ColumnHistory.lean', column_text.encode('utf-8'))
    write_bytes(path + '/GapThreeCriterion.lean', gap_text.encode('utf-8'))
    return path


def signature_blocks(text):
    lines = text[:-1].split('\n')
    starts = [k for k, line in enumerate(lines) if not line[:1].isspace()]
    blocks = []
    for j, k in enumerate(starts):
        end = starts[j + 1] if j + 1 < len(starts) else len(lines)
        blocks.append('\n'.join(lines[k:end]) + '\n')
    return blocks


def target_index(records, short):
    want = encode([('s', x) for x in NS] + [('s', short)])
    found = [i for i, r in enumerate(records) if r['name'] == want]
    if len(found) != 1:
        die(f'target {short} found {len(found)} times')
    return found[0]


# ----------------------------------------------------------------------------------------------- prepare
def prepare(dev):
    os.mkdir(C)
    header, records, trailer = read_stream(dev + '/' + STREAM)
    t_header, rows, t_end = read_table(dev + '/' + TABLE)
    signatures = open(dev + '/' + SIGNATURES, encoding='utf-8').read()
    blocks = signature_blocks(signatures)
    if len(blocks) != 2 or ''.join(blocks) != signatures:
        die('the development signatures do not split into two blocks')
    column = module_text('ColumnHistory.lean')
    gap = module_text('GapThreeCriterion.lean')
    notes = []

    # C1: the genuine copy.
    copy_outputs(dev, 'C01_genuine')
    notes.append('C01_genuine: an unchanged copy of the four outputs')

    # C2: one hex digit of one record's text changed in the stream (record 0, the second byte of its text).
    path = copy_outputs(dev, 'C02_hex_digit', skip=(STREAM,))
    lines = open(dev + '/' + STREAM, encoding='ascii').read().split('\n')
    fields = lines[1].split(' ')
    old_hex = fields[-1]
    pair = old_hex[2:4]
    new_pair = pair[0] + ('5' if pair[1] != '5' else '6')
    fields[-1] = old_hex[:2] + new_pair + old_hex[4:]
    lines[1] = ' '.join(fields)
    write_bytes(path + '/' + STREAM, '\n'.join(lines).encode('ascii'))
    notes.append(f'C02_hex_digit: record 0, text hex byte 2 changed from {pair} to {new_pair} '
                 f'({bytes.fromhex(pair).decode()!r} to {bytes.fromhex(new_pair).decode()!r}); transcript, totals '
                 'unchanged')

    # C3: one dependency of one record replaced by the identity of the constant for an unfinished proof.
    path = new_dir('C03_unfinished_dependency')
    recs = [dict(r, deps=list(r['deps'])) for r in records]
    i = 0
    propext = encode([('s', 'propext')])
    if propext not in recs[i]['deps']:
        die('record 0 has no propext dependency')
    k = recs[i]['deps'].index(propext)
    recs[i]['deps'][k] = encode([('s', UNFINISHED)])
    recs[i]['text'] = text_of(decode(recs[i]['name']), [dep_name(d) for d in recs[i]['deps']])
    write_stream(path + '/' + STREAM, recs)
    write_transcript(path + '/' + TRANSCRIPT, recs)
    shutil.copyfile(dev + '/' + TABLE, path + '/' + TABLE)
    shutil.copyfile(dev + '/' + SIGNATURES, path + '/' + SIGNATURES)
    notes.append(f'C03_unfinished_dependency: record 0, dependency {k + 1} (propext) replaced by the identity of the '
                 'constant for an unfinished proof; text, transcript and totals rewritten consistently')

    # C4: one target's record removed from stream, transcript and table, consistently (once per target).
    for label, short in (('C04a_remove_target_F1', T1), ('C04b_remove_target_F2', T2)):
        path = new_dir(label)
        j = target_index(records, short)
        recs = [r for n, r in enumerate(records) if n != j]
        rws = [r for n, r in enumerate(rows) if n != j]
        write_stream(path + '/' + STREAM, recs)
        write_transcript(path + '/' + TRANSCRIPT, recs)
        write_table(path + '/' + TABLE, rws)
        shutil.copyfile(dev + '/' + SIGNATURES, path + '/' + SIGNATURES)
        notes.append(f'{label}: record {j} ({short}) removed from the stream, the transcript and the table; indices '
                     'and totals rewritten')

    # C5, C6: a record added consistently for a third public name, and for a name outside the namespace.
    for label, components in (
            ('C05_third_public', [('s', x) for x in NS] + [('s', 'extra_public')]),
            ('C06_outside_namespace', [('s', 'TurmiteLean'), ('s', 'Parity'), ('s', 'extra_outside')])):
        path = new_dir(label)
        recs = [dict(r) for r in records]
        rws = [dict(r) for r in rows]
        recs.append({'name': encode(components), 'deps': [propext], 'text': text_of(components, ['propext'])})
        rws.append({'kind': 'thm', 'module': encode([('s', x) for x in NS] + [('s', 'ColumnHistory')]),
                    'name': encode(components)})
        write_stream(path + '/' + STREAM, recs)
        write_transcript(path + '/' + TRANSCRIPT, recs)
        write_table(path + '/' + TABLE, rws)
        shutil.copyfile(dev + '/' + SIGNATURES, path + '/' + SIGNATURES)
        notes.append(f'{label}: a record {dotted(components)} (kind thm, module ColumnHistory, dependency propext) '
                     'appended to the stream, the transcript and the table; totals rewritten')

    # C7: one table row's module changed to the model's NextLapSharing; C8: one row's kind changed to opaque;
    # C9: two table rows swapped.
    path = copy_outputs(dev, 'C07_table_module', skip=(TABLE,))
    rws = [dict(r) for r in rows]
    rws[0]['module'] = encode([('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauAllGapSharing'),
                               ('s', 'NextLapSharing')])
    write_table(path + '/' + TABLE, rws)
    notes.append('C07_table_module: row 0 module set to TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing')
    path = copy_outputs(dev, 'C08_table_kind_opaque', skip=(TABLE,))
    rws = [dict(r) for r in rows]
    priv = next(n for n, r in enumerate(records) if dep_name(r['name']).startswith('_private.'))
    rws[priv]['kind'] = 'opaque'
    write_table(path + '/' + TABLE, rws)
    notes.append(f'C08_table_kind_opaque: row {priv} (the first private record) kind set to opaque')
    path = copy_outputs(dev, 'C09_table_rows_swapped', skip=(TABLE,))
    lines = open(dev + '/' + TABLE, encoding='ascii').read().split('\n')
    lines[1], lines[2] = lines[2], lines[1]
    write_bytes(path + '/' + TABLE, '\n'.join(lines).encode('ascii'))
    notes.append('C09_table_rows_swapped: the table lines of rows 0 and 1 exchanged, each with its own index field')

    # C10: the signatures file with one block removed (each), with a third block appended, with the blocks swapped.
    for label, new_signatures, what in (
            ('C10a_sig_block1_removed', blocks[1], 'block 1 removed'),
            ('C10b_sig_block2_removed', blocks[0], 'block 2 removed'),
            ('C10c_sig_third_block', blocks[0] + blocks[1] + blocks[0], 'block 1 appended again as a third block'),
            ('C10d_sig_blocks_swapped', blocks[1] + blocks[0], 'the two blocks in the opposite order')):
        path = copy_outputs(dev, label, skip=(SIGNATURES,))
        write_bytes(path + '/' + SIGNATURES, new_signatures.encode('utf-8'))
        notes.append(f'{label}: signatures file with {what}')

    # C11: one byte changed inside each block (each), and the expected file missing beside a copied checker.
    for label, which in (('C11a_sig_byte_block1', 0), ('C11b_sig_byte_block2', 1)):
        path = copy_outputs(dev, label, skip=(SIGNATURES,))
        changed = list(blocks)
        old = changed[which]
        if 'u % 2 = 1' not in old:
            die('no u % 2 = 1 in a block')
        changed[which] = old.replace('u % 2 = 1', 'u % 2 = 0', 1)
        write_bytes(path + '/' + SIGNATURES, ''.join(changed).encode('utf-8'))
        notes.append(f'{label}: in block {which + 1}, the first "u % 2 = 1" became "u % 2 = 0" (one byte)')
    copy_outputs(dev, 'C11c_outputs')
    path = new_dir('C11c_driver_copy_without_expected')
    for f in ('KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py',
              'verify_plateau_north_edge_history.sh'):
        shutil.copyfile(DRIVER + '/' + f, path + '/' + f)
    notes.append('C11c: genuine outputs (C11c_outputs) checked by a copy of the driver folder without '
                 'expected_theorem_statements.txt (C11c_driver_copy_without_expected)')

    # C12: module source directories: a third file Extra.lean; one module only (each).
    copy_outputs(dev, 'C12_outputs')
    path = module_pair('C12a_modules_with_extra', column, gap)
    write_bytes(path + '/Extra.lean', b'-- a third module file of the control C12a; it declares nothing\n')
    path = new_dir('C12b_modules_column_only')
    write_bytes(path + '/ColumnHistory.lean', column.encode('utf-8'))
    path = new_dir('C12c_modules_gap_only')
    write_bytes(path + '/GapThreeCriterion.lean', gap.encode('utf-8'))
    notes.append('C12: genuine outputs (C12_outputs) against C12a (both modules and Extra.lean), C12b (ColumnHistory '
                 'only), C12c (GapThreeCriterion only)')

    # C14: scan controls on module copies.
    inserted = [
        ('C14a_comment_word', insert_before_end(column, '-- ' + FIRST_RULE10_WORD), 'a comment holding the first '
         'word of rule 10'),
        ('C14b_native_decide', insert_before_end(column, '  native_decide'), 'a tactic line native_decide'),
        ('C14c_set_option', insert_before_end(column, 'set_option maxHeartbeats 400000 in'),
         'a line set_option maxHeartbeats 400000 in'),
        ('C14d_def', insert_before_end(column, 'def extra : Nat := 0'), 'a line def extra : Nat := 0'),
        ('C14e_third_public', insert_before_end(column, 'theorem extra_public : True := True.intro'),
         'a third public theorem extra_public'),
        ('C14f_attribute', insert_before_end(column, '@[simp] private theorem extra_attr : True := True.intro'),
         'an attributed private theorem'),
    ]
    for label, text, what in inserted:
        module_pair(label, text, gap)
        notes.append(f'{label}: ColumnHistory.lean copy with {what}; GapThreeCriterion.lean unchanged')
    anchor = ('/-- **The prescribed top-right cell has an even symbol at the return `u`, and the history labels of its '
              'south side\n')
    if column.count(anchor) != 1:
        die('docstring anchor not found once')
    doc_line = 'instance of a docstring line: the scan blanks docstrings before it looks for declaration words.\n'
    module_pair('C14g_docstring_instance', column.replace(anchor, anchor + doc_line), gap)
    notes.append('C14g_docstring_instance: ColumnHistory.lean copy with one docstring line, inside the docstring of '
                 'the public theorem, that begins with the word instance')
    module_pair('C14h_gap_third_public', column, insert_before_end(gap, 'theorem extra_public : True := True.intro'))
    notes.append('C14h_gap_third_public: GapThreeCriterion.lean copy with a third public theorem extra_public; '
                 'ColumnHistory.lean unchanged')

    # C17: one target only public: scan (target made private), signatures (block absent, original inventory),
    # inventory (target record renamed to a private name of the same module, signatures unchanged).
    head1 = '\ntheorem ' + T1 + ' '
    head2 = '\ntheorem ' + T2 + ' '
    if column.count(head1) != 1 or gap.count(head2) != 1:
        die('public theorem heads not found once')
    module_pair('C17a_scan_F1_private', column.replace(head1, '\nprivate theorem ' + T1 + ' '), gap)
    module_pair('C17b_scan_F2_private', column, gap.replace(head2, '\nprivate theorem ' + T2 + ' '))
    notes.append('C17a/C17b: the public theorem of F1 (resp. F2) made private in a module copy')
    for label, keep in (('C17c_sig_F1_absent', blocks[1]), ('C17d_sig_F2_absent', blocks[0])):
        path = copy_outputs(dev, label, skip=(SIGNATURES,))
        write_bytes(path + '/' + SIGNATURES, keep.encode('utf-8'))
        notes.append(f'{label}: original stream, transcript and table; the signatures file without that block')
    for label, short, module in (('C17e_inventory_F1_private', T1, 'ColumnHistory'),
                                 ('C17f_inventory_F2_private', T2, 'GapThreeCriterion')):
        path = new_dir(label)
        j = target_index(records, short)
        recs = [dict(r) for r in records]
        rws = [dict(r) for r in rows]
        private = ([('s', '_private')] + [('s', x) for x in NS] + [('s', module), ('n', '0')]
                   + [('s', x) for x in NS] + [('s', short)])
        if rws[j]['module'] != encode([('s', x) for x in NS] + [('s', module)]):
            die(f'{label}: the target row does not carry the module {module}')
        recs[j] = {'name': encode(private), 'deps': list(records[j]['deps']),
                   'text': text_of(private, [dep_name(d) for d in records[j]['deps']])}
        rws[j] = {'kind': rows[j]['kind'], 'module': rows[j]['module'], 'name': encode(private)}
        write_stream(path + '/' + STREAM, recs)
        write_transcript(path + '/' + TRANSCRIPT, recs)
        write_table(path + '/' + TABLE, rws)
        shutil.copyfile(dev + '/' + SIGNATURES, path + '/' + SIGNATURES)
        notes.append(f'{label}: CONSTRUCTED copy (not regenerated by Lean): record {j} renamed to {dotted(private)}, '
                     'same kind, module and dependencies; text, transcript and totals rewritten; signatures '
                     'unchanged')

    # C18: a public theorem with the OTHER module's target short name added to ColumnHistory.lean.
    module_pair('C18_scan_other_target_name',
                insert_before_end(column, 'theorem ' + T2 + ' : True := True.intro'), gap)
    notes.append('C18_scan_other_target_name: ColumnHistory.lean copy with theorem ' + T2 + ' : True := True.intro')

    # C19 (added): the stream and the table carry the model's tag.
    path = new_dir('C19_model_tag')
    write_stream(path + '/' + STREAM, records, tag='plateau_all_gap_sharing')
    write_transcript(path + '/' + TRANSCRIPT, records)
    write_table(path + '/' + TABLE, rows, tag='plateau_all_gap_sharing')
    shutil.copyfile(dev + '/' + SIGNATURES, path + '/' + SIGNATURES)
    notes.append('C19_model_tag (added): stream and table rewritten with the tag plateau_all_gap_sharing of the model')

    # sanity: rewriting the genuine data with this script's writers reproduces the development outputs byte for byte
    path = new_dir('Z_rewrite_identity')
    write_stream(path + '/' + STREAM, records)
    write_transcript(path + '/' + TRANSCRIPT, records)
    write_table(path + '/' + TABLE, rows)
    same = all(open(path + '/' + f, 'rb').read() == open(dev + '/' + f, 'rb').read()
               for f in (STREAM, TRANSCRIPT, TABLE))
    notes.append(f'Z_rewrite_identity: the writers of this script reproduce the development stream, transcript and '
                 f'table byte for byte: {same}')
    if not same:
        die('the writers of this script do not reproduce the development outputs')
    with open(C + '/prepared.txt', 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(notes) + '\n')
    print('\n'.join(notes))


def listing(directory, out):
    entries = []
    for root, dirs, files in os.walk(directory):
        dirs.sort()
        for f in sorted(files):
            p = os.path.join(root, f)
            data = open(p, 'rb').read()
            entries.append(f'{os.path.relpath(p, directory)} {len(data)} {hashlib.sha256(data).hexdigest()}')
        for d in dirs:
            entries.append(os.path.relpath(os.path.join(root, d), directory) + '/ (directory)')
    with open(out, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(entries) + '\n')
    print(f'{len(entries)} entries listed into {out}')


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == 'prepare':
        prepare(sys.argv[2])
    elif len(sys.argv) == 4 and sys.argv[1] == 'listing':
        listing(sys.argv[2], sys.argv[3])
    else:
        die('usage: prepare DEV | listing DIR OUT')
