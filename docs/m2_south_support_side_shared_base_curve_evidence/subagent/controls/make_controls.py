"""Text processing only (Phase 2 subagent scratch): prepare the inputs of the controls C1 to C22 under
/private/tmp/claude-501/s/287161708042/scratchpad/ssc/controls/ from COPIES of the outputs of the successful development
run (dev_evidence_1, never modified) and of the module sources. It reads files, writes only under the controls folder
(created here, exclusively), prints what it made, and starts no process."""
import hashlib
import os

SSC = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc/'
DEV = SSC + 'dev_evidence_1/'
OUT = SSC + 'controls/'
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
MODDIR = REPO + 'TurmiteLean/Highways/PlateauSouthSupportSide/'
DRIVER = REPO + 'scripts/plateau_south_support_side/'
TAG = 'plateau_south_support_side'
STREAM = TAG + '_kernel_identities.txt'
TRANSCRIPT = TAG + '_kernel_axiom_audit.txt'
TABLE = TAG + '_kernel_declarations.txt'
SIGNATURES = TAG + '_theorem_statements.txt'
NS = 'TurmiteLean.Highways.PlateauSouthSupportSide'
T1 = NS + '.topRight_cell_south_support_side'
T2 = NS + '.topRight_cell_shared_base_curve'


def read(path):
    with open(path, 'rb') as handle:
        return handle.read()


def write(path, data):
    with open(path, 'xb') as handle:
        handle.write(data)


def hexs(s):
    return s.encode('utf-8').hex()


def ident(dotted_name):
    """The stream encoding of a name whose components are all strings (no private or numeric component)."""
    parts = dotted_name.split('.')
    return '/'.join([str(len(parts))] + ['s:' + hexs(p) for p in parts])


def decode(identity):
    out = []
    for part in identity.split('/')[1:]:
        out.append(bytes.fromhex(part[2:]).decode('utf-8') if part.startswith('s:') else part[2:])
    return '.'.join(out)


def parse(directory):
    stream = read(directory + STREAM).decode('ascii').split('\n')[:-1]
    records = []
    for line in stream[1:-1]:
        f = line.split(' ')
        d = int(f[3])
        records.append({'name': f[2], 'deps': f[4:4 + d], 'text': bytes.fromhex(f[-1]).decode('utf-8')})
    table = read(directory + TABLE).decode('ascii').split('\n')[:-1]
    rows = [dict(zip(('kind', 'module', 'name'), line.split(' ')[2:])) for line in table[1:-1]]
    return records, rows, read(directory + SIGNATURES)


def render(records, rows, dep_total_delta=0):
    lines = ['turmite-lean-kernel-identities 1 %s %d' % (TAG, len(records))]
    for i, r in enumerate(records):
        lines.append(' '.join(['D', str(i), r['name'], str(len(r['deps']))] + r['deps'] + [hexs(r['text'])]))
    lines.append('end %d %d %d' % (len(records), sum(len(r['deps']) for r in records) + dep_total_delta,
                                   sum(len(r['text'].encode('utf-8')) for r in records)))
    stream = ('\n'.join(lines) + '\n').encode('ascii')
    transcript = ''.join(r['text'] + '\n' for r in records).encode('utf-8')
    tlines = ['turmite-lean-kernel-declarations 1 %s %d' % (TAG, len(rows))]
    tlines += [' '.join(['I', str(i), row['kind'], row['module'], row['name']]) for i, row in enumerate(rows)]
    tlines.append('end %d' % len(rows))
    table = ('\n'.join(tlines) + '\n').encode('ascii')
    return stream, transcript, table


def text_of(display_name, dep_names):
    if not dep_names:
        return "'" + display_name + "' does not depend on any axioms"
    return "'" + display_name + "' depends on axioms: [" + ', '.join(dep_names) + ']'


def control(name, stream, transcript, table, signatures, note):
    d = OUT + name + '/'
    os.mkdir(d)
    write(d + STREAM, stream)
    write(d + TRANSCRIPT, transcript)
    write(d + TABLE, table)
    write(d + SIGNATURES, signatures)
    made.append((name, note))


def blocks(signatures):
    lines = signatures.decode('utf-8')[:-1].split('\n')
    starts = [k for k, line in enumerate(lines) if not line[:1].isspace()]
    return [lines[a:b] for a, b in zip(starts, starts[1:] + [len(lines)])]


def join_blocks(parts):
    return ('\n'.join(line for part in parts for line in part) + '\n').encode('utf-8')


made = []
os.mkdir(OUT)
G = {k: read(DEV + k) for k in (STREAM, TRANSCRIPT, TABLE, SIGNATURES)}
records, rows, sig = parse(DEV)
# Self-check: the writer reproduces the genuine bytes exactly, so every control differs only where it is changed.
assert render(records, rows) == (G[STREAM], G[TRANSCRIPT], G[TABLE])
names = [decode(r['name']) for r in records]
i1, i2 = names.index(T1), names.index(T2)
privates = [k for k, n in enumerate(names) if n.startswith('_private.')]
south_module = next(row['module'] for k, row in enumerate(rows) if decode(row['module']).endswith('.SouthSide'))
blk = blocks(sig)
assert len(blk) == 2 and blk[0][0].startswith(T1) and blk[1][0].startswith(T2)

# C1: the genuine copy.
control('C01_genuine', G[STREAM], G[TRANSCRIPT], G[TABLE], G[SIGNATURES], 'genuine copy of the four outputs')

# C2: one hex digit of the text of record 0 changed in the stream only (the T of TurmiteLean becomes U).
line0 = G[STREAM].decode('ascii').split('\n')[1]
text_hex = line0.split(' ')[-1]
assert text_hex.startswith('2754')
changed = ' '.join(line0.split(' ')[:-1] + ['2755' + text_hex[4:]])
c2 = G[STREAM].decode('ascii').replace(line0, changed, 1).encode('ascii')
control('C02_hex_digit', c2, G[TRANSCRIPT], G[TABLE], G[SIGNATURES],
        'stream only: one hex digit of the text of record 0 (2754 -> 2755)')

# C3: one dependency of record 0 replaced by the identity of sorryAx; the text and the transcript made consistent.
r3 = [dict(r) for r in records]
prop = ident('propext')
assert prop in r3[0]['deps']
r3[0]['deps'] = [ident('sorryAx') if x == prop else x for x in r3[0]['deps']]
assert r3[0]['text'].count('[propext,') == 1
r3[0]['text'] = r3[0]['text'].replace('[propext,', '[sorryAx,')
s3, t3, tb3 = render(r3, rows)
control('C03_sorryAx_dependency', s3, t3, tb3, G[SIGNATURES],
        'record 0: dependency propext replaced by sorryAx (identity 1/s:' + hexs('sorryAx') + '); text, transcript '
        'and totals consistent')

# C4: one target record removed from the stream, the transcript and the table together (once for each target).
for tag, index in (('C04a_remove_target_south', i1), ('C04b_remove_target_shared', i2)):
    r4 = [r for k, r in enumerate(records) if k != index]
    w4 = [w for k, w in enumerate(rows) if k != index]
    s4, t4, tb4 = render(r4, w4)
    control(tag, s4, t4, tb4, G[SIGNATURES], 'record %d (%s) removed from all three files, consistently' % (
        index, names[index]))

# C5 and C6: a record added consistently for a third public name and for a name outside the namespace.
for tag, extra in (('C05_extra_public', NS + '.extra_public'), ('C06_extra_outside', 'TurmiteLean.Parity.extra_outside')):
    r5 = records + [{'name': ident(extra), 'deps': [], 'text': text_of(extra, [])}]
    w5 = rows + [{'kind': 'thm', 'module': south_module, 'name': ident(extra)}]
    s5, t5, tb5 = render(r5, w5)
    control(tag, s5, t5, tb5, G[SIGNATURES], 'record %d added for %s (kind thm, module SouthSide, no dependency), '
            'consistently in all three files' % (len(records), extra))

# C7: one table row's module changed to the model's module.
w7 = [dict(w) for w in rows]
w7[0]['module'] = ident('TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell')
s7, t7, tb7 = render(records, w7)
assert s7 == G[STREAM] and t7 == G[TRANSCRIPT]
control('C07_row_module', G[STREAM], G[TRANSCRIPT], tb7, G[SIGNATURES],
        'table row 0: module TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell')

# C8: one table row's kind changed to opaque (a private helper's row).
w8 = [dict(w) for w in rows]
w8[privates[0]]['kind'] = 'opaque'
_, _, tb8 = render(records, w8)
control('C08_row_kind_opaque', G[STREAM], G[TRANSCRIPT], tb8, G[SIGNATURES],
        'table row %d (%s): kind opaque' % (privates[0], names[privates[0]]))

# C9: the table's rows 0 and 1 swapped (whole lines, indices included).
tl = G[TABLE].decode('ascii').split('\n')
tl[1], tl[2] = tl[2], tl[1]
control('C09_rows_swapped', G[STREAM], G[TRANSCRIPT], '\n'.join(tl).encode('ascii'), G[SIGNATURES],
        'table: the lines of rows 0 and 1 swapped')

# C10: the signatures with one block removed (each), a third block appended, the two blocks in the opposite order.
control('C10a_no_block_south', G[STREAM], G[TRANSCRIPT], G[TABLE], join_blocks([blk[1]]),
        'signatures: block 1 (' + T1 + ') removed')
control('C10b_no_block_shared', G[STREAM], G[TRANSCRIPT], G[TABLE], join_blocks([blk[0]]),
        'signatures: block 2 (' + T2 + ') removed')
control('C10c_third_block', G[STREAM], G[TRANSCRIPT], G[TABLE], join_blocks([blk[0], blk[1], blk[0]]),
        'signatures: a third block (a copy of block 1) appended')
control('C10d_blocks_swapped', G[STREAM], G[TRANSCRIPT], G[TABLE], join_blocks([blk[1], blk[0]]),
        'signatures: the two blocks in the opposite order')

# C11: one byte changed inside block 1 and inside block 2 (the 1 of 'u % 2 = 1' becomes 3 in each block's line 2).
for tag, which in (('C11a_byte_block1', 0), ('C11b_byte_block2', 1)):
    parts = [list(b) for b in blk]
    assert parts[which][1] == '  u % 2 = 1 →'
    parts[which][1] = '  u % 2 = 3 →'
    control(tag, G[STREAM], G[TRANSCRIPT], G[TABLE], join_blocks(parts),
            'signatures: one byte changed in block %d (u %% 2 = 1 -> u %% 2 = 3 on its line 2)' % (which + 1))

# C11c: a scratch copy of the driver folder without expected_theorem_statements.txt (the checker is run from it).
os.mkdir(OUT + 'C11c_driver_copy_no_expected')
for f in ('KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'verify_plateau_south_support_side.sh'):
    write(OUT + 'C11c_driver_copy_no_expected/' + f, read(DRIVER + f))
made.append(('C11c_driver_copy_no_expected', 'copy of the four program files of the driver folder, no expected file'))

# C12: module source directories: the two modules and Extra.lean; SouthSide.lean only; SharedBaseCurve.lean only.
for tag, files in (('C12a_srcdir_extra', ('SouthSide.lean', 'SharedBaseCurve.lean', 'Extra.lean')),
                   ('C12b_srcdir_south_only', ('SouthSide.lean',)),
                   ('C12c_srcdir_shared_only', ('SharedBaseCurve.lean',))):
    os.mkdir(OUT + tag)
    for f in files:
        write(OUT + tag + '/' + f, read(MODDIR + f) if f != 'Extra.lean' else b'-- an extra module file\n')
    made.append((tag, 'module source directory holding ' + ', '.join(files)))

# Scan inputs: copies of the modules, each in its own folder, with one change.
south = read(MODDIR + 'SouthSide.lean').decode('utf-8').split('\n')
shared = read(MODDIR + 'SharedBaseCurve.lean').decode('utf-8').split('\n')
assert south[85] == 'open TurmiteLean.Parity PlateauSeparation PlateauFirstContact'
assert shared[90] == 'open TurmiteLean.Parity PlateauSeparation PlateauFirstContact'
assert south[372].startswith('  exact south_side_one')
assert south[3].startswith('# The south side of a prescribed top-right footprint cell')
assert south[347].startswith('theorem topRight_cell_south_support_side ')
assert shared[219].startswith('theorem topRight_cell_shared_base_curve ')


def module_pair(tag, south_lines, shared_lines, note):
    os.mkdir(OUT + tag)
    write(OUT + tag + '/SouthSide.lean', '\n'.join(south_lines).encode('utf-8'))
    write(OUT + tag + '/SharedBaseCurve.lean', '\n'.join(shared_lines).encode('utf-8'))
    made.append((tag, note))


def inserted(lines, at, new_line):
    return lines[:at] + [new_line] + lines[at:]


module_pair('C14a_comment_sorry', inserted(south, 86, '-- sorry'), shared,
            'SouthSide copy: line 87 inserted: -- sorry')
module_pair('C14b_native_decide', inserted(south, 372, '  native_decide'), shared,
            'SouthSide copy: line 373 inserted (in the main proof):   native_decide')
module_pair('C14c_set_option', inserted(south, 86, 'set_option maxHeartbeats 400000 in'), shared,
            'SouthSide copy: line 87 inserted: set_option maxHeartbeats 400000 in')
module_pair('C14d_def', inserted(south, 86, 'def extra : Nat := 0'), shared,
            'SouthSide copy: line 87 inserted: def extra : Nat := 0')
module_pair('C14e_third_public', inserted(south, 86, 'theorem extra_public : True := True.intro'), shared,
            'SouthSide copy: line 87 inserted: theorem extra_public : True := True.intro')
module_pair('C14f_attribute', inserted(south, 86, '@[simp] private theorem extra_attr : True := True.intro'), shared,
            'SouthSide copy: line 87 inserted: @[simp] private theorem extra_attr : True := True.intro')
module_pair('C14g_docstring_instance',
            inserted(south, 4, 'instance of a module docstring line that begins with this word (control C14g).'),
            shared, 'SouthSide copy: line 5 inserted in the module docstring: instance of a module docstring line ...')
module_pair('C14h_third_public_shared', south, inserted(shared, 91, 'theorem extra_public : True := True.intro'),
            'SharedBaseCurve copy: line 92 inserted: theorem extra_public : True := True.intro')
module_pair('C17a_private_south', south[:347] + ['private ' + south[347]] + south[348:], shared,
            'SouthSide copy: line 348 begins private theorem topRight_cell_south_support_side')
module_pair('C17b_private_shared', south, shared[:219] + ['private ' + shared[219]] + shared[220:],
            'SharedBaseCurve copy: line 220 begins private theorem topRight_cell_shared_base_curve')
module_pair('C18_other_target_in_south', inserted(south, 86, 'theorem topRight_cell_shared_base_curve : True := True.intro'),
            shared, 'SouthSide copy: line 87 inserted: theorem topRight_cell_shared_base_curve : True := True.intro')

# C17c and C17d: development copies from which one target's signature block is absent (the literal C17 input).
control('C17c_check_no_block_south', G[STREAM], G[TRANSCRIPT], G[TABLE], join_blocks([blk[1]]),
        'signatures: block 1 absent (the same bytes as C10a)')
control('C17d_check_no_block_shared', G[STREAM], G[TRANSCRIPT], G[TABLE], join_blocks([blk[0]]),
        'signatures: block 2 absent (the same bytes as C10b)')


# C17e and C17f (added): the outputs that a module set with one target made private would give: the target record
# (and its generated auxiliary) renamed to the private shape of its module, text consistent, its signature block absent.
def private_name(module_dotted, short):
    return '_private.' + module_dotted + '.0.' + NS + '.' + short


def private_ident(module_dotted, short, extra=None):
    comps = ['s:' + hexs('_private')] + ['s:' + hexs(p) for p in module_dotted.split('.')] + ['n:0']
    comps += ['s:' + hexs(p) for p in NS.split('.')] + ['s:' + hexs(short)]
    if extra:
        comps.append('s:' + hexs(extra))
    return '/'.join([str(len(comps))] + comps)


for tag, index, module_dotted, short, keep in (
        ('C17e_outputs_private_south', i1, NS + '.SouthSide', 'topRight_cell_south_support_side', 1),
        ('C17f_outputs_private_shared', i2, NS + '.SharedBaseCurve', 'topRight_cell_shared_base_curve', 0)):
    r = [dict(x) for x in records]
    dep_names = r[index]['text'].split('[')[1][:-1].split(', ') if '[' in r[index]['text'] else []
    r[index]['name'] = private_ident(module_dotted, short)
    r[index]['text'] = text_of(private_name(module_dotted, short), dep_names)
    w = [dict(x) for x in rows]
    w[index]['name'] = r[index]['name']
    aux = [k for k, n in enumerate(names) if n == NS + '.' + short + '._proof_1_1']
    for k in aux:
        ad = r[k]['text'].split('[')[1][:-1].split(', ') if '[' in r[k]['text'] else []
        r[k]['name'] = private_ident(module_dotted, short, '_proof_1_1')
        r[k]['text'] = text_of(private_name(module_dotted, short) + '._proof_1_1', ad)
        w[k]['name'] = r[k]['name']
    s, t, tb = render(r, w)
    control(tag, s, t, tb, join_blocks([blk[keep]]),
            'outputs as a module set with %s private would give them: record %d renamed to the private shape '
            '(and %d generated auxiliary renamed with it), its signature block absent' % (short, index, len(aux)))

# C19 (added): record 1 duplicated consistently (W2).
r19 = records + [dict(records[1])]
w19 = rows + [dict(rows[1])]
s19, t19, tb19 = render(r19, w19)
control('C19_duplicate_record', s19, t19, tb19, G[SIGNATURES], 'record 1 appended a second time, consistently')

# C20 (added): the text of record 0 changed consistently in the stream and the transcript (W6).
r20 = [dict(r) for r in records]
r20[0]['text'] = r20[0]['text'].replace("' depends on axioms: [", "' uses axioms: [")
assert r20[0]['text'] != records[0]['text']
s20, t20, tb20 = render(r20, rows)
control('C20_text_status', s20, t20, tb20, G[SIGNATURES],
        "record 0: text ' depends on axioms: [ -> ' uses axioms: [ in the stream and the transcript, totals consistent")

# C21 (added): the trailer's dependency total raised by one (W1).
s21, _, _ = render(records, rows, dep_total_delta=1)
control('C21_trailer_total', s21, G[TRANSCRIPT], G[TABLE], G[SIGNATURES],
        "stream: the trailer's dependency total raised by one")

# C22 (added): a driver file other than KernelAudit.lean holding the word axiom (scan, driver role).
os.mkdir(OUT + 'C22_driver_axiom')
ts = read(DRIVER + 'TheoremStatements.lean').decode('utf-8')
write(OUT + 'C22_driver_axiom/TheoremStatements.lean', ts.replace('full implicit parameters included.',
                                                                  'full implicit parameters included; no axiom.', 1).encode('utf-8'))
made.append(('C22_driver_axiom', 'copy of TheoremStatements.lean whose comment ends with the word axiom'))

with open(OUT + 'manifest.txt', 'x', encoding='utf-8') as handle:
    handle.write('Controls prepared by make_controls.py from dev_evidence_1 (genuine, unmodified) and the module sources\n')
    handle.write('target indices: %s -> %d, %s -> %d; first private record %d (%s)\n' % (
        T1, i1, T2, i2, privates[0], names[privates[0]]))
    for name, note in made:
        handle.write('%s | %s\n' % (name, note))
for name, note in made:
    print(name, '|', note)
print('controls prepared:', len(made))
print('genuine digests:', {k: hashlib.sha256(v).hexdigest()[:16] for k, v in G.items()})
