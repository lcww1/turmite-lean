# make_controls_2.py -- build the Phase 2b control inputs under A/controls_2/, from COPIES of a genuine development
# destination (A/dev_evidence_2). The first-round controls C1-C13, C15-C21 are rebuilt with the same changes as in
# make_controls.py; C27-C33 are new. It reads the genuine files and writes new files under A/controls_2 only; it
# starts no process. Usage: python3 -I make_controls_2.py GENUINE_EVIDENCE_DIR
import os
import sys

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
CONTROLS = A + '/controls_2'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODULE_DIR = REPO + '/TurmiteLean/Highways/PlateauSlideFailure'
DRIVER_DIR = REPO + '/scripts/plateau_slide_failure'
STREAM = 'plateau_slide_failure_kernel_identities.txt'
TRANSCRIPT = 'plateau_slide_failure_kernel_axiom_audit.txt'
TABLE = 'plateau_slide_failure_kernel_declarations.txt'
SIGNATURES = 'plateau_slide_failure_theorem_statements.txt'
NS = 'TurmiteLean.Highways.PlateauSlideFailure'

genuine = sys.argv[1]


def read(path):
    with open(path, 'rb') as handle:
        return handle.read()


def hexs(s):
    return s.encode('utf-8').hex()


def ident(dotted_name):
    parts = dotted_name.split('.')
    return '/'.join([str(len(parts))] + ['s:' + hexs(p) for p in parts])


def decode_ident(field):
    parts = field.split('/')[1:]
    return '.'.join(bytes.fromhex(p[2:]).decode('utf-8') if p.startswith('s:') else p[2:] for p in parts)


PROPEXT = ident('propext')
SORRYAX = ident('sorryAx')


def parse_stream(data):
    lines = data[:-1].decode('ascii').split('\n')
    records = []
    for line in lines[1:-1]:
        f = line.split(' ')
        d = int(f[3])
        records.append([f[2], f[4:4 + d], bytes.fromhex(f[-1]).decode('utf-8')])
    return records


def parse_table(data):
    lines = data[:-1].decode('ascii').split('\n')
    return [line.split(' ')[2:] for line in lines[1:-1]]


def render_stream(records):
    out = ['turmite-lean-kernel-identities 1 plateau_slide_failure %d' % len(records)]
    for i, (name, deps, text) in enumerate(records):
        out.append(' '.join(['D', str(i), name, str(len(deps))] + deps + [hexs(text)]))
    out.append('end %d %d %d' % (len(records), sum(len(d) for _, d, _ in records),
                                 sum(len(t.encode('utf-8')) for _, _, t in records)))
    return ('\n'.join(out) + '\n').encode('ascii')


def render_transcript(records):
    return b''.join(t.encode('utf-8') + b'\n' for _, _, t in records)


def render_table(rows):
    out = ['turmite-lean-kernel-declarations 1 plateau_slide_failure %d' % len(rows)]
    for i, (kind, module, name) in enumerate(rows):
        out.append(' '.join(['I', str(i), kind, module, name]))
    out.append('end %d' % len(rows))
    return ('\n'.join(out) + '\n').encode('ascii')


G_STREAM = read(genuine + '/' + STREAM)
G_TRANSCRIPT = read(genuine + '/' + TRANSCRIPT)
G_TABLE = read(genuine + '/' + TABLE)
G_SIGNATURES = read(genuine + '/' + SIGNATURES)
G_RECORDS = parse_stream(G_STREAM)
G_ROWS = parse_table(G_TABLE)
assert render_stream(G_RECORDS) == G_STREAM and render_transcript(G_RECORDS) == G_TRANSCRIPT
assert render_table(G_ROWS) == G_TABLE
os.makedirs(CONTROLS, exist_ok=False)
log = []


def write_dir(tag, stream=None, transcript=None, table=None, signatures=None, omit=()):
    d = CONTROLS + '/' + tag
    os.makedirs(d)
    files = {STREAM: stream if stream is not None else G_STREAM,
             TRANSCRIPT: transcript if transcript is not None else G_TRANSCRIPT,
             TABLE: table if table is not None else G_TABLE,
             SIGNATURES: signatures if signatures is not None else G_SIGNATURES}
    for name, data in files.items():
        if name in omit:
            continue
        with open(d + '/' + name, 'wb') as handle:
            handle.write(data)
    return d


def copy_records():
    return [[n, list(d), t] for n, d, t in G_RECORDS]


def copy_rows():
    return [list(r) for r in G_ROWS]


def find_record(dotted_name):
    for i, (n, _, _) in enumerate(G_RECORDS):
        if decode_ident(n) == dotted_name:
            return i
    raise SystemExit('record not found: ' + dotted_name)


def insert_record(dotted_name, module_dotted, kind='thm'):
    recs = copy_records()
    rows = copy_rows()
    k = next((i for i, (n, _, _) in enumerate(recs) if decode_ident(n) > dotted_name), len(recs))
    text = "'" + dotted_name + "' depends on axioms: [propext]"
    recs.insert(k, [ident(dotted_name), [PROPEXT], text])
    rows.insert(k, [kind, ident(module_dotted), ident(dotted_name)])
    return recs, rows, k


# ---- the first-round controls, rebuilt with the same changes ----
write_dir('C1')
log.append('C1: genuine copy of the four files')

lines = G_STREAM[:-1].decode('ascii').split('\n')
f = lines[1].split(' ')
text = bytes.fromhex(f[-1]).decode('utf-8')
pos = next(k for k in range(1, len(text)) if 'a' <= text[k] <= 'n')
hx = f[-1]
digit = 2 * pos + 1
new_digit = '%x' % (int(hx[digit], 16) + 1)
f[-1] = hx[:digit] + new_digit + hx[digit + 1:]
lines[1] = ' '.join(f)
write_dir('C2', stream=('\n'.join(lines) + '\n').encode('ascii'))
log.append('C2: stream record 0, text hex digit %d changed %s -> %s (character %r -> %r); transcript and table genuine'
           % (digit, hx[digit], new_digit, text[pos], chr(ord(text[pos]) + 1)))

recs = copy_records()
i3 = next(i for i, (_, d, _) in enumerate(recs) if d and d[-1] == ident('Quot.sound'))
recs[i3][1][-1] = SORRYAX
assert recs[i3][2].endswith('Quot.sound]')
recs[i3][2] = recs[i3][2][:-len('Quot.sound]')] + 'sorryAx]'
write_dir('C3', stream=render_stream(recs), transcript=render_transcript(recs))
log.append('C3: record %d (%s): dependency Quot.sound -> sorryAx in the stream and its text; totals and transcript '
           'consistent' % (i3, decode_ident(recs[i3][0])))

target4 = NS + '.two_step_slide_fails_iff_of_lt'
i4 = find_record(target4)
recs = copy_records()
rows = copy_rows()
del recs[i4]
del rows[i4]
write_dir('C4', stream=render_stream(recs), transcript=render_transcript(recs), table=render_table(rows))
log.append('C4: record and row %d (%s) removed from stream, transcript and table; reindexed, totals consistent'
           % (i4, target4))

recs, rows, k5 = insert_record(NS + '.extra_public', NS + '.MaskArcs')
write_dir('C5', stream=render_stream(recs), transcript=render_transcript(recs), table=render_table(rows))
log.append('C5: record/row inserted at %d for %s.extra_public (thm, module MaskArcs, [propext])' % (k5, NS))

recs, rows, k6 = insert_record('TurmiteLean.Parity.extra_outside', NS + '.MaskArcs')
write_dir('C6', stream=render_stream(recs), transcript=render_transcript(recs), table=render_table(rows))
log.append('C6: record/row inserted at %d for TurmiteLean.Parity.extra_outside (thm, module MaskArcs, [propext])' % k6)

rows = copy_rows()
rows[0][1] = ident('TurmiteLean.Highways.PlateauTerminalSliding.Terminal')
write_dir('C7', table=render_table(rows))
log.append('C7: table row 0 module -> TurmiteLean.Highways.PlateauTerminalSliding.Terminal')

rows = copy_rows()
rows[0][0] = 'opaque'
write_dir('C8', table=render_table(rows))
log.append('C8: table row 0 kind %s -> opaque' % G_ROWS[0][0])

tlines = G_TABLE[:-1].decode('ascii').split('\n')
tlines[1], tlines[2] = tlines[2], tlines[1]
write_dir('C9', table=('\n'.join(tlines) + '\n').encode('ascii'))
log.append('C9: table lines of rows 0 and 1 swapped (whole lines, indices included)')

slines = G_SIGNATURES.decode('utf-8')[:-1].split('\n')
starts = [k for k, line in enumerate(slines) if not line[:1].isspace()]
assert len(starts) == 3 and starts[0] == 0, starts
blocks = [slines[starts[j]:(starts[j + 1] if j + 1 < len(starts) else len(slines))] for j in range(3)]


def render_blocks(bl):
    return ('\n'.join(line for b in bl for line in b) + '\n').encode('utf-8')


assert render_blocks(blocks) == G_SIGNATURES
write_dir('C10a', signatures=render_blocks(blocks[:2]))
write_dir('C10b', signatures=render_blocks(blocks + [blocks[2]]))
log.append('C10a: signatures with block 3 removed; C10b: signatures with a copy of block 3 appended as a fourth block')

src11 = CONTROLS + '/C11_src'
os.makedirs(src11)
for name in ('MaskArcs.lean', 'SlideFailure.lean'):
    with open(src11 + '/' + name, 'wb') as handle:
        handle.write(read(MODULE_DIR + '/' + name))
with open(src11 + '/Extra.lean', 'wb') as handle:
    handle.write(b'-- a scratch file of control C11\n')
log.append('C11: genuine four files (C1) checked against C11_src = copies of MaskArcs.lean, SlideFailure.lean + Extra.lean')

mask_text = read(MODULE_DIR + '/MaskArcs.lean').decode('utf-8')
mask = mask_text.split('\n')
anchor = next(k for k, line in enumerate(mask) if line.startswith('theorem returnMask_arcs_before_firstSinglePass'))
proof_line = next(k for k in range(anchor, len(mask)) if mask[k].startswith('  refine ⟨d0, h1, ?_⟩'))
docline = next(k for k, line in enumerate(mask) if line.startswith('**Setting.**'))
last_print = max(k for k, line in enumerate(mask) if line.startswith('#print'))


def mask_copy(tag, at, line):
    d = CONTROLS + '/' + tag
    os.makedirs(d)
    copy = mask[:at] + [line] + mask[at:]
    with open(d + '/MaskArcs.lean', 'wb') as handle:
        handle.write('\n'.join(copy).encode('utf-8'))
    log.append('%s: MaskArcs.lean copy with the line %r inserted before line %d' % (tag, line, at + 1))


for tag, (at, line) in {
        'C13a': (anchor, '-- sorry'),
        'C13b': (proof_line, '  native_decide'),
        'C13c': (anchor, 'set_option maxHeartbeats 400000 in'),
        'C13d': (anchor, 'def extra : Nat := 0'),
        'C13e': (docline, 'instance of the setting below, for readers of the docstring.')}.items():
    mask_copy(tag, at, line)

lines = G_STREAM[:-1].decode('ascii').split('\n')
t = lines[-1].split(' ')
t[3] = str(int(t[3]) + 1)
lines[-1] = ' '.join(t)
write_dir('C15', stream=('\n'.join(lines) + '\n').encode('ascii'))
log.append('C15: stream trailer text total increased by 1, otherwise genuine')

recs = copy_records()
rows = copy_rows()
recs.insert(1, list(recs[0]))
rows.insert(1, list(rows[0]))
write_dir('C16', stream=render_stream(recs), transcript=render_transcript(recs), table=render_table(rows))
log.append('C16: record/row 0 duplicated as record/row 1 in stream, transcript and table; totals consistent')

recs = copy_records()
i17 = next(i for i, (_, d, _) in enumerate(recs) if d)
name17 = recs[i17][2][:recs[i17][2].index("' ")]
recs[i17][2] = name17 + "' does not depend on any axioms"
write_dir('C17', stream=render_stream(recs), transcript=render_transcript(recs))
log.append('C17: record %d text status -> "does not depend on any axioms" while its %d dependency fields stay; '
           'transcript and totals consistent' % (i17, len(recs[i17][1])))

rows = copy_rows()
i18 = next(i for i, (_, _, n) in enumerate(G_ROWS) if decode_ident(n).startswith('_private.') and
           decode_ident(n).count('.') == 9)
mod = decode_ident(rows[i18][1])
other = NS + '.SlideFailure' if mod.endswith('.MaskArcs') else NS + '.MaskArcs'
rows[i18][1] = ident(other)
write_dir('C18', table=render_table(rows))
log.append('C18: table row %d (%s) module %s -> %s' % (i18, decode_ident(rows[i18][2]), mod, other))

write_dir('C19', signatures=render_blocks([blocks[0], blocks[2], blocks[1]]))
log.append('C19: signatures with blocks 2 and 3 swapped')

d = CONTROLS + '/C20'
os.makedirs(d)
ts = read(DRIVER_DIR + '/TheoremStatements.lean').decode('utf-8')
with open(d + '/TheoremStatements.lean', 'wb') as handle:
    handle.write(ts.replace('\n#check', '\n-- axiom\n#check', 1).encode('utf-8'))
log.append('C20: TheoremStatements.lean copy with a comment line "-- axiom" before its first #check, as a driver')

write_dir('C21', omit=(TABLE,))
log.append('C21: the declarations table omitted, the other three files genuine')

# ---- new controls ----
target = NS + '.two_step_slide_fails_iff'
module_of_target = NS + '.SlideFailure'

recs, rows, k27 = insert_record(target + '.extra_user', module_of_target)
write_dir('C27', stream=render_stream(recs), transcript=render_transcript(recs), table=render_table(rows))
log.append('C27: record/row inserted at %d for %s.extra_user (thm, module SlideFailure, [propext]) in stream, '
           'transcript and table' % (k27, target))

recs, rows, k28 = insert_record(target + '._proof_1_9.extra', module_of_target)
write_dir('C28', stream=render_stream(recs), transcript=render_transcript(recs), table=render_table(rows))
log.append('C28: record/row inserted at %d for %s._proof_1_9.extra (thm, module SlideFailure, [propext]) in stream, '
           'transcript and table' % (k28, target))

recs, rows, k29 = insert_record(target + '._proof_1_9', module_of_target, kind='def')
write_dir('C29', stream=render_stream(recs), transcript=render_transcript(recs), table=render_table(rows))
log.append('C29: record/row inserted at %d for %s._proof_1_9 with kind def (module SlideFailure, [propext]) in '
           'stream, transcript and table' % (k29, target))

recs = copy_records()
old30 = recs[0][2]
recs[0][2] = "'" + NS + '.some_other_name' + old30[old30.index("' "):]
write_dir('C30', stream=render_stream(recs), transcript=render_transcript(recs))
log.append('C30: record 0 (%s) text names %s.some_other_name instead; identity field unchanged; transcript and totals '
           'consistent' % (decode_ident(recs[0][0]), NS))

block2 = '\n'.join(blocks[1])
assert 'u + 2' in block2
changed2 = block2.replace('u + 2', 'u + 3', 1)
new_blocks = [blocks[0], changed2.split('\n'), blocks[2]]
sig31 = render_blocks(new_blocks)
assert len(sig31) == len(G_SIGNATURES) and sum(x != y for x, y in zip(sig31, G_SIGNATURES)) == 1
write_dir('C31', signatures=sig31)
log.append('C31: signatures with the first "u + 2" of block 2 changed to "u + 3" (one byte), blocks intact')

d = CONTROLS + '/C32_checker'
os.makedirs(d)
with open(d + '/check_outputs.py', 'wb') as handle:
    handle.write(read(DRIVER_DIR + '/check_outputs.py'))
log.append('C32: a byte copy of check_outputs.py in C32_checker/ (no expected file there), run on the C1 copy')

for tag, line in {
        'C33a': 'theorem extra_public_theorem : True := trivial',
        'C33b': '@[simp] private theorem extra_attr : True := trivial',
        'C33c': 'theorem returnMask_arcs_before_firstSinglePass.user_made : True := trivial',
        'C33d': 'open Classical in theorem extra_same_line : True := trivial',
        'C33e': 'open Classical in def extra_def : Nat := 0',
        'C33f': 'protected theorem extra_protected : True := trivial',
        'C33g': 'private theorem extra_private_helper : True := trivial'}.items():
    mask_copy(tag, last_print, line)

with open(CONTROLS + '/inputs.txt', 'w', encoding='utf-8') as handle:
    handle.write('genuine source: ' + genuine + '\n' + '\n'.join(log) + '\n')
print('\n'.join(log))
