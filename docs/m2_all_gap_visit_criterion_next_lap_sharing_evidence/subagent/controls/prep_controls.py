"""prep_controls.py (subagent scratch, Phase 2, step 4). Text processing only: it reads the outputs of the final
successful development run, the two frozen modules and the five files of the new driver folder, and WRITES COPIES (some
of them changed) under /private/tmp/claude-501/s/287161708042/scratchpad/agv/controls/, each file created once
(exclusive creation). It starts no process, runs no checker and changes nothing outside that folder; a development
destination is only read. Usage: python3 -I prep_controls.py DEV_DESTINATION

The identity stream, transcript and table are parsed and written back by the grammar of check_outputs.py (records
`D i NAME d DEP... TEXT`, rows `I i KIND MODULE NAME`, names encoded as k/s:HEX/n:DEC); the genuine files must be
reproduced byte for byte by that round trip before any control is written (else nothing is written)."""
import hashlib
import os
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/agv'
C = A + '/controls'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODDIR = REPO + '/TurmiteLean/Highways/PlateauAllGapSharing'
DRV = REPO + '/scripts/plateau_all_gap_sharing'
TAG = 'plateau_all_gap_sharing'
TOOL = 'toolchain.txt'
STREAM = TAG + '_kernel_identities.txt'
TRANSCRIPT = TAG + '_kernel_axiom_audit.txt'
TABLE = TAG + '_kernel_declarations.txt'
SIGS = TAG + '_theorem_statements.txt'
NS = [('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauAllGapSharing')]
MOD_V = NS + [('s', 'VisitCriterion')]
MOD_N = NS + [('s', 'NextLapSharing')]
TA = NS + [('s', 'topRight_cell_shares_iff_visit')]
TB = NS + [('s', 'topRight_cell_shares_of_onGamma_succ')]
MANIFEST = []


def rd(path):
    with open(path, 'rb') as handle:
        return handle.read()


def wr(path, data):
    with open(path, 'xb') as handle:
        handle.write(data)
    MANIFEST.append(f'{path} {len(data)} {hashlib.sha256(data).hexdigest()}')


def mkdir(path):
    os.mkdir(path)


def enc(comps):
    return '/'.join([str(len(comps))] + [('s:' + c.encode('utf-8').hex()) if k == 's' else ('n:' + c)
                                         for k, c in comps])


def dec(field):
    parts = field.split('/')
    out = []
    for p in parts[1:]:
        out.append(('s', bytes.fromhex(p[2:]).decode('utf-8')) if p.startswith('s:') else ('n', p[2:]))
    assert len(out) == int(parts[0])
    return out


def dotted(comps):
    return '.'.join(c for _, c in comps)


def text_for(name, deps):
    if not deps:
        return "'" + dotted(name) + "' does not depend on any axioms"
    return "'" + dotted(name) + "' depends on axioms: [" + ', '.join(dotted(d) for d in deps) + ']'


def parse(dev):
    stream = rd(os.path.join(dev, STREAM)).decode('ascii').split('\n')
    table = rd(os.path.join(dev, TABLE)).decode('ascii').split('\n')
    assert stream[-1] == '' and table[-1] == ''
    records = []
    for line, row in zip(stream[1:-2], table[1:-2]):
        f = line.split(' ')
        g = row.split(' ')
        d = int(f[3])
        rec = {'name': dec(f[2]), 'deps': [dec(x) for x in f[4:4 + d]],
               'text': bytes.fromhex(f[-1]).decode('utf-8'), 'kind': g[2], 'module': dec(g[3]),
               'row_name': dec(g[4])}
        assert rec['row_name'] == rec['name']
        records.append(rec)
    assert len(records) == len(stream) - 3 == len(table) - 3
    return records


def serialize(records, trailer_text_delta=0):
    n = len(records)
    lines = [f'turmite-lean-kernel-identities 1 {TAG} {n}']
    for i, r in enumerate(records):
        lines.append(' '.join(['D', str(i), enc(r['name']), str(len(r['deps']))] + [enc(d) for d in r['deps']]
                              + [r['text'].encode('utf-8').hex()]))
    total_d = sum(len(r['deps']) for r in records)
    total_t = sum(len(r['text'].encode('utf-8')) for r in records) + trailer_text_delta
    lines.append(f'end {n} {total_d} {total_t}')
    stream = ('\n'.join(lines) + '\n').encode('ascii')
    transcript = ''.join(r['text'] + '\n' for r in records).encode('utf-8')
    rows = [f'turmite-lean-kernel-declarations 1 {TAG} {n}']
    for i, r in enumerate(records):
        rows.append(' '.join(['I', str(i), r['kind'], enc(r['module']), enc(r['name'])]))
    rows.append(f'end {n}')
    table = ('\n'.join(rows) + '\n').encode('ascii')
    return stream, transcript, table


def sort_key(r):
    return dotted(r['name'])


def copy_dev(dev, dst, stream=None, transcript=None, table=None, sigs=None):
    mkdir(dst)
    wr(os.path.join(dst, TOOL), rd(os.path.join(dev, TOOL)))
    wr(os.path.join(dst, STREAM), stream if stream is not None else rd(os.path.join(dev, STREAM)))
    wr(os.path.join(dst, TRANSCRIPT), transcript if transcript is not None else rd(os.path.join(dev, TRANSCRIPT)))
    wr(os.path.join(dst, TABLE), table if table is not None else rd(os.path.join(dev, TABLE)))
    wr(os.path.join(dst, SIGS), sigs if sigs is not None else rd(os.path.join(dev, SIGS)))


def records_copy(records):
    return [dict(r, name=list(r['name']), deps=[list(d) for d in r['deps']], module=list(r['module'])) for r in records]


def index_of(records, name):
    hits = [i for i, r in enumerate(records) if r['name'] == name]
    assert len(hits) == 1, (dotted(name), hits)
    return hits[0]


def blocks(sigs_text):
    lines = sigs_text.split('\n')[:-1]
    starts = [k for k, line in enumerate(lines) if not line[:1].isspace()]
    assert len(starts) == 2 and starts[0] == 0
    return ['\n'.join(lines[starts[0]:starts[1]]) + '\n', '\n'.join(lines[starts[1]:]) + '\n']


def insert_before(text, anchor, line):
    assert text.count(anchor) == 1, anchor
    return text.replace(anchor, line + '\n' + anchor)


def main(dev):
    records = parse(dev)
    genuine = (rd(os.path.join(dev, STREAM)), rd(os.path.join(dev, TRANSCRIPT)), rd(os.path.join(dev, TABLE)))
    if serialize(records) != genuine:
        sys.exit('ROUND TRIP FAILED: the parser and writer do not reproduce the genuine files; nothing written')
    print(f'round trip of the genuine stream, transcript and table: byte for byte; {len(records)} records')
    sigs = rd(os.path.join(dev, SIGS)).decode('utf-8')
    b1, b2 = blocks(sigs)
    visit = rd(MODDIR + '/VisitCriterion.lean').decode('utf-8')
    nextlap = rd(MODDIR + '/NextLapSharing.lean').decode('utf-8')
    anchor = 'namespace TurmiteLean.Highways.PlateauAllGapSharing\n'
    mkdir(C)
    mkdir(C + '/out')
    # sources for check: copies of the two modules
    for name, extra in (('src_genuine', None), ('src_extra', 'Extra.lean'), ('src_only_visit', None),
                        ('src_only_next', None)):
        mkdir(C + '/' + name)
    wr(C + '/src_genuine/VisitCriterion.lean', visit.encode('utf-8'))
    wr(C + '/src_genuine/NextLapSharing.lean', nextlap.encode('utf-8'))
    wr(C + '/src_extra/VisitCriterion.lean', visit.encode('utf-8'))
    wr(C + '/src_extra/NextLapSharing.lean', nextlap.encode('utf-8'))
    wr(C + '/src_extra/Extra.lean', b'-- a third module file of the control C12a (scratch)\n')
    wr(C + '/src_only_visit/VisitCriterion.lean', visit.encode('utf-8'))
    wr(C + '/src_only_next/NextLapSharing.lean', nextlap.encode('utf-8'))

    # C1 genuine copy
    copy_dev(dev, C + '/C1')
    # C2 one hex digit of the text of record 0 changed in the stream only
    stream_lines = genuine[0].decode('ascii').split('\n')
    f = stream_lines[1].split(' ')
    old_hex = f[-1]
    assert old_hex.endswith('5d')
    f[-1] = old_hex[:-1] + 'e'
    stream_lines[1] = ' '.join(f)
    copy_dev(dev, C + '/C2', stream='\n'.join(stream_lines).encode('ascii'))
    # C3 one dependency (propext) of one record replaced by sorryAx, text and transcript consistent
    r3 = records_copy(records)
    k3 = next(i for i, r in enumerate(r3) if [('s', 'propext')] in r['deps'])
    j3 = r3[k3]['deps'].index([('s', 'propext')])
    r3[k3]['deps'][j3] = [('s', 'sorryAx')]
    r3[k3]['text'] = text_for(r3[k3]['name'], r3[k3]['deps'])
    s3, t3, tb3 = serialize(r3)
    copy_dev(dev, C + '/C3', stream=s3, transcript=t3, table=tb3)
    print(f'C3: record {k3} ({dotted(r3[k3]["name"])}): dependency {j3 + 1} propext -> sorryAx')
    # C4 one target's record removed consistently (once for each target)
    for tag, target in (('C4a', TA), ('C4b', TB)):
        r4 = records_copy(records)
        del r4[index_of(r4, target)]
        s4, t4, tb4 = serialize(r4)
        copy_dev(dev, C + '/' + tag, stream=s4, transcript=t4, table=tb4)
    # C5 / C6 a record added consistently for a third public name / a name outside the namespace
    deps_model = records[index_of(records, TA)]['deps']
    for tag, name in (('C5', NS + [('s', 'extra_public')]),
                      ('C6', [('s', 'TurmiteLean'), ('s', 'Parity'), ('s', 'extra_outside')])):
        r5 = records_copy(records)
        r5.append({'name': name, 'deps': [list(d) for d in deps_model], 'text': text_for(name, deps_model),
                   'kind': 'thm', 'module': list(MOD_V), 'row_name': name})
        r5.sort(key=sort_key)
        s5, t5, tb5 = serialize(r5)
        copy_dev(dev, C + '/' + tag, stream=s5, transcript=t5, table=tb5)
        print(f'{tag}: added {dotted(name)} at index {index_of(r5, name)}')
    # C7 one table row's module changed; C8 one row's kind changed to opaque; C24 one row's kind changed to def
    k7 = next(i for i, r in enumerate(records) if r['name'][0] == ('s', '_private') and r['name'][-1][1].startswith('arcEntry'))
    for tag, field, value in (('C7', 'module', [('s', 'TurmiteLean'), ('s', 'Highways'),
                                                ('s', 'PlateauFirstContactVisitCount'), ('s', 'ShortestGap')]),
                              ('C8', 'kind', 'opaque'), ('C24', 'kind', 'def')):
        r7 = records_copy(records)
        r7[k7][field] = value
        _, _, tb7 = serialize(r7)
        copy_dev(dev, C + '/' + tag, table=tb7)
    print(f'C7, C8, C24: row {k7} ({dotted(records[k7]["name"])})')
    # C9 two table rows swapped (whole lines)
    tl = genuine[2].decode('ascii').split('\n')
    tl[1], tl[2] = tl[2], tl[1]
    copy_dev(dev, C + '/C9', table='\n'.join(tl).encode('ascii'))
    # C10 the signatures file: a block removed (each), a third block appended, the two blocks reversed
    copy_dev(dev, C + '/C10a', sigs=b2.encode('utf-8'))
    copy_dev(dev, C + '/C10b', sigs=b1.encode('utf-8'))
    copy_dev(dev, C + '/C10c', sigs=(b1 + b2 + b1).encode('utf-8'))
    copy_dev(dev, C + '/C10d', sigs=(b2 + b1).encode('utf-8'))
    # C11 one byte changed inside a block (each block): the first `u % 2 = 1` of the block becomes `u % 2 = 3`
    for tag, which in (('C11a', 0), ('C11b', 1)):
        bb = [b1, b2]
        assert bb[which].count('u % 2 = 1') == 1
        bb[which] = bb[which].replace('u % 2 = 1', 'u % 2 = 3')
        copy_dev(dev, C + '/' + tag, sigs=(bb[0] + bb[1]).encode('utf-8'))
    # C11c a copy of the driver folder without expected_theorem_statements.txt
    mkdir(C + '/C11c_driver')
    for name in ('KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'verify_plateau_all_gap_sharing.sh'):
        wr(C + '/C11c_driver/' + name, rd(DRV + '/' + name))
    # C17 (signatures) the original stream, transcript and table; one target's block absent (each target)
    copy_dev(dev, C + '/C17g_a', sigs=b2.encode('utf-8'))
    copy_dev(dev, C + '/C17g_b', sigs=b1.encode('utf-8'))
    # C17 (inventory) the target's record renamed to a private name of the same module, consistently; signatures unchanged
    for tag, target, module in (('C17i_a', TA, MOD_V), ('C17i_b', TB, MOD_N)):
        r17 = records_copy(records)
        k = index_of(r17, target)
        private = [('s', '_private')] + list(module) + [('n', '0')] + list(target)
        r17[k]['name'] = private
        r17[k]['row_name'] = private
        r17[k]['text'] = text_for(private, r17[k]['deps'])
        r17.sort(key=sort_key)
        s17, t17, tb17 = serialize(r17)
        copy_dev(dev, C + '/' + tag, stream=s17, transcript=t17, table=tb17)
        print(f'{tag}: {dotted(target)} -> {dotted(private)} (now record {index_of(r17, private)})')
    # C19 W6: one record's text changed consistently in stream, transcript and totals, no longer the rendering
    r19 = records_copy(records)
    r19[0]['text'] = r19[0]['text'].replace("' depends on axioms: [", "' depends on axiom: [")
    s19, t19, tb19 = serialize(r19)
    copy_dev(dev, C + '/C19', stream=s19, transcript=t19, table=tb19)
    # C20 W2: a record duplicated consistently
    r20 = records_copy(records)
    r20.insert(1, dict(records_copy(records)[0]))
    s20, t20, tb20 = serialize(r20)
    copy_dev(dev, C + '/C20', stream=s20, transcript=t20, table=tb20)
    # C21 W1: the text total of the trailer off by one
    s21, t21, tb21 = serialize(records_copy(records), trailer_text_delta=1)
    copy_dev(dev, C + '/C21', stream=s21, transcript=t21, table=tb21)
    # C22 W9: a generated auxiliary whose primary declaration is not audited (renamed consistently)
    r22 = records_copy(records)
    k22 = next(i for i, r in enumerate(r22) if r['name'][-1][1].startswith('_proof_'))
    r22[k22]['name'] = r22[k22]['name'][:-2] + [('s', 'not_audited'), r22[k22]['name'][-1]]
    r22[k22]['row_name'] = r22[k22]['name']
    r22[k22]['text'] = text_for(r22[k22]['name'], r22[k22]['deps'])
    r22.sort(key=sort_key)
    s22, t22, tb22 = serialize(r22)
    copy_dev(dev, C + '/C22', stream=s22, transcript=t22, table=tb22)
    print('C22: auxiliary renamed to '
          + str([dotted(r['name']) for r in r22 if r['name'][-2] == ('s', 'not_audited')]))

    # scan copies
    mkdir(C + '/scan')
    def scan_pair(tag, v_text, n_text):
        mkdir(C + '/scan/' + tag)
        wr(C + '/scan/' + tag + '/VisitCriterion.lean', v_text.encode('utf-8'))
        wr(C + '/scan/' + tag + '/NextLapSharing.lean', n_text.encode('utf-8'))
    scan_pair('C14a', insert_before(visit, anchor, '-- sorry'), nextlap)
    scan_pair('C14b', insert_before(visit, anchor, '  native_decide'), nextlap)
    scan_pair('C14c', insert_before(visit, anchor, 'set_option maxHeartbeats 400000 in'), nextlap)
    scan_pair('C14d', insert_before(visit, anchor, 'def extra : Nat := 0'), nextlap)
    scan_pair('C14e', insert_before(visit, anchor, 'theorem extra_public : True := True.intro'), nextlap)
    scan_pair('C14f', insert_before(visit, anchor, '@[simp] private theorem extra_attr : True := True.intro'), nextlap)
    doc_anchor = '# The all-gap visit criterion: sharing the base curve of the south side of the top-right cell (new module)\n'
    assert visit.count(doc_anchor) == 1
    scan_pair('C14g', visit.replace(doc_anchor, doc_anchor + 'instance of a docstring line of the control C14g\n'),
              nextlap)
    scan_pair('C14h', visit, insert_before(nextlap, anchor, 'theorem extra_public : True := True.intro'))
    old_a = '\ntheorem topRight_cell_shares_iff_visit '
    old_b = '\ntheorem topRight_cell_shares_of_onGamma_succ '
    assert visit.count(old_a) == 1 and nextlap.count(old_b) == 1
    scan_pair('C17s_a', visit.replace(old_a, '\nprivate theorem topRight_cell_shares_iff_visit '), nextlap)
    scan_pair('C17s_b', visit, nextlap.replace(old_b, '\nprivate theorem topRight_cell_shares_of_onGamma_succ '))
    scan_pair('C18', insert_before(visit, anchor, 'theorem topRight_cell_shares_of_onGamma_succ : True := True.intro'),
              nextlap)
    payload = ('\n'.join(MANIFEST) + '\n').encode('utf-8')
    wr(C + '/manifest.txt', payload)
    print(f'files written: {len(MANIFEST)} (listed with bytes and sha256 in {C}/manifest.txt)')


main(sys.argv[1])
