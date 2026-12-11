"""Text processing only: two added controls of Phase 2 that the brief's list does not reach, C20 (W2) and C21 (W6).

  python3 -I make_controls_extra.py DEV

DEV: the successful development destination (read, never changed). Writes, each file created exclusively, under
/private/tmp/claude-501/s/287161708042/scratchpad/neh/controls/:
  C20_duplicate_record   record 2 (a private record) and its table row appended a second time, totals rewritten (W2);
  C21_text_status        record 0's text, in the stream and in the transcript alike, says that it depends on no axiom
                         while its three dependency fields stay; totals rewritten (W6).
It starts no process and deletes nothing. The writers are those of make_controls.py, copied (python3 -I does not put
the script's directory on sys.path).
"""
import os
import shutil
import sys

C = '/private/tmp/claude-501/s/287161708042/scratchpad/neh/controls'
TAG = 'plateau_north_edge_history'
STREAM = TAG + '_kernel_identities.txt'
TRANSCRIPT = TAG + '_kernel_axiom_audit.txt'
TABLE = TAG + '_kernel_declarations.txt'
SIGNATURES = TAG + '_theorem_statements.txt'


def hexs(text):
    return text.encode('utf-8').hex()


def read_stream(path):
    lines = open(path, encoding='ascii').read().split('\n')[:-1]
    records = []
    for line in lines[1:-1]:
        fields = line.split(' ')
        d = int(fields[3])
        records.append({'name': fields[2], 'deps': fields[4:4 + d],
                        'text': bytes.fromhex(fields[-1]).decode('utf-8')})
    return records


def write_stream(path, records):
    out = [f'turmite-lean-kernel-identities 1 {TAG} {len(records)}']
    for i, r in enumerate(records):
        out.append(' '.join(['D', str(i), r['name'], str(len(r['deps']))] + r['deps'] + [hexs(r['text'])]))
    out.append(f"end {len(records)} {sum(len(r['deps']) for r in records)} "
               f"{sum(len(r['text'].encode('utf-8')) for r in records)}")
    with open(path, 'x', encoding='ascii') as handle:
        handle.write('\n'.join(out) + '\n')


def read_table(path):
    lines = open(path, encoding='ascii').read().split('\n')[:-1]
    return [dict(zip(('kind', 'module', 'name'), line.split(' ')[2:])) for line in lines[1:-1]]


def write_table(path, rows):
    out = [f'turmite-lean-kernel-declarations 1 {TAG} {len(rows)}']
    for i, r in enumerate(rows):
        out.append(' '.join(['I', str(i), r['kind'], r['module'], r['name']]))
    out.append(f'end {len(rows)}')
    with open(path, 'x', encoding='ascii') as handle:
        handle.write('\n'.join(out) + '\n')


def write_transcript(path, records):
    with open(path, 'xb') as handle:
        handle.write(b''.join(r['text'].encode('utf-8') + b'\n' for r in records))


def main(dev):
    records = read_stream(dev + '/' + STREAM)
    rows = read_table(dev + '/' + TABLE)
    # C20: a duplicated record.
    path = C + '/C20_duplicate_record'
    os.mkdir(path)
    recs = [dict(r) for r in records] + [dict(records[2])]
    rws = [dict(r) for r in rows] + [dict(rows[2])]
    write_stream(path + '/' + STREAM, recs)
    write_transcript(path + '/' + TRANSCRIPT, recs)
    write_table(path + '/' + TABLE, rws)
    shutil.copyfile(dev + '/' + SIGNATURES, path + '/' + SIGNATURES)
    # C21: a text whose status contradicts its dependency fields, consistent in stream and transcript.
    path = C + '/C21_text_status'
    os.mkdir(path)
    recs = [dict(r) for r in records]
    old = recs[0]['text']
    cut = old.index("' depends on axioms: [")
    recs[0]['text'] = old[:cut] + "' does not depend on any axioms"
    write_stream(path + '/' + STREAM, recs)
    write_transcript(path + '/' + TRANSCRIPT, recs)
    shutil.copyfile(dev + '/' + TABLE, path + '/' + TABLE)
    shutil.copyfile(dev + '/' + SIGNATURES, path + '/' + SIGNATURES)
    print('C20_duplicate_record: record 2 and row 2 appended again as record and row 18; totals rewritten')
    print("C21_text_status: record 0's text set to the no-dependency status in the stream and the transcript, its "
          'three dependency fields kept; totals rewritten')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: make_controls_extra.py DEV')
    main(sys.argv[1])
