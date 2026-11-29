"""iif_records_concerned_r2.py -- Phase 2 (A/w3): a byte copy of Phase 1's iif_records_concerned.py, changed only in
this docstring and in also reading the pairs that the two labelled faulty producers wrote at stage level (faultystage;
compared with the genuine production pair of prodstage). As in Phase 1:
the records concerned by each labelled derived copy of the record batches `mutants prod`
and `mutants fixture` (W), decoded by THIS script's own decoder (independent of the driver and of the verifier):
for each copy, the stream's records compared with the genuine stream of its source (prodstage or stageall, as each
copy's DERIVED_NOTE.txt names it) -- by position (the first position whose record line differs) and as sets (records
whose line occurs in one stream and not the other), each record decoded into its components, dependencies and text;
and the transcript's first differing byte. Read-only on A/w2; writes one file (mode 'x').
Usage: python3 -I iif_records_concerned.py W OUTFILE"""
import json, os, re, sys

W, OUTF = os.path.realpath(sys.argv[1]), sys.argv[2]
OUT = open(OUTF, 'x', encoding='utf-8')
STREAM = 'plateau_terminal_sliding_kernel_identities.txt'
TRANSCRIPT = 'plateau_terminal_sliding_kernel_axiom_audit.txt'


def say(line=''):
    OUT.write(line + '\n')


def dec_name(enc):
    parts = enc.split('/')
    k = int(parts[0])
    assert len(parts) == k + 1
    out = []
    for p in parts[1:]:
        if p.startswith('s:'):
            out.append(bytes.fromhex(p[2:]).decode('utf-8'))
        else:
            assert p.startswith('n:') and re.fullmatch(r'0|[1-9][0-9]*', p[2:])
            out.append(int(p[2:]))
    return out


def decode_line(line):
    f = line.split(' ')
    try:
        d = int(f[3])
        return dict(index=f[1], name=dec_name(f[2]), deps=[dec_name(x) for x in f[4:4 + d]],
                    text=bytes.fromhex(f[-1]).decode('utf-8'))
    except Exception as e:  # a damaged line is shown raw
        return dict(raw=line[:300], error=repr(e))


def show(rec):
    return json.dumps(rec, ensure_ascii=True)


def records(data):
    try:
        lines = data.decode('ascii').split('\n')
    except UnicodeDecodeError:
        return None
    return [l for l in lines[1:] if l.startswith('D ')]


stage = os.path.join(W, 'stage')
prodstage = sorted(os.path.join(stage, s) for s in os.listdir(stage) if s.startswith('prodstage_'))
work = []
for group_prefix in ('mutants_prod_', 'mutants_fixture_'):
    for g in sorted(g for g in os.listdir(os.path.join(W, 'derived')) if g.startswith(group_prefix)):
        rows = json.load(open(os.path.join(W, 'derived', g, 'results.json'), encoding='utf-8'))
        work.append((g, [(row['id'], row['what'], row['folder'], None) for row in rows]))
# Phase 2: the pairs that the labelled faulty producers wrote at stage level (faultystage), against prodstage's pair
for g in sorted(g for g in os.listdir(os.path.join(W, 'derived')) if g.startswith('faultystage_')):
    names = sorted(os.listdir(os.path.join(W, 'derived', g)))
    work.append((g, [(n.split('_')[0], 'the pair written by the labelled faulty producer (' + n + ')',
                      os.path.join(W, 'derived', g, n), prodstage[-1]) for n in names]))
for g, items in work:
    say(f'=== {g} ({len(items)} copies)')
    if True:
        for vid, what, folder, fixed_src in items:
            note = open(os.path.join(folder, 'DERIVED_NOTE.txt'), encoding='utf-8').read()
            m = re.search(r'(/\S+/stage/(?:prodstage|stageall)_\S+?)[ )]', note)
            src = fixed_src or (m.group(1) if m else None)
            say(f'--- {vid}: {what}')
            say(f'    genuine source: {src}')
            if not src or not os.path.isfile(os.path.join(folder, STREAM)):
                say('    (no stream file in the copy, or no genuine source named)')
                continue
            g_s = open(os.path.join(src, STREAM), 'rb').read()
            v_s = open(os.path.join(folder, STREAM), 'rb').read()
            gr, vr = records(g_s), records(v_s)
            if vr is None:
                say('    the copy\'s stream is not ASCII; first differing byte '
                    f'{next((i for i, (a, b) in enumerate(zip(v_s, g_s)) if a != b), min(len(v_s), len(g_s)))}')
                continue
            first = next((i for i in range(max(len(gr), len(vr))) if (gr[i] if i < len(gr) else None)
                          != (vr[i] if i < len(vr) else None)), None)
            say(f'    records: genuine {len(gr)}, copy {len(vr)}; first differing position: {first}')
            if first is not None:
                if first < len(gr):
                    say(f'      genuine at {first}: {show(decode_line(gr[first]))}')
                if first < len(vr):
                    say(f'      copy    at {first}: {show(decode_line(vr[first]))}')
            strip = lambda l: l.split(' ', 2)[2]          # the record without its index
            gs, vs = {strip(l) for l in gr}, {strip(l) for l in vr}
            for l in sorted(gs - vs)[:5]:
                say(f'      only in the genuine stream: {show(decode_line("D x " + l))}')
            for l in sorted(vs - gs)[:5]:
                say(f'      only in the copy:           {show(decode_line("D x " + l))}')
            say(f'      (records only in the genuine stream: {len(gs - vs)}; only in the copy: {len(vs - gs)})')
            if os.path.isfile(os.path.join(folder, TRANSCRIPT)):
                g_t = open(os.path.join(src, TRANSCRIPT), 'rb').read()
                v_t = open(os.path.join(folder, TRANSCRIPT), 'rb').read()
                k = next((i for i, (a, b) in enumerate(zip(v_t, g_t)) if a != b), min(len(v_t), len(g_t)))
                say(f'    transcript: {"identical to the genuine one" if v_t == g_t else f"differs, first at byte {k}"}')
OUT.close()
print('written', OUTF)
