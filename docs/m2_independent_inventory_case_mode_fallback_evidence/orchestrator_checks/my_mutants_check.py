#!/usr/bin/env python3
"""Orchestrator's own check of the labelled evidence copies of Phase 1 (written independently of the subagent's
scripts and of the verifier's code; read-only).
For each labelled copy it (a) decodes the identity stream with the orchestrator's own reader, (b) says how the pair
differs from the genuine pair of its environment, record by record and byte by byte, (c) says whether the pair is
internally consistent (indices, totals, distinct identities, transcript = texts + LF, dependencies within the
allowlist, status text agreeing with the dependencies), and (d) for the production-environment copies runs the
PARENT's final block (lines 335-576 of the verifier as committed at ccf81af0, extracted here from the OPEN copy)
with EVIDENCE = that copy and the repository as working directory (the block only reads).
usage: python3 -I my_mutants_check.py <OPEN parent verifier> <REPO> <genuine production dir> <genuine fixture dir>
       <label>=<env: prod|fix>=<dir> ..."""
import binascii, json, os, subprocess, sys

S = 'plateau_terminal_sliding_kernel_identities.txt'
T = 'plateau_terminal_sliding_kernel_axiom_audit.txt'
ALLOW = {(('str', 'propext'),): 'propext', (('str', 'Classical'), ('str', 'choice')): 'Classical.choice',
         (('str', 'Quot'), ('str', 'sound')): 'Quot.sound'}

def name(field):
    parts = field.split('/')
    assert str(int(parts[0])) == parts[0] and int(parts[0]) == len(parts) - 1, field
    out = []
    for p in parts[1:]:
        kind, _, payload = p.partition(':')
        if kind == 's':
            assert payload == payload.lower() and len(payload) % 2 == 0, field
            out.append(('str', binascii.unhexlify(payload).decode('utf-8', 'strict')))
        else:
            assert kind == 'n' and payload.isdigit() and str(int(payload)) == payload, field
            out.append(('int', int(payload)))
    return tuple(out)

def show(n):
    return json.dumps([x for _, x in n], ensure_ascii=True)

def read(d):
    stream = open(os.path.join(d, S), 'rb').read()
    transcript = open(os.path.join(d, T), 'rb').read()
    assert all(b == 10 or 32 <= b <= 126 for b in stream) and stream[-1:] == b'\n'
    lines = stream.decode('ascii')[:-1].split('\n')
    head, body, tail = lines[0].split(' '), lines[1:-1], lines[-1].split(' ')
    assert head[:3] == ['turmite-lean-kernel-identities', '1', 'plateau_terminal_sliding'] and len(head) == 4
    assert tail[0] == 'end' and len(tail) == 4
    recs = []
    for line in body:
        f = line.split(' ')
        assert f[0] == 'D', f[:2]
        d_ = int(f[3]); assert len(f) == d_ + 5
        recs.append({'index': f[1], 'id': name(f[2]), 'deps': [name(x) for x in f[4:4 + d_]],
                     'text': binascii.unhexlify(f[-1]), 'line': line})
    return {'stream': stream, 'transcript': transcript, 'N': int(head[3]), 'tail': tail, 'recs': recs}

def consistent(p):
    r = p['recs']
    facts = {
        'indices 0..N-1': [x['index'] for x in r] == [str(i) for i in range(len(r))],
        'header N = record lines': p['N'] == len(r),
        'trailer totals true': p['tail'][1:] == [str(len(r)), str(sum(len(x['deps']) for x in r)),
                                                  str(sum(len(x['text']) for x in r))],
        'identities distinct': len({x['id'] for x in r}) == len(r),
        'transcript = texts + LF': p['transcript'] == b''.join(x['text'] + b'\n' for x in r),
        'dependencies within the allowlist': all(d in ALLOW for x in r for d in x['deps']),
    }
    ok_status = True
    for x in r:
        if not all(d in ALLOW for d in x['deps']):
            continue
        want = (b"' does not depend on any axioms" if not x['deps'] else
                b"' depends on axioms: [" + ', '.join(ALLOW[d] for d in x['deps']).encode() + b']')
        ok_status = ok_status and x['text'].endswith(want)
    facts['status text agrees with the dependencies'] = ok_status
    return facts

def describe(label, p, g):
    print('=== %s' % label)
    sa, sb = p['stream'], g['stream']
    if len(sa) == len(sb):
        diff = [i for i in range(len(sa)) if sa[i] != sb[i]]
        print('   stream: %d bytes, the genuine %d; differing bytes: %d%s' % (len(sa), len(sb), len(diff),
              (' (first at offset %d: genuine %r, here %r)' % (diff[0], chr(sb[diff[0]]), chr(sa[diff[0]]))) if diff else ''))
    else:
        print('   stream: %d bytes, the genuine %d' % (len(sa), len(sb)))
    print('   transcript: %d bytes, the genuine %d; identical to the genuine: %s' % (
        len(p['transcript']), len(g['transcript']), p['transcript'] == g['transcript']))
    print('   records: %d, the genuine %d; trailer here %s' % (len(p['recs']), len(g['recs']), ' '.join(p['tail'])))
    gid = [x['id'] for x in g['recs']]; pid = [x['id'] for x in p['recs']]
    lacked = [i for i in gid if i not in set(pid)]; excess = [i for i in pid if i not in set(gid)]
    print('   genuine identities lacking here: %d %s' % (len(lacked), ' '.join(show(i) for i in lacked[:3])))
    print('   identities here that the genuine pair lacks: %d %s' % (len(excess), ' '.join(show(i) for i in excess[:3])))
    print('   same SET of identities: %s | same ORDER of identities: %s' % (set(gid) == set(pid), gid == pid))
    if len(p['recs']) == len(g['recs']):
        for i, (a, b) in enumerate(zip(p['recs'], g['recs'])):
            parts = [k for k in ('id', 'deps', 'text') if a[k] != b[k]]
            if parts:
                print('   position %d differs in: %s' % (i, ', '.join(parts)))
                for k in parts:
                    if k == 'id': print('      identity: genuine %s | here %s' % (show(b['id']), show(a['id'])))
                    if k == 'deps': print('      dependencies: genuine %s | here %s' % ([show(d) for d in b['deps']], [show(d) for d in a['deps']]))
                    if k == 'text': print('      text: genuine %s | here %s' % (json.dumps(b['text'].decode('utf-8'))[:150], json.dumps(a['text'].decode('utf-8'))[:150]))
    else:
        gmap = {x['id']: x for x in g['recs']}
        same_content = all(x['id'] in gmap and x['deps'] == gmap[x['id']]['deps'] and x['text'] == gmap[x['id']]['text'] for x in p['recs'] if x['id'] in gmap)
        print('   every record here whose identity the genuine pair has carries the genuine dependencies and text: %s' % same_content)
    facts = consistent(p)
    print('   internally consistent: %s%s' % (all(facts.values()), '' if all(facts.values()) else ' | NOT: ' + '; '.join(k for k, v in facts.items() if not v)))

def parent_block(open_parent, repo, d):
    lines = open(open_parent, encoding='utf-8').read().split('\n')
    assert lines[334] == 'EVIDENCE="$EVIDENCE" python3 - <<\'PY\'' and lines[575] == 'PY', (lines[334], lines[575])
    block = '\n'.join(lines[335:575]) + '\n'
    env = {'PATH': '/usr/bin:/bin', 'EVIDENCE': d, 'LC_ALL': 'C.UTF-8'}
    r = subprocess.run(['python3', '-I', '-c', block], cwd=repo, env=env, capture_output=True, text=True)
    out = [l for l in r.stdout.split('\n') if 'terminal-sliding' in l or 'terminal_sliding' in l]
    err = r.stderr.strip().split('\n')[-1][:170] if r.stderr.strip() else ''
    print('   PARENT final block (my extraction, lines 336-575), EVIDENCE = this copy, cwd = the repository: exit %d%s%s' % (
        r.returncode, ' | ' + ' | '.join(out) if out else '', ' | last stderr line: ' + err if err else ''))

open_parent, repo, gprod, gfix = sys.argv[1:5]
G = {'prod': read(gprod), 'fix': read(gfix)}
print('genuine production pair: N = %d, consistent: %s | genuine fixture pair: N = %d, consistent: %s' % (
    G['prod']['N'], all(consistent(G['prod']).values()), G['fix']['N'], all(consistent(G['fix']).values())))
print('the genuine production records are among the fixture records, in order: %s' % (
    [x['line'].split(' ', 2)[2] for x in G['prod']['recs']] ==
    [x['line'].split(' ', 2)[2] for x in G['fix']['recs'] if x['id'] in {y['id'] for y in G['prod']['recs']}]))
print('=== genuine production copy (control)'); parent_block(open_parent, repo, gprod)
for spec in sys.argv[5:]:
    label, env, d = spec.split('=', 2)
    p = read(d)
    describe(label, p, G[env])
    if env == 'prod':
        parent_block(open_parent, repo, d)
