#!/usr/bin/env python3
"""Orchestrator's own reader of a terminal-sliding identity stream (written independently of the verifier's code).
Usage: python3 -I my_stream_check.py <stream> <transcript> <OLD transcript> [show]
Prints: framing facts, the number of distinct identities, how the records' texts relate to the OLD transcript's
records, same-display groups, dependency identities, and (with `show`) every record whose text is not an OLD record."""
import sys, json, binascii
stream, transcript, old = (open(p, 'rb').read() for p in sys.argv[1:4])
show = len(sys.argv) > 4
assert all(b == 10 or 32 <= b <= 126 for b in stream), 'non-ASCII or control byte'
assert stream[-1:] == b'\n'
lines = stream.decode('ascii')[:-1].split('\n')
head, body, tail = lines[0].split(' '), lines[1:-1], lines[-1].split(' ')
assert head[:3] == ['turmite-lean-kernel-identities', '1', 'plateau_terminal_sliding'] and len(head) == 4, head
assert tail[0] == 'end' and len(tail) == 4, tail
N = int(head[3])
def name(field):
    parts = field.split('/')
    assert int(parts[0]) == len(parts) - 1 and str(int(parts[0])) == parts[0], field
    out = []
    for p in parts[1:]:
        kind, _, payload = p.partition(':')
        if kind == 's':
            assert payload == payload.lower() and len(payload) % 2 == 0
            out.append(binascii.unhexlify(payload).decode('utf-8', 'strict'))
        else:
            assert kind == 'n' and payload.isdigit() and str(int(payload)) == payload
            out.append(int(payload))
    return tuple((type(x).__name__, x) for x in out)
recs = []
for i, line in enumerate(body):
    f = line.split(' ')
    assert f[0] == 'D' and f[1] == str(i), (i, f[:2])
    d = int(f[3]); assert len(f) == d + 5, (i, len(f), d)
    recs.append((name(f[2]), [name(x) for x in f[4:4 + d]], binascii.unhexlify(f[-1])))
print('header N = %d | record lines = %d | trailer = %s' % (N, len(body), ' '.join(tail)))
print('trailer totals true: records %s, dependencies %s (%d), text bytes %s (%d)' % (
    int(tail[1]) == len(recs) == N, int(tail[2]) == sum(len(r[1]) for r in recs), sum(len(r[1]) for r in recs),
    int(tail[3]) == sum(len(r[2]) for r in recs), sum(len(r[2]) for r in recs)))
ids = [r[0] for r in recs]
print('distinct declaration identities: %d of %d records' % (len(set(ids)), len(recs)))
print('transcript (%d bytes) == the records\' texts each + LF: %s' % (len(transcript), transcript == b''.join(r[2] + b'\n' for r in recs)))
oldrecs = old.split(b'\n'); assert oldrecs[-1] == b''; oldrecs = oldrecs[:-1]
print('OLD transcript: %d LF-ended records, %d distinct' % (len(oldrecs), len(set(oldrecs))))
texts = [r[2] for r in recs]
inold = [t for t in texts if t in set(oldrecs)]
print('records whose text is an OLD record: %d | in OLD order and complete: %s | records whose text is not: %d' % (
    len(inold), inold == oldrecs, len(texts) - len(inold)))
deps = {}
for r in recs:
    for dep in r[1]: deps[dep] = deps.get(dep, 0) + 1
print('dependency identities used:', {json.dumps([x for _, x in k]): v for k, v in sorted(deps.items(), key=str)})
print('records by number of dependencies:', {k: sum(1 for r in recs if len(r[1]) == k) for k in sorted(set(len(r[1]) for r in recs))})
shapes = {}
for i in ids:
    key = ' '.join(t[0] for t, in [(x,) for x in i]) if False else '%d components, %d numeric' % (len(i), sum(1 for t, _ in i if t == 'int'))
    shapes[key] = shapes.get(key, 0) + 1
print('identity shapes:', shapes)
def display(t):
    q = t.find(b"' do"); q2 = t.find(b"' depends on axioms: [")
    cut = max(t.rfind(b"' does not depend on any axioms"), t.rfind(b"' depends on axioms: ["))
    return t[1:cut]
groups = {}
for r in recs: groups.setdefault(display(r[2]), []).append(r[0])
same = {k: v for k, v in groups.items() if len(v) > 1}
print('display names shared by more than one identity: %d' % len(same))
for k, v in same.items():
    print('   display %s' % json.dumps(k.decode('utf-8')))
    for i in v: print('      identity %s' % json.dumps([x for _, x in i]))
if show:
    print('records whose text is not an OLD record:')
    for r in recs:
        if r[2] not in set(oldrecs):
            print('   %s | deps %s | text %s' % (json.dumps([x for _, x in r[0]]), json.dumps([[x for _, x in dd] for dd in r[1]]), json.dumps(r[2].decode('utf-8'))[:230]))
