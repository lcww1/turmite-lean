#!/usr/bin/env python3
"""Orchestrator (kernel identities, empty-directory guard): read-only comparison of the thirteen historical verifier
outputs of this milestone's one production run with the previous milestone's, both as COMMITTED at 06fc1f00 (the
blobs, through `git show`, the only process this script starts) and as they lie in the working tree; the identity
stream read by the session's own decoder; the two placed files against the final scratch versions; and the run's
captured output against the previous milestone's. Reads the named files only; writes nothing.
usage: python3 -I thirteen_outputs_check.py <captured run output> <final verifier> <final inventory script>"""
import binascii, datetime, hashlib, os, re, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
BASE = '06fc1f001bd232dd2ffccab1822e9a680baa9cd0'
NEWD = 'docs/m2_kernel_identities_empty_directory_guard_evidence/'
OLDD = 'docs/m2_audit_names_guard_identity_anchor_e_evidence/'
NAMES = ['toolchain.txt'] + [p + s for p in ('', 'highways_', 'plateau_', 'plateau_separation_', 'plateau_first_contact_',
         'plateau_terminal_sliding_') for s in ('kernel_axiom_audit.txt', 'theorem_statements.txt')]
STREAM = 'plateau_terminal_sliding_kernel_identities.txt'
sha = lambda b: hashlib.sha256(b).hexdigest()
rd = lambda p: open(p, 'rb').read()
def blob(path):
    r = subprocess.run(['git', '-C', REPO, 'show', BASE + ':' + path], capture_output=True)
    assert r.returncode == 0, (path, r.stderr[:200])
    return r.stdout
print('time', datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S GMT'))
listing = sorted(os.listdir(REPO + NEWD))
print('entries of the new evidence directory: %d | the thirteen and the stream, nothing else: %s' % (
    len(listing), listing == sorted(NAMES + [STREAM])))
if listing != sorted(NAMES + [STREAM]):
    print('   other entries:', [n for n in listing if n not in NAMES + [STREAM]], '| missing:', [n for n in NAMES + [STREAM] if n not in listing])
same_c = same_w = 0
for n in NAMES:
    a, c, w = rd(REPO + NEWD + n), blob(OLDD + n), rd(REPO + OLDD + n)
    same_c += a == c; same_w += a == w
    print('%-9s vs commit | %-9s vs working tree | %s  %8d bytes  %s' % (
        'identical' if a == c else 'DIFFERS', 'identical' if a == w else 'DIFFERS', sha(a), len(a), n))
print('outputs identical to %s as committed at %s: %d of %d | as in the working tree: %d of %d' % (
    OLDD, BASE[:8], same_c, len(NAMES), same_w, len(NAMES)))
# the identity stream, by the session's own decoder
stream, transcript = rd(REPO + NEWD + STREAM), rd(REPO + NEWD + 'plateau_terminal_sliding_kernel_axiom_audit.txt')
assert all(b == 10 or 32 <= b <= 126 for b in stream) and stream.endswith(b'\n')
lines = stream.decode('ascii')[:-1].split('\n')
head, body, tail = lines[0].split(' '), lines[1:-1], lines[-1].split(' ')
assert head[:3] == ['turmite-lean-kernel-identities', '1', 'plateau_terminal_sliding'] and len(head) == 4 and tail[0] == 'end' and len(tail) == 4
def name(field):
    parts = field.split('/')
    assert str(len(parts) - 1) == parts[0], field
    out = []
    for p in parts[1:]:
        kind, _, payload = p.partition(':')
        if kind == 's':
            assert payload == payload.lower() and len(payload) % 2 == 0
            out.append(('s', binascii.unhexlify(payload).decode('utf-8', 'strict')))
        else:
            assert kind == 'n' and payload.isdigit() and str(int(payload)) == payload
            out.append(('n', int(payload)))
    return tuple(out)
recs = []
for i, line in enumerate(body):
    f = line.split(' ')
    assert f[0] == 'D' and f[1] == str(i) and len(f) == int(f[3]) + 5, (i, f[:4])
    recs.append((name(f[2]), [name(x) for x in f[4:-1]], binascii.unhexlify(f[-1])))
ids = [r[0] for r in recs]
print('identity stream: %d bytes, sha256 %s' % (len(stream), sha(stream)))
print('identity stream: header N = %s | records %d | distinct declaration identities %d | trailer %s (true: %s)' % (
    head[3], len(recs), len(set(ids)), ' '.join(tail),
    [int(x) for x in tail[1:]] == [len(recs), sum(len(r[1]) for r in recs), sum(len(r[2]) for r in recs)]))
print('transcript == the records\' texts each followed by one LF: %s' % (transcript == b''.join(r[2] + b'\n' for r in recs)))
deps = {}
for r in recs:
    for d in r[1]: deps[d] = deps.get(d, 0) + 1
print('dependency identities and their counts:', sorted(('.'.join(str(x) for _, x in k), [t for t, _ in k], v) for k, v in deps.items()))
targets = ('shifted_data_iff_record shifted_record_iff shifted_data_iff mask_avoids_K2_iff shifted_data_iff_K2 mask_companion_in_piDom '
           'original_mask_avoids_K2 contact_cell_on_companion pi_witness avoidance_fails_at_tau_minus_two exchange_decisions_opposite '
           'F1_witness F0_witness shifted_data_ne_at_tau_minus_two shifted_data_ne_at_tau_minus_one shifted_data_ne_at_tau '
           'shifted_data_ne_at_tau_plus_one four_differences three_record_differences two_step_slide_iff slide_requires_five '
           'returnMask_shift firstSinglePass_shift firstSinglePass_shift_two slide_package terminal_alternatives '
           'terminal_chain_of_first terminal_sliding').split()
base = (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauTerminalSliding'))
print('required targets: %d names | present as four-component identities: %d' % (len(targets), sum(1 for t in targets if base + (('s', t),) in set(ids))))
print('identities with a numeric component: %d | with the first component _private: %d | by number of components: %s' % (
    sum(1 for i in ids if any(t == 'n' for t, _ in i)), sum(1 for i in ids if i and i[0] == ('s', '_private')),
    {k: sum(1 for i in ids if len(i) == k) for k in sorted(set(len(i) for i in ids))}))
st = rd(REPO + NEWD + 'plateau_terminal_sliding_theorem_statements.txt').decode('utf-8').splitlines()
print('terminal-sliding signature blocks: %d' % sum(1 for l in st if re.match(r'^@?TurmiteLean\.', l)))
for label, placed, final in (('verifier', 'scripts/verify_parity.sh', sys.argv[2]), ('inventory script', 'scripts/plateau_terminal_sliding/KernelAudit.lean', sys.argv[3])):
    p = rd(REPO + placed)
    print('placed %s: sha256 %s, %d lines | equal to the final scratch version given: %s' % (label, sha(p), p.count(b'\n'), p == rd(final)))
out = rd(sys.argv[1])
ol = out.decode('utf-8', 'replace').splitlines()
print('captured run output: %d bytes, %d lines, sha256 %s | last line %r | Compiled lines %d | lines with warning or error %d' % (
    len(out), len(ol), sha(out), ol[-1], sum(1 for l in ol if l.startswith('Compiled ')), sum(1 for l in ol if re.search(r'warning|error', l))))
oldout = blob(OLDD + 'verify_parity_output.txt')
print('captured run output equal to the previous milestone\'s verify_parity_output.txt as committed: %s' % (out == oldout))
if out != oldout:
    a, b = ol, oldout.decode('utf-8', 'replace').splitlines()
    diff = [(i + 1, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y]
    print('   lines: %d against %d | differing lines among the common ones: %d' % (len(a), len(b), len(diff)))
    for i, x, y in diff[:6]: print('   line %d: %r | previous: %r' % (i, x[:150], y[:150]))
