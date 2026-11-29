#!/usr/bin/env python3
"""Orchestrator (independent inventory, case-mode fallback): read-only comparison of the fourteen verifier outputs of
this milestone's one production run with the previous milestone's (the toolchain record, the six signature/audit
pairs and the terminal-sliding identity stream), both as COMMITTED at ccf81af0 (the blobs, through `git show`, the
only process this script starts) and as they lie in the working tree; the identity stream read by the session's own
decoder; the placed verifier and the placed driver against the final scratch versions, and the audit script against
its committed blob; and the run's captured output against the previous milestone's, line by line.
Reads the named files only; writes nothing.
usage: python3 -I fourteen_outputs_check.py <captured run output> <final verifier> <final driver>"""
import binascii, datetime, difflib, hashlib, os, re, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
BASE = 'ccf81af043c113bb6f9881f75bd38122aead6e2c'
NEWD = 'docs/m2_independent_inventory_case_mode_fallback_evidence/'
OLDD = 'docs/m2_kernel_identities_empty_directory_guard_evidence/'
STREAM = 'plateau_terminal_sliding_kernel_identities.txt'
NAMES = ['toolchain.txt'] + [p + s for p in ('', 'highways_', 'plateau_', 'plateau_separation_', 'plateau_first_contact_',
         'plateau_terminal_sliding_') for s in ('kernel_axiom_audit.txt', 'theorem_statements.txt')] + [STREAM]
sha = lambda b: hashlib.sha256(b).hexdigest()
rd = lambda p: open(p, 'rb').read()
def blob(path):
    r = subprocess.run(['git', '-C', REPO, 'show', BASE + ':' + path], capture_output=True)
    assert r.returncode == 0, (path, r.stderr[:200])
    return r.stdout
print('time', datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S GMT'))
assert len(NAMES) == 14 and len(set(NAMES)) == 14
listing = sorted(os.listdir(REPO + NEWD))
print('entries of the new evidence directory: %d | the fourteen outputs, nothing else: %s' % (len(listing), listing == sorted(NAMES)))
if listing != sorted(NAMES):
    print('   other entries:', [n for n in listing if n not in NAMES], '| missing:', [n for n in NAMES if n not in listing])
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
for label, placed, final in (('verifier', 'scripts/verify_parity.sh', sys.argv[2]),
                             ('driver (new file)', 'scripts/plateau_terminal_sliding/KernelReference.lean', sys.argv[3])):
    p = rd(REPO + placed)
    print('placed %s: sha256 %s, %d lines | equal to the final scratch version given: %s' % (label, sha(p), p.count(b'\n'), p == rd(final)))
ka = 'scripts/plateau_terminal_sliding/KernelAudit.lean'
print('audit script %s: sha256 %s | equal to its blob at %s: %s' % (ka, sha(rd(REPO + ka)), BASE[:8], rd(REPO + ka) == blob(ka)))
out = rd(sys.argv[1])
ol = out.decode('utf-8', 'replace').splitlines()
print('captured run output: %d bytes, %d lines, sha256 %s | last line %r | Compiled lines %d | lines with warning or error %d' % (
    len(out), len(ol), sha(out), ol[-1], sum(1 for l in ol if l.startswith('Compiled ')), sum(1 for l in ol if re.search(r'warning|error', l))))
inv = [l for l in ol if l.startswith('Independent kernel inventory:')]
print('lines of the independent inventory in the captured output: %d' % len(inv))
for l in inv: print('   %s' % l)
for pat in (r'^Proof-source scan passed for \d+ plateau terminal-sliding Lean files\.$', r'^Kernel dependency audit passed for \d+ plateau terminal-sliding declarations\.$',
            r'^Prepared signatures for \d+ named plateau-terminal-sliding declarations\.$'):
    hits = [l for l in ol if re.match(pat, l)]
    print('   %d line(s): %s' % (len(hits), ' | '.join(hits)))
oldout = blob(OLDD + 'verify_parity_output.txt')
print('captured run output equal to the previous milestone\'s verify_parity_output.txt as committed: %s' % (out == oldout))
if out != oldout:
    b = oldout.decode('utf-8', 'replace').splitlines()
    print('   lines: %d against %d; every line that differs (previous -, this run +):' % (len(ol), len(b)))
    n = 0
    for d in difflib.unified_diff(b, ol, lineterm='', n=0):
        if d.startswith(('---', '+++')): continue
        n += 1
        if n <= 24: print('   %s' % d[:230])
    print('   diff lines (hunk headers included): %d' % n)
