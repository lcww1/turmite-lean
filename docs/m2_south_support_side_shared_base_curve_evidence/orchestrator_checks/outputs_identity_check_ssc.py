#!/usr/bin/env python3
"""Orchestrator (ssc, the south support side and the shared base curve): read-only output-identity check of the five
runs of record. (1) The fourteen outputs of the one run of the accepted verifier against the outputs of the previous
run kept in docs/m2_lower_row_separation_equality_case_evidence/ (its root), both as blobs of the parent commit
1084a422 (through `git show`, the only process this script starts) and as they lie in the working tree; the
terminal-sliding identity stream read by the session's own decoder; the verifier, the reference driver and the audit
script against their blobs (this milestone changes none of them); the run's captured output against the previous
one's, line by line. (2) The five outputs of the F2/F3 focused driver's run against that folder's focused_f2_f3/, as
parent blobs and in the working tree. (2b) The five outputs of the top-right-cell focused driver's run against its
focused_top_right_cell/, likewise. (2c) The five outputs of the lower-row-separation focused driver's run against its
focused/, likewise. (3) The five outputs of the new focused driver's run: listing, sizes, digests, and against a
development run if one is given. Reads the named files only; writes nothing.
usage: python3 -I outputs_identity_check_ssc.py <captured verifier output> <F2/F3 run destination> <top-right-cell run destination> <lower-row-separation run destination> <new driver's run destination> [<development run destination>]"""
import binascii, datetime, difflib, hashlib, os, re, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
BASE = '1084a422924579ab3e9b03bb0c242cd0d50d0721'
NEWD = 'docs/m2_south_support_side_shared_base_curve_evidence/'
OLDD = 'docs/m2_lower_row_separation_equality_case_evidence/'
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
for label, placed in (('verifier', 'scripts/verify_parity.sh'),
                      ('reference driver', 'scripts/plateau_terminal_sliding/KernelReference.lean'),
                      ('audit script', 'scripts/plateau_terminal_sliding/KernelAudit.lean')):
    p = rd(REPO + placed)
    print('%s %s: sha256 %s, %d lines | equal to its blob at %s: %s' % (label, placed, sha(p), p.count(b'\n'), BASE[:8], p == blob(placed)))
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
print('captured run output equal to the previous run\'s verify_parity_output.txt as a parent blob: %s' % (out == oldout))
if out != oldout:
    b = oldout.decode('utf-8', 'replace').splitlines()
    print('   lines: %d against %d; every line that differs (previous -, this run +):' % (len(ol), len(b)))
    n = 0
    for d in difflib.unified_diff(b, ol, lineterm='', n=0):
        if d.startswith(('---', '+++')): continue
        n += 1
        if n <= 24: print('   %s' % d[:230])
    print('   diff lines (hunk headers included): %d' % n)

# ---- (2) the five outputs of the F2/F3 focused driver's run of record
F23 = OLDD + 'focused_f2_f3/'
FIVE = ['toolchain.txt'] + ['plateau_slide_failure_' + s for s in ('kernel_axiom_audit.txt', 'kernel_declarations.txt', 'kernel_identities.txt', 'theorem_statements.txt')]
d2 = sys.argv[2].rstrip('/') + '/'
l2 = sorted(os.listdir(d2))
print('\nF2/F3 run destination %s: entries %d | the five outputs, nothing else: %s' % (d2, len(l2), l2 == sorted(FIVE)))
sc = sw = 0
for n in FIVE:
    a, c, w = rd(d2 + n), blob(F23 + n), rd(REPO + F23 + n)
    sc += a == c; sw += a == w
    print('%-9s vs parent blob | %-9s vs working tree | %s  %8d bytes  mode %o  %s' % (
        'identical' if a == c else 'DIFFERS', 'identical' if a == w else 'DIFFERS', sha(a), len(a), os.lstat(d2 + n).st_mode & 0o7777, n))
print('F2/F3 outputs identical to %s as blobs of %s: %d of %d | as in the working tree: %d of %d' % (F23, BASE[:8], sc, len(FIVE), sw, len(FIVE)))
for placed in ('scripts/plateau_slide_failure/' + x for x in ('KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'expected_theorem_statements.txt', 'verify_plateau_slide_failure.sh')):
    p = rd(REPO + placed)
    print('%s: sha256 %s | equal to its blob at %s: %s' % (placed, sha(p), BASE[:8], p == blob(placed)))
# ---- (2b) the five outputs of the top-right-cell focused driver's run of record
TRC = OLDD + 'focused_top_right_cell/'
TRCFIVE = ['toolchain.txt'] + ['plateau_top_right_cell_' + s for s in ('kernel_axiom_audit.txt', 'kernel_declarations.txt', 'kernel_identities.txt', 'theorem_statements.txt')]
dt = sys.argv[3].rstrip('/') + '/'
lt = sorted(os.listdir(dt))
print('\ntop-right-cell run destination %s: entries %d | the five outputs, nothing else: %s' % (dt, len(lt), lt == sorted(TRCFIVE)))
tc = tw = 0
for n in TRCFIVE:
    a, c, w = rd(dt + n), blob(TRC + n), rd(REPO + TRC + n)
    tc += a == c; tw += a == w
    print('%-9s vs parent blob | %-9s vs working tree | %s  %8d bytes  mode %o  %s' % (
        'identical' if a == c else 'DIFFERS', 'identical' if a == w else 'DIFFERS', sha(a), len(a), os.lstat(dt + n).st_mode & 0o7777, n))
print('top-right-cell outputs identical to %s as blobs of %s: %d of %d | as in the working tree: %d of %d' % (TRC, BASE[:8], tc, len(TRCFIVE), tw, len(TRCFIVE)))
for placed in ('scripts/plateau_top_right_cell/' + x for x in ('KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'expected_theorem_statements.txt', 'verify_plateau_top_right_cell.sh')):
    p = rd(REPO + placed)
    print('%s: sha256 %s | equal to its blob at %s: %s' % (placed, sha(p), BASE[:8], p == blob(placed)))
# ---- (2c) the five outputs of the lower-row-separation focused driver's run of record
LRS = OLDD + 'focused/'
LRSFIVE = ['toolchain.txt'] + ['plateau_lower_row_separation_' + s for s in ('kernel_axiom_audit.txt', 'kernel_declarations.txt', 'kernel_identities.txt', 'theorem_statements.txt')]
dl = sys.argv[4].rstrip('/') + '/'
ll = sorted(os.listdir(dl))
print('\nlower-row-separation run destination %s: entries %d | the five outputs, nothing else: %s' % (dl, len(ll), ll == sorted(LRSFIVE)))
lc = lw = 0
for n in LRSFIVE:
    a, c, w = rd(dl + n), blob(LRS + n), rd(REPO + LRS + n)
    lc += a == c; lw += a == w
    print('%-9s vs parent blob | %-9s vs working tree | %s  %8d bytes  mode %o  %s' % (
        'identical' if a == c else 'DIFFERS', 'identical' if a == w else 'DIFFERS', sha(a), len(a), os.lstat(dl + n).st_mode & 0o7777, n))
print('lower-row-separation outputs identical to %s as blobs of %s: %d of %d | as in the working tree: %d of %d' % (LRS, BASE[:8], lc, len(LRSFIVE), lw, len(LRSFIVE)))
for placed in ('scripts/plateau_lower_row_separation/' + x for x in ('KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'expected_theorem_statements.txt', 'verify_plateau_lower_row_separation.sh')):
    p = rd(REPO + placed)
    print('%s: sha256 %s | equal to its blob at %s: %s' % (placed, sha(p), BASE[:8], p == blob(placed)))
# ---- (3) the five outputs of the new focused driver's run of record
NEWFIVE = ['toolchain.txt'] + ['plateau_south_support_side_' + s for s in ('kernel_axiom_audit.txt', 'kernel_declarations.txt', 'kernel_identities.txt', 'theorem_statements.txt')]
d3 = sys.argv[5].rstrip('/') + '/'
l3 = sorted(os.listdir(d3))
print('\nnew driver run destination %s: entries %d | the five outputs, nothing else: %s' % (d3, len(l3), l3 == sorted(NEWFIVE)))
dev = (sys.argv[6].rstrip('/') + '/') if len(sys.argv) > 6 else None
for n in NEWFIVE:
    a = rd(d3 + n)
    print('%s  %8d bytes  mode %o  %s%s' % (sha(a), len(a), os.lstat(d3 + n).st_mode & 0o7777, n,
          '' if dev is None else ('  | development run: ' + ('identical' if rd(dev + n) == a else 'DIFFERS'))))
print('toolchain.txt of the five runs equal: %s' % (rd(REPO + NEWD + 'toolchain.txt') == rd(d2 + 'toolchain.txt') == rd(dt + 'toolchain.txt') == rd(dl + 'toolchain.txt') == rd(d3 + 'toolchain.txt')))
exp = rd(REPO + 'scripts/plateau_south_support_side/expected_theorem_statements.txt')
print('captured new signatures equal scripts/plateau_south_support_side/expected_theorem_statements.txt byte for byte: %s' % (rd(d3 + 'plateau_south_support_side_theorem_statements.txt') == exp))
