#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): read-only output-identity check of the
nine runs of record. (1) The fourteen outputs of the one run of the accepted verifier (made in the disposable
checkout) against the outputs of the previous run kept in
docs/m2_north_edge_history_shortest_gap_evidence/ (its root), both as blobs of the parent commit
a3d09ee7 (through `git show`, the only process this script starts) and as they lie in the repository's working tree;
the terminal-sliding identity stream read by the session's own decoder; the verifier, the reference driver and the
audit script, in the repository and in the checkout, against their blobs (this milestone changes none of them); the
run's captured output against the previous one's, line by line. (2) The five outputs of each of the SEVEN inherited
focused drivers' runs against that folder's focused_f2_f3/, focused_top_right_cell/, focused_lower_row_separation/,
focused_south_support_side/, focused_first_contact_visit_count/, focused_all_gap_sharing/ and focused/, as parent blobs and in the working tree, and each driver's five files
against their blobs. (3) The five outputs of the new focused driver's run: listing, sizes, digests, against a
development run if one is given, and its captured signatures against the expected file. Reads the named files only;
writes nothing.
usage: python3 -I outputs_identity_check_lvs.py <captured verifier output> <verifier destination> <F2/F3 run destination> <top-right-cell run destination> <lower-row-separation run destination> <south-support-side run destination> <first-contact-visit-count run destination> <all-gap-sharing run destination> <north-edge-history run destination> <new driver's run destination> [<development run destination>]"""
import binascii, datetime, difflib, hashlib, os, re, subprocess, sys
assert len(sys.argv) in (11, 12), __doc__
REPO = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
CK = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs_checkout/'
BASE = 'a3d09ee7552b9c49e2bb9e47fb9b5db48547c471'
OLDD = 'docs/m2_north_edge_history_shortest_gap_evidence/'
STREAM = 'plateau_terminal_sliding_kernel_identities.txt'
NAMES = ['toolchain.txt'] + [p + s for p in ('', 'highways_', 'plateau_', 'plateau_separation_', 'plateau_first_contact_',
         'plateau_terminal_sliding_') for s in ('kernel_axiom_audit.txt', 'theorem_statements.txt')] + [STREAM]
ENDS = ('kernel_axiom_audit.txt', 'kernel_declarations.txt', 'kernel_identities.txt', 'theorem_statements.txt')
DRV = ('KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'expected_theorem_statements.txt')
sha = lambda b: hashlib.sha256(b).hexdigest()
rd = lambda p: open(p, 'rb').read()
def blob(path):
    r = subprocess.run(['git', '-C', REPO, 'show', BASE + ':' + path], capture_output=True)
    assert r.returncode == 0, (path, r.stderr[:200])
    return r.stdout
print('time', datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S GMT'))
assert len(NAMES) == 14 and len(set(NAMES)) == 14
PD = sys.argv[2].rstrip('/') + '/'
listing = sorted(os.listdir(PD))
print('verifier destination %s' % PD)
print('its entries: %d | the fourteen outputs, nothing else: %s' % (len(listing), listing == sorted(NAMES)))
if listing != sorted(NAMES):
    print('   other entries:', [n for n in listing if n not in NAMES], '| missing:', [n for n in NAMES if n not in listing])
same_c = same_w = 0
for n in NAMES:
    a, c, w = rd(PD + n), blob(OLDD + n), rd(REPO + OLDD + n)
    same_c += a == c; same_w += a == w
    print('%-9s vs parent blob | %-9s vs working tree | %s  %8d bytes  mode %o  %s' % (
        'identical' if a == c else 'DIFFERS', 'identical' if a == w else 'DIFFERS', sha(a), len(a), os.lstat(PD + n).st_mode & 0o7777, n))
print('verifier outputs identical to %s as blobs of %s: %d of %d | as in the working tree: %d of %d' % (
    OLDD, BASE[:8], same_c, len(NAMES), same_w, len(NAMES)))
# the identity stream, by the session's own decoder
stream, transcript = rd(PD + STREAM), rd(PD + 'plateau_terminal_sliding_kernel_axiom_audit.txt')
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
st = rd(PD + 'plateau_terminal_sliding_theorem_statements.txt').decode('utf-8').splitlines()
print('terminal-sliding signature blocks: %d' % sum(1 for l in st if re.match(r'^@?TurmiteLean\.', l)))
for label, placed in (('verifier', 'scripts/verify_parity.sh'),
                      ('reference driver', 'scripts/plateau_terminal_sliding/KernelReference.lean'),
                      ('audit script', 'scripts/plateau_terminal_sliding/KernelAudit.lean')):
    p, q, b = rd(REPO + placed), rd(CK + placed), blob(placed)
    print('%s %s: sha256 %s, %d lines | the repository\'s file equal to its blob at %s: %s | the checkout\'s file equal to that blob: %s' % (
        label, placed, sha(p), p.count(b'\n'), BASE[:8], p == b, q == b))
out = rd(sys.argv[1])
ol = out.decode('utf-8', 'replace').splitlines()
print('captured run output: %d bytes, %d lines, sha256 %s | last line %r | Compiled lines %d | lines with warning or error %d' % (
    len(out), len(ol), sha(out), ol[-1], sum(1 for l in ol if l.startswith('Compiled ')), sum(1 for l in ol if re.search(r'warning|error', l, re.I))))
print('captured run output: lines by Lake\'s job verb: %s' % {v: sum(1 for l in ol if re.match(r'^\S+ \[\d+/\d+\] ' + v + ' ', l)) for v in ('Built', 'Replayed', 'Building', 'Ran')})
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
        if n <= 40: print('   %s' % d[:230])
    print('   diff lines (hunk headers included): %d' % n)

# ---- (2) the five outputs of each inherited focused driver's run of record
RUNS = (('F2/F3', 3, 'focused_f2_f3/', 'plateau_slide_failure'),
        ('top-right-cell', 4, 'focused_top_right_cell/', 'plateau_top_right_cell'),
        ('lower-row-separation', 5, 'focused_lower_row_separation/', 'plateau_lower_row_separation'),
        ('south-support-side', 6, 'focused_south_support_side/', 'plateau_south_support_side'),
        ('first-contact-visit-count', 7, 'focused_first_contact_visit_count/', 'plateau_first_contact_visit_count'),
        ('all-gap-sharing', 8, 'focused_all_gap_sharing/', 'plateau_all_gap_sharing'),
        ('north-edge-history', 9, 'focused/', 'plateau_north_edge_history'))
tool = [rd(PD + 'toolchain.txt')]
for label, k, sub, stem in RUNS:
    old = OLDD + sub
    five = ['toolchain.txt'] + [stem + '_' + s for s in ENDS]
    d = sys.argv[k].rstrip('/') + '/'
    l = sorted(os.listdir(d))
    print('\n%s run destination %s: entries %d | the five outputs, nothing else: %s' % (label, d, len(l), l == sorted(five)))
    sc = sw = 0
    for n in five:
        a, c, w = rd(d + n), blob(old + n), rd(REPO + old + n)
        sc += a == c; sw += a == w
        print('%-9s vs parent blob | %-9s vs working tree | %s  %8d bytes  mode %o  %s' % (
            'identical' if a == c else 'DIFFERS', 'identical' if a == w else 'DIFFERS', sha(a), len(a), os.lstat(d + n).st_mode & 0o7777, n))
    print('%s outputs identical to %s as blobs of %s: %d of %d | as in the working tree: %d of %d' % (label, old, BASE[:8], sc, len(five), sw, len(five)))
    for placed in ['scripts/%s/%s' % (stem, x) for x in DRV] + ['scripts/%s/verify_%s.sh' % (stem, stem)]:
        p = rd(REPO + placed)
        print('%s: sha256 %s | equal to its blob at %s: %s' % (placed, sha(p), BASE[:8], p == blob(placed)))
    tool.append(rd(d + 'toolchain.txt'))
# ---- (3) the five outputs of the new focused driver's run of record
STEM = 'plateau_last_visit_support_arcs'
newfive = ['toolchain.txt'] + [STEM + '_' + s for s in ENDS]
d3 = sys.argv[10].rstrip('/') + '/'
l3 = sorted(os.listdir(d3))
print('\nnew driver run destination %s: entries %d | the five outputs, nothing else: %s' % (d3, len(l3), l3 == sorted(newfive)))
dev = (sys.argv[11].rstrip('/') + '/') if len(sys.argv) > 11 else None
for n in newfive:
    a = rd(d3 + n)
    print('%s  %8d bytes  mode %o  %s%s' % (sha(a), len(a), os.lstat(d3 + n).st_mode & 0o7777, n,
          '' if dev is None else ('  | development run: ' + ('identical' if rd(dev + n) == a else 'DIFFERS'))))
tool.append(rd(d3 + 'toolchain.txt'))
print('toolchain.txt of the nine destinations equal: %s (%d compared) | its text: %r' % (all(t == tool[0] for t in tool), len(tool), tool[0].decode('utf-8', 'replace')))
exp = rd(REPO + 'scripts/%s/expected_theorem_statements.txt' % STEM)
print('captured new signatures equal scripts/%s/expected_theorem_statements.txt byte for byte: %s' % (STEM, rd(d3 + STEM + '_theorem_statements.txt') == exp))
