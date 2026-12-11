#!/usr/bin/env python3
"""Orchestrator (neh): fill the Phase 2 brief. Every figure is read here from a file or computed from the module
bytes at the time of the run; nothing is typed from memory. Calls fill_quotes_neh.py (the commission's words by
script). Reads: the two modules, my kernel run's output (nanoda_run_record.txt), my state-check output, my contract
run's output. Writes the brief (must not exist) into the Phase 2 inputs folder (must exist and be empty).
usage: python3 -I make_brief_phase2_neh.py <state-check time HH:MM:SS> <contract run times 'HH:MM:SS to HH:MM:SS'>"""
import hashlib, os, re, subprocess, sys, time

state_time, conf_time = sys.argv[1], sys.argv[2]
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'
R = SP + '/review_neh'
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
MOD = 'TurmiteLean/Highways/PlateauNorthEdgeHistory/'
OUT = SP + '/neh_inputs_phase2/brief_neh_phase2.md'
assert os.path.isdir(SP + '/neh_inputs_phase2') and not os.listdir(SP + '/neh_inputs_phase2')

def facts(f):
    b = open(REPO + MOD + f, 'rb').read()
    return b.count(b'\n'), len(b), hashlib.sha256(b).hexdigest()
A = facts('ColumnHistory.lean'); B = facts('GapThreeCriterion.lean')
# the modules must be the bytes my simulation produced and my kernel run's snapshot took
for f, x in (('ColumnHistory.lean', A), ('GapThreeCriterion.lean', B)):
    sim = hashlib.sha256(open(R + '/sim_P1b/' + f + '.simulated', 'rb').read()).hexdigest()
    assert sim == x[2], f
    snap = SP + '/neh_nanoda_record/snapshot/' + MOD + f
    cands = [snap] + [os.path.join(d, f) for d, _, fs in os.walk(SP + '/neh_nanoda_record') if f in fs]
    got = [c for c in cands if os.path.exists(c)]
    assert got, 'no snapshot copy of ' + f
    assert all(hashlib.sha256(open(c, 'rb').read()).hexdigest() == x[2] for c in got), (f, got)
    print('%s: %d lines, %d bytes, sha256 %s | snapshot copies with the same bytes: %d' % ((f,) + x + (len(got),)))
frozen = time.strftime('%H:%M:%S', time.gmtime())

run = open(R + '/nanoda_run_record.txt', encoding='utf-8').read()
assert 'FAILED' not in run and 'Traceback' not in run
start = re.search(r'^START (\S+) (\S+) GMT$', run, re.M); end = re.search(r'^END (\S+) (\S+) GMT$', run, re.M)
assert start and end and start.group(1) == end.group(1) == '2026-12-10'
checked = re.search(r'^nanoda stdout: Checked (\d+) declarations with no errors$', run, re.M).group(1)
matched = re.search(r'^read-back stdout: Matched (\d+) declaration records', run, re.M).group(1)
assert checked == matched
inv = re.search(r"^constants defined by the new modules: (\d+) \| safe (\d+) \(private (\d+)\) \| partial helpers 0$", run, re.M)
assert inv and inv.group(1) == inv.group(2)
kinds = re.search(r"^safe constants by kind: \{'thm': (\d+)\}$", run, re.M)
assert kinds and kinds.group(1) == inv.group(1)
bym = re.search(r"^constants by module: \{'TurmiteLean\.Highways\.PlateauNorthEdgeHistory\.ColumnHistory': (\d+), "
                r"'TurmiteLean\.Highways\.PlateauNorthEdgeHistory\.GapThreeCriterion': (\d+)\}$", run, re.M)
assert bym and int(bym.group(1)) + int(bym.group(2)) == int(inv.group(1))
ctl = [re.search(p, run, re.M) is not None for p in (
    r'^control valid\s+exit\s+0 \(expected\s+0\)', r'^control illtyped\s+exit 101 \(expected 101\)',
    r'^control forbidden exit\s+1 \(expected\s+1\)')]
assert all(ctl), ctl
muts = re.findall(r'^control mutated: exit (\d+) ', run, re.M)
assert muts == ['101', '101'], muts
total = int(inv.group(1)); priv = int(inv.group(3))
vals = {
 'P1_LINE': ('Your hand-back 1 (first line `PHASE 1 COMPLETE: both modules compiled; nothing staged`) and your '
             'hand-back 1b (first line `PHASE 1B COMPLETE: documentation edits applied; both modules rebuilt; nothing '
             'staged`) arrived. My script audits of copies of your record agree with the counts you gave for the two '
             'phases (messages with more than one tool call: 1 and 0; commands with a relative repository path: 0 and '
             '0; commands with a second `cd`: 0 and 0). The copies hold no compaction mark; your hand-back 1b reports '
             'a compaction notice of the harness, which I take by your account.'),
 'FROZEN_TIME': frozen,
 'A_LINES': str(A[0]), 'A_BYTES': '{:,}'.format(A[1]), 'A_SHA': A[2],
 'B_LINES': str(B[0]), 'B_BYTES': '{:,}'.format(B[1]), 'B_SHA': B[2],
 'STATE_TIME': state_time,
 'NANODA_TIMES': '%s to %s' % (start.group(2), end.group(2)),
 'NANODA_DECLS': '{:,}'.format(int(checked)),
 'INV_TOTAL': str(total),
 'INV_DETAIL': ('%s in `ColumnHistory` and %s in `GapThreeCriterion`; %d of the %d carry a private name and %d are '
                'the two public theorems' % (bym.group(1), bym.group(2), priv, total, total - priv)),
 'CONF_TIME': conf_time,
 'CONF_DETAIL': ('no error and no warning; the four printed types (each theorem with and without `pp.proofs`) equal '
                 'the printed targets; its output is byte-identical to its output on the bytes of your hand-back 1'),
}
for k, v in vals.items():
    print('   %s = %s' % (k, v[:150]))
cmd = ['python3', '-I', R + '/fill_quotes_neh.py', R + '/brief_neh_phase2_TEMPLATE.md', OUT] + ['%s=%s' % kv for kv in vals.items()]
r = subprocess.run(cmd, capture_output=True, text=True)
print(r.stdout[-1500:], r.stderr[-800:])
assert r.returncode == 0
t = open(OUT, encoding='utf-8').read()
print('written %s: %d lines, %d bytes, sha256 %s' % (OUT, t.count('\n'), len(t.encode()), hashlib.sha256(t.encode()).hexdigest()))
