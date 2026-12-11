#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): write a snapshot of the session's staging map for the subagent's name check.
usage: python3 -I make_listing_neh.py <ordinal word, e.g. FIRST> <nanoda README source file>
           <FINALV: number of the report's version that is placed, or 0 if not known yet>
           <label of the phase whose inputs hold this listing, e.g. phase5> <out file (must not exist)>
           [<name of a further input file of that phase> ...]
Part 1 is the output of `stage_neh.py listall` as it is now. Part 2 is the plan of `stage_nanoda_neh.py` (run in
check mode inside this process; nothing is written). Part 3 is computed: for every name pattern that the
final-inputs script fills, the names are derived from the files that exist now in the session's review folder; what
does not exist yet is listed apart, with what will make it."""
import contextlib, datetime, glob, io, os, re, runpy, subprocess, sys
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
R = SP + 'review_neh/'
word, nanoda_readme, finalv, phase, out = sys.argv[1:6]
inputs = sys.argv[6:]
assert not os.path.exists(out)
res = subprocess.run([sys.executable, '-I', R + 'stage_neh.py', 'listall'], capture_output=True, text=True)
assert res.returncode == 0, res.stderr
rows = [l for l in res.stdout.split('\n') if '\t' in l]
nyet = sum(1 for l in rows if l.endswith('\tnot written yet'))

argv = sys.argv
sys.argv = [R + 'stage_nanoda_neh.py', 'check', nanoda_readme]
g = {}
real_exit = sys.exit
def catching_exit(*a):
    g.update(sys._getframe(1).f_globals)
    raise SystemExit(*a)
sys.exit = catching_exit
try:
    with contextlib.redirect_stdout(io.StringIO()):
        g.update(runpy.run_path(R + 'stage_nanoda_neh.py', run_name='__main__'))
except SystemExit:
    pass
sys.exit = real_exit
sys.argv = argv
assert 'plan' in g, 'the nanoda plan was not obtained'
names2 = sorted(set(d for _, d in g['plan']) | {'logs/module-build-logs.txt', 'manifests/exports_and_fixtures.sha256'})
assert all(re.match(r'^[A-Za-z0-9_./-]+$', n) for n in names2)

# the state checks after the phases: the pairs <phase>:<n> that make_final_inputs_neh.sh uses by default
# (check_pre_<n>_PRIVATE.txt of the review folder becomes check_after_phase<x>_output.txt)
ck = re.search(r'CK=\(\$\{=CHECKS:-([^}]*)\}\)', open(R + 'make_final_inputs_neh.sh', encoding='utf-8').read()).group(1).split()
state_out = []
for pair in ck:
    ph, n = pair.split(':')
    assert os.path.isfile(R + 'check_pre_%s_PRIVATE.txt' % n), pair
    state_out.append('check_after_phase%s_output.txt' % ph[1:])
stage = sorted(os.path.basename(p) for p in glob.glob(R + 'check_subagent_stage_[0-9]*_output.txt'))
keep = lambda pat: sorted(os.path.basename(p) for p in glob.glob(R + pat)
                          if not os.path.basename(p).endswith('_v%s.txt' % finalv))
mt = keep('main_text_check_output_v[0-9]*.txt') + keep('cite_check_output_v[0-9]*.txt') + keep('decl_cite_check_output_v[0-9]*.txt')
extra = []
src = open(R + 'make_final_inputs_neh.sh', encoding='utf-8').read()
for e in extra:
    assert src.count('$X/' + e) == 1, e
now = datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S GMT')
L = []
L.append("THE SESSION'S STAGING MAP, %s SNAPSHOT (written %s)" % (word, now))
L.append('Part 1: destinations under the evidence folder, TAB, the source file\'s name in the session\'s scratch folders')
L.append('("not written yet" = generated just before the placement: %d of the %d lines). %d lines.' % (nyet, len(rows), len(rows)))
L.append('')
L += rows
L.append('')
L.append("Part 2: the names of the session's planned nanoda/ folder (relative to nanoda/). %d names." % len(names2))
L.append('')
L += names2
L.append('')
L.append("Part 3: what the session's scripts provide beyond the map above (computed by make_listing_neh.py).")
L.append('(a) Under orchestrator_checks/, by name pattern, from files that exist now in the session\'s review folder')
L.append('    (%d names; the checks of the report version that is placed keep the names without `_v<n>` of Part 1):'
         % (len(state_out) + len(stage) + len(mt) + len(extra)))
for n in state_out + stage + mt + extra:
    L.append('orchestrator_checks/' + n)
L.append('(b) Not existing yet; named here with what will make it:')
L.append('orchestrator_checks/check_after_%s_output.txt\tthe session\'s state check after your hand-back of this phase' % phase)
L.append('process/subagent_handback_%s.txt\tthe body of your hand-back of this phase' % phase)
L.append('process/briefs/%s/session_staging_listing.txt\tthis listing' % phase)
for n in inputs:
    L.append('process/briefs/%s/%s\tan input file of this phase' % (phase, n))
L.append('(c) Beyond the evidence folder\'s map:')
L.append('docs/m2_north_edge_history_shortest_gap_report.md\tthe report, a byte copy of your last version')
L.append('MANIFEST.sha256\twritten last, over every file of the milestone except itself')
L.append('process/subagent_staging/left_out.txt\ta byte copy of the list of your last staging tree')
L.append('process/subagent_staging/MANIFEST.txt\ta byte copy of the manifest of your last staging tree')
L.append('process/subagent_staging/stage_map.tsv\ta byte copy of the map of your last staging tree')
L.append('(d) Every file of your last staging tree, at the destination that your map gives it.')
L.append('(e) If a further phase comes before the placement: its inputs folder under process/briefs/, your hand-back of')
L.append('    it and the session\'s state check after it, named as in (b).')
open(out, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
print('written %s: %d lines | part 1 rows %d (not written yet %d) | part 2 names %d | part 3(a) names %d'
      % (out.replace(SP, 'SP/'), len(L), len(rows), nyet, len(names2), len(state_out) + len(stage) + len(mt) + len(extra)))
print('longest line:', max(len(l) for l in L))
