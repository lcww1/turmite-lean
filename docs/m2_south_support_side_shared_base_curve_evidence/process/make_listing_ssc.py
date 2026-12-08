#!/usr/bin/env python3
"""Orchestrator (ssc): write a snapshot of the session's staging map for the subagent's name check.
usage: python3 -I make_listing_ssc.py <ordinal word, e.g. THIRD> <output of `stage_ssc.py listall`>
           <earlier listing (its part 2, the nanoda names, is copied)> <FINALV: number of the report's version that
           is placed> <label of the phase whose inputs hold this listing, e.g. phase6b> <out file (must not exist)>
Part 3 is computed: for every name pattern that the final-inputs script fills, the names are derived from the files
that exist now in the session's review folder; what does not exist yet is listed apart, with what will make it."""
import os, re, sys, glob, datetime
R = '/private/tmp/claude-501/s/287161708042/scratchpad/review_ssc/'
word, listall, earlier, finalv, phase, out = sys.argv[1:7]
assert not os.path.exists(out)
rows = [l.rstrip('\n') for l in open(listall, encoding='utf-8') if l.strip()]
nyet = sum(1 for l in rows if l.endswith('\tnot written yet'))
old = open(earlier, encoding='utf-8').read().split('\n')
i2 = next(i for i, l in enumerate(old) if l.startswith('Part 2:'))
i3 = next(i for i, l in enumerate(old) if l.startswith('Part 3:'))
names2 = [l for l in old[i2 + 1:i3] if l.strip() and not l.startswith('first snapshot')]
names2 = [l for l in names2 if re.match(r'^[A-Za-z0-9_./-]+$', l)]
state = sorted(os.path.basename(p) for p in glob.glob(R + 'check_pre_after_P*.txt'))
state_out = ['check_after_phase%s_output.txt' % re.match(r'check_pre_after_P(.+)\.txt$', n).group(1) for n in state]
stage = sorted(os.path.basename(p) for p in glob.glob(R + 'check_subagent_stage_[0-9]*_output.txt'))
mt = sorted(os.path.basename(p) for p in glob.glob(R + 'main_text_check_output_v[0-9]*.txt')
            if os.path.basename(p) != 'main_text_check_output_v%s.txt' % finalv)
extra = ['extra_inherited_check_output_first_handback.txt', 'extra_inherited_look_rows_output.txt',
         'extra_southside_first_handback_vs_frozen_diff.txt']
src = open(R + 'make_final_inputs_ssc.sh', encoding='utf-8').read()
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
L.append("Part 2: the names of the session's staged nanoda/ folder (relative to nanoda/). %d names, unchanged since the" % len(names2))
L.append('first snapshot.')
L.append('')
L += names2
L.append('')
L.append("Part 3: what the session's scripts provide beyond the map above (computed by make_listing_ssc.py).")
L.append('(a) Under orchestrator_checks/, by name pattern, from files that exist now in the session\'s review folder')
L.append('    (%d names):' % (len(state_out) + len(stage) + len(mt) + len(extra)))
for n in state_out + stage + mt + extra:
    L.append('orchestrator_checks/' + n)
L.append('(b) Not existing yet; named here with what will make it:')
L.append('orchestrator_checks/check_after_%s_output.txt\tthe session\'s state check after your hand-back of this phase' % phase)
L.append('process/subagent_handback_%s.txt\tthe body of your hand-back of this phase' % phase)
L.append('process/briefs/%s/session_staging_listing.txt\tthis listing' % phase)
L.append('(c) Beyond the evidence folder\'s map:')
L.append('docs/m2_south_support_side_shared_base_curve_report.md\tthe report, a byte copy of your last version')
L.append('MANIFEST.sha256\twritten last, over every file of the milestone except itself')
L.append('process/subagent_staging/left_out.txt\ta byte copy of the list of your last staging tree')
L.append('process/subagent_staging/MANIFEST.txt\ta byte copy of the manifest of your last staging tree')
L.append('process/subagent_staging/stage_map.tsv\ta byte copy of the map of your last staging tree')
L.append('(d) Every file of your last staging tree, at the destination that your map gives it.')
L.append('(e) If a further phase comes before the placement: its inputs folder under process/briefs/, your hand-back of')
L.append('    it and the session\'s state check after it, named as in (b).')
open(out, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
print('written %s: %d lines | part 1 rows %d (not written yet %d) | part 2 names %d | part 3(a) names %d'
      % (out, len(L), len(rows), nyet, len(names2), len(state_out) + len(stage) + len(mt) + len(extra)))
print('longest line:', max(len(l) for l in L))
