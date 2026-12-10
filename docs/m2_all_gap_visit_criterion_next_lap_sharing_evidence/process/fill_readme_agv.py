#!/usr/bin/env python3
"""Orchestrator (agv): fill the keys of evidence_README_DRAFT.md and write the named output (refuses to overwrite).
The table of the eight source files is generated from the files as they are in the repository when the script runs;
the table of the runs of record is generated from the subagent's start and exit files and captured outputs in its
scratch folder (the files that its staging tree places under parity_run/, focused_*_run/ and
repository_build_run/). The other keys are texts of the session, given in a values file: one key per block, a line
`@@KEY@@` followed by the text up to the next key line or the end (a block may be empty). Text only.
usage: python3 -I fill_readme_agv.py <values file> <output file> [<draft file>]
       (the draft defaults to evidence_README_DRAFT.md in the review folder; a later draft is named, 2026-12-10)"""
import hashlib, os, re, sys
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
R = SP + 'review_agv/'
A = SP + 'agv/'
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
if len(sys.argv) not in (3, 4):
    sys.exit(__doc__)
values, out = sys.argv[1:3]
assert not os.path.exists(out), 'exists already'
src = open(sys.argv[3] if len(sys.argv) == 4 else R + 'evidence_README_DRAFT.md', encoding='utf-8').read()

EIGHT = ['docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md',
         'TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean',
         'TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean',
         'scripts/plateau_all_gap_sharing/KernelAudit.lean',
         'scripts/plateau_all_gap_sharing/TheoremStatements.lean',
         'scripts/plateau_all_gap_sharing/check_outputs.py',
         'scripts/plateau_all_gap_sharing/expected_theorem_statements.txt',
         'scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh']
rows = ['| file | lines | bytes | sha256 |', '|---|---|---|---|']
for f in EIGHT:
    b = open(REPO + f, 'rb').read()
    rows.append('| `%s` | %s | %s | `%s` |' % (f, format(b.count(b'\n'), ','), format(len(b), ','), hashlib.sha256(b).hexdigest()))
FILL = {'@@EIGHT_TABLE@@': '\n'.join(rows)}

RUNS = [('1', '`scripts/verify_parity.sh` (in the checkout)', 'parity', 'parity_run/'),
        ('2', '`scripts/plateau_slide_failure/` driver', 'f2f3', 'focused_f2_f3_run/'),
        ('3', '`scripts/plateau_top_right_cell/` driver', 'trc', 'focused_top_right_cell_run/'),
        ('4', '`scripts/plateau_lower_row_separation/` driver', 'lrs', 'focused_lower_row_separation_run/'),
        ('5', '`scripts/plateau_south_support_side/` driver', 'sss', 'focused_south_support_side_run/'),
        ('6', '`scripts/plateau_first_contact_visit_count/` driver', 'fcv', 'focused_first_contact_visit_count_run/'),
        ('7', '`scripts/plateau_all_gap_sharing/` driver (new)', 'agv', 'focused_run/'),
        ('build', '`lake build` in the repository', 'build', 'repository_build_run/')]
TIME = re.compile(r'(\d\d:\d\d:\d\d) UTC 2026')
DAY = re.compile(r'Dec +9 ')
t = ['   | run | what | start | end | exit | lines of output | last line | records |', '   |---|---|---|---|---|---|---|---|']
for n, what, key, folder in RUNS:
    st = open(A + 'record_%s_start.txt' % key, encoding='utf-8').read()
    ex = open(A + 'record_%s_exit.txt' % key, encoding='utf-8').read()
    run = open(A + 'record_%s_run.txt' % key, encoding='utf-8').read()
    assert DAY.search(st) and DAY.search(ex), (key, 'a run not of 2026-12-09')
    m = re.search(r'exit (\d+)', ex)
    lines = run.split('\n')
    if lines and lines[-1] == '':
        lines = lines[:-1]
    t.append('   | %s | %s | %s | %s | %s | %s | `%s` | `%s` |' % (
        n, what, TIME.search(st).group(1), TIME.search(ex).group(1), m.group(1), format(len(lines), ','), lines[-1].strip(), folder))
FILL['@@RUNS_TABLE@@'] = '\n'.join(t)

cur = None
for line in open(values, encoding='utf-8').read().split('\n'):
    m = re.match(r'^(@@[A-Z_]+@@)$', line)
    if m:
        cur = m.group(1); assert cur not in FILL, cur; FILL[cur] = []
    elif cur is not None:
        FILL[cur].append(line)
for k in list(FILL):
    if isinstance(FILL[k], list):
        FILL[k] = '\n'.join(FILL[k]).strip('\n')
keys = sorted(set(re.findall(r'@@[A-Z_]+@@', src)))
assert sorted(FILL) == keys, (sorted(FILL), keys)
for k in keys:
    assert src.count(k) == 1, k
    v = FILL[k]
    if v == '' and ('\n' + k + '\n') in src:
        src = src.replace('\n' + k + '\n', '\n')       # an empty block takes its own line with it
    else:
        src = src.replace(k, v)
assert '@@' not in src
open(out, 'w', encoding='utf-8').write(src)
body = src.split('\n')
over = [i + 1 for i, l in enumerate(body) if len(l) > 118 and not l.lstrip().startswith('|')]
print('written %s: %d lines, %d bytes | keys filled: %d | lines over 118 outside tables: %s' % (
    out.replace(SP, 'SP/'), src.count('\n'), len(src.encode()), len(keys), over))
