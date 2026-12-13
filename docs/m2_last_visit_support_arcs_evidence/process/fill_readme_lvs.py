#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): fill the keys of evidence_README_DRAFT.md and write the named output (refuses to overwrite).
The table of the eight source files is generated from the files as they are in the repository when the script runs;
the table of the runs of record is generated from the subagent's start and exit files and captured outputs in its
scratch folder (the files that its staging tree places under parity_run/, focused_*_run/ and
repository_build_run/). The other keys are texts of the session, given in a values file: one key per block, a line
`@@KEY@@` followed by the text up to the next key line or the end (a block may be empty). Text only.
usage: python3 -I fill_readme_lvs.py <values file> <output file> [<draft file>]
       (the draft defaults to evidence_README_DRAFT.md in the review folder; a later draft is named)
Start and end of a run are printed with their date (GMT), read from the run's own `date -u` lines."""
import hashlib, os, re, sys
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
R = SP + 'review_lvs/'
A = SP + 'lvs/'
REPO = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
if len(sys.argv) not in (3, 4):
    sys.exit(__doc__)
values, out = sys.argv[1:3]
assert not os.path.exists(out), 'exists already'
src = open(sys.argv[3] if len(sys.argv) == 4 else R + 'evidence_README_DRAFT.md', encoding='utf-8').read()

EIGHT = ['docs/m2_last_visit_support_arcs_instruction_verbatim.md',
         'TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean',
         'TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean',
         'scripts/plateau_last_visit_support_arcs/KernelAudit.lean',
         'scripts/plateau_last_visit_support_arcs/TheoremStatements.lean',
         'scripts/plateau_last_visit_support_arcs/check_outputs.py',
         'scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt',
         'scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh']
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
        ('7', '`scripts/plateau_all_gap_sharing/` driver', 'ags', 'focused_all_gap_sharing_run/'),
        ('8', '`scripts/plateau_north_edge_history/` driver', 'neh', 'focused_north_edge_history_run/'),
        ('9', '`scripts/plateau_last_visit_support_arcs/` driver (new)', 'lvs', 'focused_run/'),
        ('build', '`lake build` in the repository', 'build', 'repository_build_run/')]
STAMP = re.compile(r'Dec +(1[23]) (\d\d:\d\d:\d\d) UTC 2026')     # a `date -u` line of 12 or 13 December 2026


def stamp(text, key):
    m = STAMP.search(text)
    assert m, (key, 'no date -u line of 2026-12-12 or 2026-12-13')
    return '2026-12-%s %s' % (m.group(1), m.group(2))


t = ['   | run | what | start | end | exit | lines of output | last line | records |', '   |---|---|---|---|---|---|---|---|']
for n, what, key, folder in RUNS:
    st = open(A + 'record_%s_start.txt' % key, encoding='utf-8').read()
    ex = open(A + 'record_%s_exit.txt' % key, encoding='utf-8').read()
    run = open(A + 'record_%s_run.txt' % key, encoding='utf-8').read()
    m = re.search(r'exit (\d+)', ex)
    lines = run.split('\n')
    if lines and lines[-1] == '':
        lines = lines[:-1]
    t.append('   | %s | %s | %s | %s | %s | %s | `%s` | `%s` |' % (
        n, what, stamp(st, key), stamp(ex, key), m.group(1), format(len(lines), ','), lines[-1].strip(), folder))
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
