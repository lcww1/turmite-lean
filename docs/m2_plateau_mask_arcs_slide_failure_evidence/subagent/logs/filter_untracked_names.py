# filter_untracked_names.py -- Phase 6b, B1 (staged as subagent/logs/filter_untracked_names.py). Makes the FILTERED
# copies of the subagent's status and preflight files for its staging tree 2: every line of a status output that
# names one of the author's untracked entries (a line beginning '?? ' whose path is not one of this milestone's own
# new entries) is removed, and one line is put in the place of each run of removed lines, saying how many were
# removed and that they are the author's untracked entries, not reproduced. Writes the copies to
# A/stage_2_work/filtered/ (a new folder) and the table A/stage_2_work/filtered_files.txt (name, size and sha256 of
# the unfiltered file, lines removed). The unfiltered files stay in the subagent's scratch folder. Reads only the
# files it names; starts no process.
import hashlib
import os

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
OUT_DIR = A + '/stage_2_work/filtered'
TABLE = A + '/stage_2_work/filtered_files.txt'
OWN = ('docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md', 'TurmiteLean/Highways/PlateauSlideFailure/',
       'scripts/plateau_slide_failure/', 'docs/m2_plateau_mask_arcs_slide_failure_evidence/',
       'docs/m2_plateau_mask_arcs_slide_failure_report.md')
MARK = "[%d line(s) removed here: the author's untracked entries (git status '?? ' lines), not reproduced]"
FILES = ['preflight.txt', 'status_step0.txt',
         'p2_preflight.txt', 'p2_status_step0.txt', 'p2_status_step6.txt',
         'p2b_preflight.txt', 'p2b_status_step0.txt', 'p2b_status_step4.txt',
         'p2c_preflight.txt', 'p2c_status_step0.txt', 'p2c_status_step4.txt',
         'p3_preflight.txt', 'p3_status_step0.txt', 'p3_status_step4.txt', 'p3_status_step7.txt',
         'p4_preflight.txt', 'p4_status_step0.txt', 'p4_status_step4.txt',
         'p5_preflight.txt', 'p5_status_step0.txt', 'p5_status_step3.txt',
         'p6_preflight.txt', 'p6_status_step0.txt', 'p6_status_stop.txt',
         'p6b_preflight.txt', 'p6b_status_step0.txt']

os.makedirs(A + '/stage_2_work', mode=0o755, exist_ok=True)
os.mkdir(OUT_DIR, 0o755)  # fails if it exists: nothing is overwritten
rows = []
for name in FILES:
    data = open(A + '/' + name, 'rb').read()
    lines = data.decode('utf-8').split('\n')
    out, removed, run = [], 0, 0
    for line in lines:
        if line.startswith('?? ') and line[3:] not in OWN:
            removed += 1
            run += 1
            continue
        if run:
            out.append(MARK % run)
            run = 0
        out.append(line)
    if run:
        out.append(MARK % run)
    with open(OUT_DIR + '/' + name, 'x', encoding='utf-8') as f:
        f.write('\n'.join(out))
    rows.append((name, len(data), hashlib.sha256(data).hexdigest(), removed))
with open(TABLE, 'x', encoding='utf-8') as f:
    f.write('filtered_files.txt -- the subagent\'s status and preflight files staged as filtered copies (Phase 6b, B1),\n'
            'made by filter_untracked_names.py. Columns: name in the subagent\'s scratch folder, size in bytes and\n'
            'sha256 of the UNFILTERED file (which stays in scratch), lines removed (the author\'s untracked entries).\n')
    for name, size, sha, removed in rows:
        f.write('%s  %d  %s  %d\n' % (name, size, sha, removed))
    f.write('files: %d; lines removed in all: %d\n' % (len(rows), sum(r[3] for r in rows)))
print('filtered files: %d; lines removed in all: %d; files with none removed: %r' % (
    len(rows), sum(r[3] for r in rows), [r[0] for r in rows if r[3] == 0]))
print('removed per file: %r' % sorted({r[3] for r in rows}))
