"""make_last_map_final.py -- Phase 5 step 4 (kie): writes the FINAL map A/last_map_final.tsv
(<repository-relative path><TAB><source path relative to SP>). It holds every row of A/last_map_p4.tsv unchanged; the
files of A/last_map_pending_p4.txt that exist now (the log snapshots of this phase, failures_and_reruns.txt
regenerated from them, the Phase 4 state check, the Phase 4 map with its pending list and check output, and this
phase's check of the session's texts); and this phase's files (its preflight, the checks of the session's tree before
and after its placement with their scripts, the names checks with their scripts, this map with its scripts and its
check). Three rows name files written after this map: this map itself (written here), the output of
check_my_names_in_readme.py and the output of check_last_map_final.py; every other source must exist. Not in the map:
process/inventory.txt (placed last, by its own command), review_of_session_texts_pass3.txt (no third reading was
made), and the tree check of the built tree (A/check_last_stage_output.txt, which stays in A). Output opened with mode
'x'. The earlier maps stay as they are.
Usage: python3 -I make_last_map_final.py      ASCII."""
import os, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
P = EVR + '/process/subagent'
SUFFIX = open(A + '/snapshot_suffix_p5.txt', encoding='utf-8').read().strip()
LATER = {'kie/last_map_final.tsv', 'kie/check_my_names_in_readme_output.txt', 'kie/check_last_map_final_output.txt'}
rows = []


def add(dest, src):
    assert src in LATER or os.path.isfile(os.path.join(SP, src)), src
    rows.append((dest, src))


for line in open(A + '/last_map_p4.tsv', encoding='utf-8'):
    if line.strip():
        d, s = line.rstrip('\n').split('\t')
        add(d, s)
for s in ('clock', 'steps_log', 'failures', 'conduct'):
    add(f'{P}/{s}.txt', f'kie/snapshots/{s}_{SUFFIX}.txt')
add(f'{EVR}/process/failures_and_reruns.txt', 'kie/failures_and_reruns_final.txt')
for s in ('phase4_state_check.txt', 'last_map_p4.tsv', 'last_map_pending_p4.txt', 'check_map_p4_output.txt',
          'phase5_preflight_step0.txt', 'check_stage_session.py', 'check_stage_session_output.txt',
          'phase5_session_placement_check.py', 'phase5_session_placement_check.txt', 'last_map_final.tsv',
          'make_last_map_final.py', 'check_last_map_final.py', 'check_last_map_final_output.txt', 'make_last_stage.py'):
    add(f'{P}/{s}', f'kie/{s}')
for s in ('check_of_session_texts_final.txt', 'readme_names_final.py', 'readme_names_final_output.txt',
          'check_my_names_in_readme.py', 'check_my_names_in_readme_output.txt'):
    add(f'{EVR}/process/{s}', f'kie/{s}')
assert len({d for d, _ in rows}) == len(rows)
with open(A + '/last_map_final.tsv', 'x', encoding='utf-8') as f:
    f.writelines(f'{d}\t{s}\n' for d, s in rows)
print(f'final map rows: {len(rows)} (from the Phase 4 map {sum(1 for _ in open(A + "/last_map_p4.tsv"))}; '
      f'added {len(rows) - sum(1 for _ in open(A + "/last_map_p4.tsv"))}); snapshot suffix {SUFFIX}')
