"""make_tree_p7.py -- Phase 7 step 4: the subagent's staging tree. Writes the NEW final map A/last_map_final.tsv
(<repository-relative path><TAB><source path relative to SP>; mode 'x'): every row of A/last_map.tsv, the report row
now from the fourth version A/main_text_v4.md, and the rows of what was pending (listed in ADD below; the log snapshots
from A/snap_p7/, taken just before). Then builds A/last_stage/place/<path> for every row whose source exists (files
copied byte for byte, mode 644; directories 755; nothing in A changed) and writes A/last_stage/MANIFEST.txt
(`<sha256>  <size>  <path>  <-  SP/<source>`, sorted by path; mode 'x'). The one row whose source is written later, the
output of the tree's check (check_tree_p7_output.txt), is reported and left out of the tree and the manifest; the
check's output is added to both after the check. ASCII. Usage: python3 -I make_tree_p7.py"""
import hashlib, os, shutil

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
A = os.path.join(SP, 'iif')
EV = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
REPORT = 'docs/m2_independent_inventory_case_mode_fallback_report.md'
PR, P, T = f'{EV}/process', f'{EV}/process/subagent', f'{EV}/process/text_versions'
S = f'{P}/scripts_and_checks'
STAGE = os.path.join(A, 'last_stage')
PLACE = os.path.join(STAGE, 'place')
LATER = f'{S}/check_tree_p7_output.txt'
rows = [tuple(l.split('\t')) for l in open(os.path.join(A, 'last_map.tsv'), encoding='utf-8').read().split('\n') if l]
assert [r for r in rows if r[0] == REPORT] == [(REPORT, 'iif/main_text_v3.md')]
rows = [(REPORT, 'iif/main_text_v4.md') if r[0] == REPORT else r for r in rows]
n5 = len(rows)
ADD = [
    (f'{T}/main_text_v4.md', 'iif/main_text_v4.md'),
    (f'{T}/main_text_v4_counts.txt', 'iif/main_text_v4_counts.txt'),
    (f'{T}/main_text_v3_to_v4_diff.txt', 'iif/main_text_v3_to_v4_diff.txt'),
    (f'{T}/changes_main_v3_to_v4.txt', 'iif/changes_main_v3_to_v4.txt'),
    (f'{T}/count_words_r6.py', 'iif/count_words_r6.py'),
    (f'{S}/main_text_v4_check.py', 'iif/main_text_v4_check.py'),
    (f'{S}/main_text_v4_check_output.txt', 'iif/main_text_v4_check_output.txt'),
    (f'{S}/last_map_final_check_output.txt', 'iif/last_map_final_check_output.txt'),
    (f'{S}/make_tree_p7.py', 'iif/make_tree_p7.py'),
    (f'{S}/check_tree_p7.py', 'iif/check_tree_p7.py'),
    (LATER, 'iif/check_tree_p7_output.txt'),
    (f'{P}/last_map_final.tsv', 'iif/last_map_final.tsv'),
    (f'{P}/state/status_r5_step4.txt', 'iif/status_r5_step4.txt'),
    (f'{P}/state/status_r6_step0.txt', 'iif/status_r6_step0.txt'),
    (f'{P}/state/status_r6_final.txt', 'iif/status_r6_final.txt'),
    (f'{P}/state/status_r7_step0.txt', 'iif/status_r7_step0.txt'),
    (f'{P}/handbacks/handback5_final.txt', 'iif/handback5_final.txt'),
    (f'{P}/handbacks/handback6_final.txt', 'iif/handback6_final.txt'),
    (f'{PR}/review_of_session_texts_pass2.txt', 'iif/review_of_session_texts_pass2.txt'),
    (f'{PR}/review_of_session_texts_pass2_check.py', 'iif/review_of_session_texts_pass2_check.py'),
    (f'{PR}/review_of_session_texts_pass2_check_output.txt', 'iif/review_of_session_texts_pass2_check_output.txt'),
    (f'{PR}/check_of_session_texts_final.txt', 'iif/check_of_session_texts_final.txt'),
    (f'{PR}/check_of_session_texts_final_check.py', 'iif/check_of_session_texts_final_check.py'),
    (f'{PR}/check_of_session_texts_final_check_output.txt', 'iif/check_of_session_texts_final_check_output.txt'),
    (f'{PR}/failures_and_reruns.txt', 'iif/failures_and_reruns.txt'),
    (f'{PR}/make_failures_and_reruns.py', 'iif/make_failures_and_reruns.py'),
] + [(f'{P}/logs/{k}_r{n}.txt', f'iif/snap_p7/{k}_r{n}.txt') for n in (5, 6, 7)
     for k in ('clock', 'conduct', 'failures', 'steps_log')]
rows += ADD
dests = [d for d, s in rows]
assert len(dests) == len(set(dests)), 'a destination occurs twice'
with open(os.path.join(A, 'last_map_final.tsv'), 'x', encoding='utf-8') as f:
    for d, s in rows:
        f.write(f'{d}\t{s}\n')
os.makedirs(PLACE)
os.chmod(STAGE, 0o755)
os.chmod(PLACE, 0o755)
lines, skipped = [], []
for d, s in sorted(rows):
    src = os.path.join(SP, s)
    if d == LATER:
        skipped.append(d)
        continue
    dst = os.path.join(PLACE, d)
    parent = os.path.dirname(dst)
    if not os.path.isdir(parent):
        os.makedirs(parent)
    p = parent
    while p != PLACE and p.startswith(PLACE):
        os.chmod(p, 0o755)
        p = os.path.dirname(p)
    assert not os.path.lexists(dst), dst
    shutil.copyfile(src, dst)
    os.chmod(dst, 0o644)
    data = open(dst, 'rb').read()
    lines.append(f'{hashlib.sha256(data).hexdigest()}  {len(data)}  {d}  <-  SP/{s}')
with open(os.path.join(STAGE, 'MANIFEST.txt'), 'x', encoding='utf-8') as f:
    for l in lines:
        f.write(l + '\n')
print(f'last_map_final.tsv: {len(rows)} rows ({n5} from last_map.tsv, {len(ADD)} added); tree: {len(lines)} files built; '
      f'left for after the check: {skipped}')
