"""Checks for Task B of Phase 5 (maker: the subagent): facts of my logs and files against which the session's three
reading copies are read. Text processing only; it starts no process; it reads only files under A, the worktree files
named below, and the session's Phase 4 input folder. Every section prints what it read, cut at 300 characters a line.
Usage: python3 -I p5_taskb_checks.py OUTFILE
"""
import hashlib
import os
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
P4 = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_phase4'
EV = 'docs/m2_last_visit_support_arcs_evidence'
out = []


def lines_of(p):
    with open(p, encoding='utf-8', errors='replace') as h:
        t = h.read()
    ls = t.split('\n')
    if t.endswith('\n'):
        ls.pop()
    return ls


def cut(s, n=300):
    return s if len(s) <= n else s[:n] + ' [...]'


def sha(p):
    with open(p, 'rb') as h:
        return hashlib.sha256(h.read()).hexdigest()


smap = [l.split('\t') for l in lines_of(f'{A}/stage_map_1.tsv')]

out.append('== 1. The runs of record: start and end records, captured outputs (from the first staging map)')
for rel, src in smap:
    if re.search(r'/(parity_run|[a-z0-9_]+_run)/', rel) or rel == f'{EV}/verify_parity_output.txt':
        ls = lines_of(src)
        if rel.endswith('start.txt') or rel.endswith('end.txt'):
            out.append(f'{rel}: ' + ' || '.join(cut(x, 200) for x in ls))
        else:
            out.append(f'{rel}: {len(ls)} lines; last line: {cut(ls[-1] if ls else "", 200)}')

out.append('== 2. My clock readings near the two nanoda intervals (00:44:17-00:51:37 and 01:09:52-01:15:46, 2026-12-13)')
clock = lines_of(f'{A}/clock.txt')
for i, l in enumerate(clock, 1):
    m = re.match(r'\w{3} Dec 13 (\d\d:\d\d:\d\d) UTC 2026$', l)
    if m and ('00:40:00' <= m.group(1) <= '00:56:00' or '01:05:00' <= m.group(1) <= '01:20:00'):
        out.append(f'clock.txt:{i} {m.group(1)} after: {cut(clock[i - 2], 160)}')
out.append('first clock lines: ' + ' || '.join(cut(x, 120) for x in clock[:4]))

out.append('== 3. Inventory outputs under A')
for n in sorted(os.listdir(A)):
    if n.startswith('inventory_out'):
        p = f'{A}/{n}'
        ls = lines_of(p)
        out.append(f'{n}: {len(ls)} lines, {os.path.getsize(p)} bytes, sha256 {sha(p)}')

out.append('== 4. The controls files of the first staging map')
for rel, src in smap:
    if '/subagent/controls/' in rel and ('result' in rel or 'summary' in rel or 'table' in rel):
        ls = lines_of(src)
        out.append(f'{rel}: {len(ls)} lines; first lines: ' + ' || '.join(cut(x, 160) for x in ls[:6]))
n_controls = sum(1 for rel, _ in smap if '/subagent/controls/' in rel)
out.append(f'files under subagent/controls/: {n_controls}')

out.append('== 5. My four logs: lines with the keywords')
keys = ['replacement', 'expected_theorem_statements', ' jobs', 'W9', 'inventory_out_3', 'documentation correction',
        '00:16:51', '00:34:53', 'not rerun', 'rerun of the controls', 'controls rerun', 'Build completed']
for log in ['steps_log.txt', 'failures.txt', 'conduct.txt']:
    for i, l in enumerate(lines_of(f'{A}/{log}'), 1):
        hit = [k for k in keys if k in l]
        if hit:
            out.append(f'{log}:{i} {hit}: {cut(l, 420)}')

out.append('== 6. The verbatim record: lines with the keywords')
rec = lines_of(f'{WT}/docs/m2_last_visit_support_arcs_instruction_verbatim.md')
for i, l in enumerate(rec, 1):
    if any(k in l for k in ['worktree', 'prescribed', '303', 'Audit line 68', 'Line 86', 'Line 102']):
        out.append(f'record:{i}: {cut(l, 600)}')

out.append('== 7. The Phase 4 brief: the tag rule')
for i, l in enumerate(lines_of(f'{P4}/brief_lvs_phase4.md'), 1):
    if '[C:' in l or 'line of the record' in l or 'lines of the record' in l or 'C:n' in l:
        out.append(f'brief_lvs_phase4.md:{i}: {cut(l, 400)}')

out.append('== 8. My conformance files under A')
for n in sorted(os.listdir(A)):
    if n.startswith('conform') and n.endswith('.lean'):
        ls = lines_of(f'{A}/{n}')
        kinds = {k: sum(1 for x in ls if x.startswith(k + ' ')) for k in
                 ['example', 'theorem', 'lemma', 'def', 'abbrev', 'instance', 'axiom']}
        rm = [f'{j}: {cut(x, 160)}' for j, x in enumerate(ls, 1) if 'returnMask' in x][:4]
        k2 = [f'{j}: {cut(x, 160)}' for j, x in enumerate(ls, 1) if '% 2 = 0' in x][:4]
        out.append(f'{n}: {len(ls)} lines; {kinds}; returnMask: {rm}; % 2 = 0: {k2}')

out.append('== 9. The session figures of Phase 4: items A5, B2 to B4, D1, E3, F3')
sf = lines_of(f'{P4}/session_figures.txt')
for i, l in enumerate(sf):
    if re.match(r'\s*(A5|B2|B3|B4|D1|E3|F3)\.', l):
        block = [l] + [x for x in sf[i + 1:i + 6] if x.startswith('  ') and not re.match(r'\s*[A-H]\d+\.', x)]
        out.append(f'session_figures.txt:{i + 1}: ' + cut(' '.join(x.strip() for x in block), 700))

out.append('== 10. SupportArcs.lean lines 80 to 90, 112 to 116, 246 to 256')
sa = lines_of(f'{WT}/TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean')
for rng in [(80, 90), (112, 116), (246, 256)]:
    for j in range(rng[0], rng[1] + 1):
        out.append(f'SupportArcs.lean:{j}: {cut(sa[j - 1], 200)}')

out.append('== 11. LastVisit.lean lines 196 to 243 and 267 to 280')
lv = lines_of(f'{WT}/TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean')
for rng in [(196, 243), (267, 280)]:
    for j in range(rng[0], rng[1] + 1):
        out.append(f'LastVisit.lean:{j}: {cut(lv[j - 1], 200)}')

out.append('== 12. The second version: the path of ShortestGap.lean in its citations')
for i, l in enumerate(lines_of(f'{A}/final/main_text_v2.md'), 1):
    if 'ShortestGap.lean:' in l:
        out.append(f'main_text_v2.md:{i}: {cut(l, 200)}')
        break

with open(sys.argv[1], 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print(f'{len(out)} lines written to {sys.argv[1]}')
