"""Task C of Phase 5 (maker: the subagent): the final staging tree of the subagent's files for the evidence folder.
Python 3, standard library only, run as python3 -I. It starts no process: it reads files, copies byte for byte into
A/stage_2/place/ at repository-relative paths (mode 644, the four logs last), and writes A/stage_map_2.tsv,
A/stage_2/MANIFEST.txt, A/stage_2/left_out.txt and its own summary A/stage_make_2_out.txt (placed). Nothing is
written into the worktree.

Rules (Task B of the Phase 4 brief, unchanged): every entry of the first tree (A/stage_map_1.tsv) at the same
destination and from the same source; in addition EV/subagent/phase4/ (the files of the first version that Phase 4
left for a later phase, and the outputs of the stopped first run of the staging script) and EV/subagent/phase5/ (the
second version's template, text, checks, claims, list of changes, and this script with its summary). Every file under
A (outside A/stage_2/) is either placed or listed in left_out.txt; the script stops if one is neither.
"""
import hashlib
import os
import re
import shutil
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs'
EV = 'docs/m2_last_visit_support_arcs_evidence'
SUB = EV + '/subagent'
PLACE = A + '/stage_2/place'
OUT = A + '/stage_make_2_out.txt'
NAME_OK = re.compile(r'^[A-Za-z0-9_.-]+$')
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']


def sha(path):
    with open(path, 'rb') as h:
        return hashlib.sha256(h.read()).hexdigest()


def dest_name(name):
    for ext in ('.lean', '.olean', '.ilean', '.ndjson'):
        if name.endswith(ext):
            return name + '.txt'
    return name


# 1. the first tree's entries, same destinations and sources (the logs are re-added last)
entries = []
with open(f'{A}/stage_map_1.tsv', encoding='utf-8') as h:
    for line in h:
        rel, src = line.rstrip('\n').split('\t')
        if rel.startswith(SUB + '/logs/'):
            continue
        entries.append((rel, src))
first_count = len(entries) + len(LOGS)

# 2. EV/subagent/phase4/: the first version's files and the outputs of the stopped first staging run
PHASE5_FINAL = {'main_text_v2_template.md', 'build_text_v2.py', 'quote_check_v2.py', 'changes_list.py',
                'main_text_v2.md', 'main_text_v2_draft_a.md', 'main_text_v2_draft_b.md',
                'quote_check_main_text_v2_out.txt', 'quote_check_main_text_v2_draft_a_out.txt',
                'quote_check_main_text_v2_draft_b_out.txt', 'cite_check_main_text_v2_out.txt',
                'cite_check_main_text_v2_draft_a_out.txt', 'cite_check_main_text_v2_draft_b_out.txt',
                'stats_main_text_v2_out.txt', 'stats_main_text_v2_draft_a_out.txt',
                'stats_main_text_v2_draft_b_out.txt', 'changes_v1_to_v2.txt', 'changes_v1_to_v2_first_run.txt',
                'changes_v1_to_v2_draft_a.txt', 'changes_v1_to_v2_draft_b.txt',
                'changes_v1_to_v2_third_build_first_run.txt', 'claims_v2.txt', 'claims_v2_draft_b.txt',
                'figures_worksheet_v2.txt', 'figures_worksheet_v2_draft_b.txt'}
final_names = sorted(os.listdir(f'{A}/final'))
missing5 = PHASE5_FINAL - set(final_names)
assert not missing5, missing5
for n in final_names:
    if n not in PHASE5_FINAL:
        entries.append((f'{SUB}/phase4/text_v1/{dest_name(n)}', f'{A}/final/{n}'))
for n in sorted(os.listdir(f'{A}/stage_gen_attempt1')):
    entries.append((f'{SUB}/phase4/staging_attempt_1/{n}', f'{A}/stage_gen_attempt1/{n}'))
for n in ['stage_make_out_attempt1.txt', 'stage_make_out_2.txt', 'p4_stage_verify.txt', 'p4_state_check.txt']:
    entries.append((f'{SUB}/phase4/{n}', f'{A}/{n}'))

# 3. EV/subagent/phase5/: the second version and this tree's script and summary
for n in sorted(PHASE5_FINAL):
    entries.append((f'{SUB}/phase5/{dest_name(n)}', f'{A}/final/{n}'))
for n in ['p5_preflight.txt', 'p5_log_text_audit.py', 'p5_log_text_audit_out.txt', 'p5_taskb_checks.py',
          'p5_taskb_checks_out.txt', 'p5_taskb_git_stat.txt', 'p5_taskb_checks_2.py', 'p5_taskb_checks_2_out.txt',
          'stage_make_2.py']:
    entries.append((f'{SUB}/phase5/{n}', f'{A}/{n}'))
entries.append((f'{SUB}/phase5/stage_make_2_out.txt', OUT))

# 4. the logs, LAST
for n in LOGS:
    entries.append((f'{SUB}/logs/{n}', f'{A}/{n}'))

# left out, with reasons
left = []
with open(f'{A}/stage_1/left_out.txt', encoding='utf-8') as h:
    lo1 = h.read().split('\n')
assert lo1[0].startswith('# left out'), lo1[0]
for line in lo1[1:]:
    if line.startswith('#'):
        break                 # the next section names the staged empty files
    if not line:
        continue
    p, why = line.split('  ', 1)
    if p.startswith(f'{A}/final/') or p.startswith(f'{A}/stage_gen_attempt1/') or \
            p.startswith(f'{A}/stage_make_out'):
        continue              # placed now in phase4/
    left.append((p, why))
for root, dirs, files in os.walk(f'{A}/stage_1'):
    dirs.sort()
    for f in sorted(files):
        left.append((os.path.join(root, f), 'the first staging tree, superseded by stage_2 (same rules)'))
left.append((f'{A}/stage_map_1.tsv', 'the map of the first staging tree, superseded by stage_map_2.tsv'))
for f in sorted(os.listdir(A)):
    if f.startswith('stage_make_2_stdout'):
        left.append((f'{A}/{f}', 'the standard output of this script\'s run (its summary is stage_make_2_out.txt)'))

# checks: names, duplicates, completeness, privacy
rels = [r for r, _ in entries]
assert len(rels) == len(set(rels)), 'duplicate destination'
for r in rels:
    for comp in r.split('/'):
        assert NAME_OK.match(comp), r
        assert 'report' not in comp.lower() and 'finding' not in comp.lower(), r
    assert not r.endswith(('.lean', '.olean', '.ilean', '.ndjson')), r
placed_sources = {s for _, s in entries}
left_paths = {p for p, _ in left}
unaccounted = []
for root, dirs, files in os.walk(A):
    dirs[:] = sorted(d for d in dirs if os.path.join(root, d) != A + '/stage_2')
    for f in sorted(files):
        p = os.path.join(root, f)
        if p not in placed_sources and p not in left_paths and p != OUT:
            unaccounted.append(p)
if unaccounted:
    print('UNACCOUNTED:', unaccounted)
    sys.exit(1)
pat_agent = re.compile(r'agent-[0-9a-f]{8,}')
pat_mail = re.compile(r'[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}')
hits = []
for r, s in entries:
    if s == OUT:
        continue
    with open(s, 'rb') as h:
        t = h.read().decode('utf-8', errors='replace')
    for pat, what in ((pat_agent, 'agent id'), (pat_mail, 'e-mail address')):
        m = pat.search(t)
        if m:
            hits.append(f'{r}: {what}: {m.group(0)!r}')
if hits:
    print('HOLDS AN AGENT ID OR AN E-MAIL ADDRESS:')
    print('\n'.join(hits))
    sys.exit(1)

# this script's summary, written before the copy (it is itself placed)
folders = sorted({os.path.dirname(r) for r in rels})
summary = [f'stage_make_2.py: the final staging tree {PLACE}',
           f'entries: {len(entries)} ({first_count} of the first tree at the same destinations and from the same '
           f'sources, {len(entries) - first_count} added in phase4/ and phase5/); left out: {len(left)}; '
           f'folders: {len(folders)}; the four logs copied last']
summary += [f'  {f}: {sum(1 for r in rels if os.path.dirname(r) == f)}' for f in folders]
with open(OUT, 'x', encoding='utf-8') as h:
    h.write('\n'.join(summary) + '\n')

# copy, byte for byte, mode 644, in order (the logs last)
os.makedirs(PLACE, exist_ok=False)
for r, s in entries:
    d = f'{PLACE}/{r}'
    os.makedirs(os.path.dirname(d), exist_ok=True)
    assert not os.path.exists(d), d
    shutil.copyfile(s, d)
    os.chmod(d, 0o644)
    assert sha(d) == sha(s), d
with open(f'{A}/stage_map_2.tsv', 'x', encoding='utf-8') as h:
    h.write(''.join(f'{r}\t{s}\n' for r, s in entries))
manifest = [f'{sha(f"{PLACE}/{r}")}  {os.path.getsize(f"{PLACE}/{r}")}  {r}  {s}' for r, s in entries]
with open(f'{A}/stage_2/MANIFEST.txt', 'x', encoding='utf-8') as h:
    h.write('\n'.join(manifest) + '\n')
empties = [r for r, s in entries if os.path.getsize(s) == 0]
lo = ['# left out of the staging tree, and why (absolute path  reason)']
lo += [f'{p}  {why}' for p, why in sorted(left)]
lo.append('# not left out but named here: the empty files that are staged, each the evidence that a captured output '
          '(standard output or error of a control, or a git diff --stat) was empty')
lo += [f'{r}' for r in empties]
lo.append('# not files of the subagent and not staged by it: the session\'s nanoda/, orchestrator_checks/, process/, '
          'README and manifest; the briefs and inputs of every phase; the report at its repository path')
with open(f'{A}/stage_2/left_out.txt', 'x', encoding='utf-8') as h:
    h.write('\n'.join(lo) + '\n')
total = sum(os.path.getsize(f'{PLACE}/{r}') for r in rels)
print('\n'.join(summary))
print(f'bytes: {total}; empty files staged: {len(empties)}')
