"""review_checks.py -- Phase P3, Step 2: the mechanical checks behind A/text/review_of_session_texts.txt.

Reads by name, read-only: the session's two texts (SP/nsc_inputs_p3/evidence_README_v2.md, commit_message_v2.txt),
the subagent's own scratch files (results of r10, guard logs, diffs, spec check, summaries, logs) and the staged tree
given as the second argument. Never opens a path under the repository's docs/: a docs/ path that a text names is
reported as named, with the line of the commission or brief that names it, and the scratch copy where one exists.
Starts no process. Prints and writes (exclusive create) A/text/review_checks_<label>.txt.
Usage: python3 -I review_checks.py <label> <absolute path of a staged place/ folder>"""
import collections
import json
import os
import re
import sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
IN3 = SP + '/nsc_inputs_p3'
OPEN = SP + '/nsc_inputs_open'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVID = 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence'
NOTHING = 'Nothing was created, built or written.'

label, place = sys.argv[1], sys.argv[2]
assert re.fullmatch(r'[a-z0-9]+', label) and place.startswith(A + '/')
E = place + '/' + EVID
out = []


def say(s=''):
    out.append(s)
    print(s, flush=True)


def short(p):
    return p.replace(SP + '/', 'SP/')


def grep(path, pattern, limit=12):
    rx = re.compile(pattern)
    res = []
    for i, line in enumerate(open(path, encoding='utf-8', errors='replace'), 1):
        if rx.search(line):
            res.append((i, line.rstrip('\n')))
    return res[:limit]


say(f'review_checks.py {label}: tree {short(E)} (present: {os.path.isdir(E)})')

# 1. every path the two texts name, resolved by the README's nesting of bullets
SESSION = ['README.md', 'MANIFEST.sha256', 'process/session/', 'guard/session_sample/',
           'focused_run/session_cmp_of_five_outputs.txt',
           'focused_run/session_cmp_of_five_outputs_first_wrong_signature_count.txt', 'paper/session_note_closed.md',
           'paper/cite_check_nsc.py', 'paper/cite_check_nsc_v2.py', 'paper/session_cite_check_of_final_text.txt']
NAMED = [  # (text, line, as written, kind, resolved)
    ('README', 4, 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report.md', 'report', None),
    ('README', 6, 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md', 'record', None),
    ('README', 16, 'MANIFEST.sha256', 'E', 'MANIFEST.sha256'),
    ('README', 19, 'guard/', 'E', 'guard/'),
    ('README', 20, 'scripts/plateau_slide_failure/verify_plateau_slide_failure.sh', 'repo', None),
    ('README', 21, 'guard_change.diff', 'E', 'guard/guard_change.diff'),
    ('README', 22, 'spec_check_v4.txt', 'E', 'guard/spec_check_v4.txt'),
    ('README', 24, 'candidates/', 'E', 'guard/candidates/'),
    ('README', 27, 'controls/', 'E', 'guard/controls/'),
    ('README', 30, 'run_cs_r10/', 'E', 'guard/controls/run_cs_r10/'),
    ('README', 30, 'run_ci_r10/', 'E', 'guard/controls/run_ci_r10/'),
    ('README', 30, 'commands_run.txt', 'E', 'guard/controls/commands_run.txt'),
    ('README', 31, 'controls/earlier_runs/', 'E', 'guard/controls/earlier_runs/'),
    ('README', 35, 'docs/m2_focused_archive_guard_component_k_anchor_e_evidence/guard/controls/k17_table_r7.txt',
     'previous', OPEN + '/prior_controls/k17_table_r7.txt'),
    ('README', 36, 'session_sample/', 'E', 'guard/session_sample/'),
    ('README', 40, 'focused/', 'E', 'focused/'),
    ('README', 43, 'docs/m2_focused_archive_guard_component_k_anchor_e_evidence/focused/', 'previous',
     OPEN + '/base_focused'),
    ('README', 44, 'toolchain.txt', 'E', 'focused/toolchain.txt'),
    ('README', 45, 'focused_run/', 'E', 'focused_run/'),
    ('README', 47, 'session_cmp_of_five_outputs.txt', 'E', 'focused_run/session_cmp_of_five_outputs.txt'),
    ('README', 49, 'paper/', 'E', 'paper/'),
    ('README', 53, 'process/session/', 'E', 'process/session/'),
    ('README', 55, 'process/subagent/', 'E', 'process/subagent/'),
    ('README', 55, 'README.txt', 'E', 'process/subagent/README.txt'),
    ('README', 56, 'text/', 'E', 'process/subagent/text/'),
    ('README', 61, 'process/session/untracked_list_digest.txt', 'E', 'process/session/untracked_list_digest.txt'),
    ('message', 3, 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md', 'record', None),
    ('message', 4, 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report.md', 'report', None),
    ('message', 5, 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/', 'E', ''),
    ('message', 5, 'README.md', 'E', 'README.md'),
    ('message', 5, 'MANIFEST.sha256', 'E', 'MANIFEST.sha256'),
    ('message', 8, 'scripts/plateau_slide_failure/verify_plateau_slide_failure.sh', 'repo', None),
    ('message', 33, 'docs/m2_focused_archive_guard_component_k_anchor_e_evidence/focused/', 'previous',
     OPEN + '/base_focused'),
    ('message', 51, 'scripts/verify_parity.sh', 'repo-copy', OPEN + '/verify_parity_c03ea00f.sh'),
]
texts = {'README': open(IN3 + '/evidence_README_v2.md', encoding='utf-8').read().split('\n'),
         'message': open(IN3 + '/commit_message_v2.txt', encoding='utf-8').read().split('\n')}
mapfile = place.rsplit('/', 1)[0] + '/last_map.tsv'
maplines = open(mapfile, encoding='utf-8').read().split('\n') if os.path.isfile(mapfile) else []
counts = collections.Counter()
say('1. paths named by the two texts:')
for text, ln, written, kind, res in NAMED:
    on_line = written in texts[text][ln - 1]
    if kind == 'E':
        owner = 'session' if any(res == s or (s.endswith('/') and res.startswith(s)) for s in SESSION) else 'subagent'
        if owner == 'session':
            st = 'the session\'s path (Step 2 list), not in this tree: ' + ('ABSENT, right' if not os.path.lexists(
                E + '/' + res) else 'PRESENT -- WRONG')
        else:
            st = 'present in the tree' if os.path.exists(E + '/' + res) else 'MISSING from the tree'
    elif kind == 'report':
        st = 'the report: the map\'s report line ' + ('present' if any(l.startswith(written + '\t') for l in maplines)
                                                     else 'MISSING')
    elif kind == 'record':
        st = 'the commission\'s record in the repository (named by the first brief, line 69; not opened)'
    elif kind == 'repo':
        st = 'repository file outside docs/: ' + ('exists' if os.path.isfile(REPO + '/' + written) else 'MISSING')
    elif kind == 'repo-copy':
        st = 'repository file (not opened); its copy at c03ea00f ' + short(res) + (
            ' exists' if os.path.isfile(res) else ' MISSING')
    else:
        st = 'previous milestone\'s evidence under docs/ (not opened); scratch copy ' + short(res) + (
            ' exists' if os.path.exists(res) else ' MISSING')
    counts[st.split(':')[0].split(' (')[0]] += 1
    say(f'  {text}:{ln} {written!r} [{"on the line" if on_line else "NOT ON THE LINE"}] -> '
        f'{("E/" + res) if kind == "E" else ""} {st}')
say('  counts: ' + '; '.join(f'{k}: {n}' for k, n in sorted(counts.items())))
sh_plain = []
sh_txt = []
for d, dirs, files in os.walk(E):
    for x in files:
        if x.endswith('.sh'):
            sh_plain.append(os.path.relpath(os.path.join(d, x), E))
        if x.endswith('.sh.txt'):
            sh_txt.append(os.path.relpath(os.path.join(d, x), E))
say(f'  files ending .sh in the tree: {len(sh_plain)}; ending .sh.txt: {len(sh_txt)} ({", ".join(sorted(sh_txt))})')
sess_present = []
for d, dirs, files in os.walk(E):
    for x in dirs + files:
        rel = os.path.relpath(os.path.join(d, x), E) + ('/' if x in dirs else '')
        if any(rel == s or (s.endswith('/') and (rel.startswith(s) or rel == s)) for s in SESSION):
            sess_present.append(rel)
say(f'  paths of the session\'s Step 2 list present in this tree: {len(sess_present)}')

# 2. the r10 results: refusal and acceptance shapes, SIMULATED and ENOENT cases
say()
say('2. r10 results (A/controls/guard_<mode>_r10/out/results.jsonl):')
recs = {}
for mode in ('cs', 'ci'):
    recs[mode] = [json.loads(l) for l in open(f'{A}/controls/guard_{mode}_r10/out/results.jsonl', encoding='utf-8')]
for mode in ('cs', 'ci'):
    rs = recs[mode]
    say(f'  {mode.upper()}: {len(rs)} runs')
    for version in ('base', 'cand'):
        ref = [r for r in rs if r['version'] == version and r['outcome'] == 'R']
        shape = collections.Counter(len(r['stderr'].rstrip('\n').split('\n')) for r in ref)
        last = sum(1 for r in ref if r['stderr'].rstrip('\n').split('\n')[-1] == NOTHING)
        other = [r['id'] for r in ref if len(r['stderr'].rstrip('\n').split('\n')) != 2
                 or r['stderr'].rstrip('\n').split('\n')[-1] != NOTHING]
        acc = [r for r in rs if r['version'] == version and r['outcome'] == 'A']
        acc_ok = sum(1 for r in acc if r['code'] == 97 and r['stderr'] == '' and r['stdout'] == ''
                     and len(r['shim']) == 2)
        say(f'    {version}: refusals {len(ref)}; stderr lines per refusal {dict(sorted(shape.items()))}; last line '
            f'"{NOTHING}": {last}; refusals not of that two-line shape: {len(other)} {other[:8]}')
        say(f'    {version}: acceptances {len(acc)}; exit 97, both streams empty and two shim calls: {acc_ok}')
    sim = sorted(set((r['group'], r['id']) for r in rs if r['kind'] == 'SIMULATED' and r['version'] == 'cand'))
    by_group = collections.defaultdict(list)
    for g, i in sim:
        by_group[g].append(i)
    say(f'    SIMULATED cases: {len(sim)}; per group: ' + '; '.join(f'{g} {len(v)}' for g, v in sorted(by_group.items())))
    py = [i for g, i in sim if 'python' in i.lower() or 'py3' in i.lower()]
    say(f'    SIMULATED cases whose id names python: {len(py)}: {py}')
    nonk18 = [i for g, i in sim if g != 'K18']
    say(f'    SIMULATED cases outside K18: {len(nonk18)}: {nonk18}')
    eno = [(r['id'], r['version'], r['outcome'], r['outcome_detail']) for r in rs
           if re.search(r'enoent|vanish|dangl', (r['id'] + ' ' + ' '.join(map(str, r['notes'] or []))).lower())]
    say(f'    runs whose id or notes name ENOENT, a vanished entry or a dangling link: {len(eno)}: {eno[:12]}')
sample = [r for r in recs['cs'] if r['kind'] == 'SIMULATED' and r['version'] == 'cand' and r['group'] != 'K18'][:3]
for r in sample:
    say(f'    sample SIMULATED outside K18: {r["id"]} sim_lines={str(r["sim_lines"])[:160]!r} '
        f'notes={str(r["notes"])[:160]!r}')

# 3. the guard log's shape
say()
gl = open(f'{A}/controls/guard_cs_r10/out/guard_log.txt', encoding='utf-8').read().split('\n')
say(f'3. guard_cs_r10/out/guard_log.txt: {len(gl)} lines; lines 6 to 14:')
for i in range(5, 14):
    say(f'    {i + 1}: {gl[i][:170]}')

# 4. numbers the two texts give, with the lines of the subagent's files that hold them
say()
say('4. lines that hold the figures:')
for path, pat in [(A + '/guard/diff_v3_v4.txt', r'.'),
                  (A + '/guard/spec_check_v4.txt', r'(?i)cost|lists? \d|entries'),
                  (A + '/controls/summary_r10.txt', r'(?i)cases|runs|met'),
                  (A + '/steps_log.txt', r'numstat|475|510'),
                  (A + '/run/placement.txt', r'.'),
                  (A + '/guard/c1_static_v4.txt', r'(?i)lines|bytes|sha256')]:
    say(f'  {short(path)}:')
    for i, line in grep(path, pat, 14):
        say(f'    {i}: {line[:180]}')

with open(f'{A}/text/review_checks_{label}.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
