"""review_checks_2.py -- Phase P3, Step 2: the second set of mechanical checks behind
A/text/review_of_session_texts.txt (review_checks.py r1 had two wrong line numbers in its table of named paths;
failures.txt, F9; it is not changed).

1. Every path the session's README and commit message name, with the corrected line numbers: on the line as written;
   resolved by the README's nesting of bullets; present in the staged tree given as argument (the subagent's paths),
   absent from it (the session's paths of the P3 brief's Step 2 list), or named without being opened (paths under the
   repository's docs/; their scratch copies where they exist). Also: the tree holds none of the session's paths, and
   no file ends in .sh.
2. r10 (A/controls/guard_<mode>_r10/out/results.jsonl): the refusals of v4 that are not exactly the two lines (the
   diagnostic and "Nothing was created, built or written."), with their standard error; every SIMULATED case outside
   K18 with the first line of its fault record; the K18 runs named for ENOENT, a vanished entry or a dangling link;
   records carrying fault lines and trace records.
3. guard_log.txt: lines that open a run (#NNNN) against the number of runs.
4. diff_v3_v4.txt: hunks and changed lines.
Never opens a path under the repository's docs/. Starts no process. Prints and writes (exclusive create)
A/text/review_checks_2_<label>.txt.
Usage: python3 -I review_checks_2.py <label> <absolute path of a staged place/ folder>"""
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


say(f'review_checks_2.py {label}: tree {short(E)} (present: {os.path.isdir(E)})')

SESSION = ['README.md', 'MANIFEST.sha256', 'process/session/', 'guard/session_sample/',
           'focused_run/session_cmp_of_five_outputs.txt',
           'focused_run/session_cmp_of_five_outputs_first_wrong_signature_count.txt', 'paper/session_note_closed.md',
           'paper/cite_check_nsc.py', 'paper/cite_check_nsc_v2.py', 'paper/session_cite_check_of_final_text.txt']
NAMED = [  # (text, line, as written, kind, resolved)
    ('README', 5, 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report.md', 'report', None),
    ('README', 6, 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md', 'record', None),
    ('README', 16, 'MANIFEST.sha256', 'E', 'MANIFEST.sha256'),
    ('README', 19, 'guard/', 'E', 'guard/'),
    ('README', 20, 'scripts/plateau_slide_failure/verify_plateau_slide_failure.sh', 'repo', None),
    ('README', 21, 'guard_change.diff', 'E', 'guard/guard_change.diff'),
    ('README', 22, 'spec_check_v4.txt', 'E', 'guard/spec_check_v4.txt'),
    ('README', 24, 'candidates/', 'E', 'guard/candidates/'),
    ('README', 27, 'controls/', 'E', 'guard/controls/'),
    ('README', 29, 'run_cs_r10/', 'E', 'guard/controls/run_cs_r10/'),
    ('README', 29, 'run_ci_r10/', 'E', 'guard/controls/run_ci_r10/'),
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
not_on_line = 0
say('1. paths named by the two texts (README = IN3/evidence_README_v2.md, message = IN3/commit_message_v2.txt):')
for text, ln, written, kind, res in NAMED:
    on_line = written in texts[text][ln - 1]
    not_on_line += 0 if on_line else 1
    if kind == 'E':
        if any(res == s or (s.endswith('/') and res.startswith(s)) for s in SESSION):
            st = 'the session\'s path (Step 2 list); in this tree: ' + (
                'absent' if not os.path.lexists(E + '/' + res) else 'PRESENT -- WRONG')
        else:
            st = 'the subagent\'s path; in this tree: ' + ('present' if os.path.exists(E + '/' + res) else 'MISSING')
    elif kind == 'report':
        st = 'the report; the map\'s report line: ' + (
            'present' if any(l.startswith(written + '\t') for l in maplines) else 'MISSING')
    elif kind == 'record':
        st = 'the commission\'s record, in the repository (named by the first brief, line 69; not opened)'
    elif kind == 'repo':
        st = 'a repository file outside docs/: ' + ('exists' if os.path.isfile(REPO + '/' + written) else 'MISSING')
    elif kind == 'repo-copy':
        st = 'a repository file (not opened); its copy at c03ea00f, ' + short(res) + ': ' + (
            'exists' if os.path.isfile(res) else 'MISSING')
    else:
        st = 'the previous milestone\'s evidence under docs/ (not opened); its scratch copy, ' + short(res) + ': ' + (
            'exists' if os.path.exists(res) else 'MISSING')
    counts[st.split(';')[0].split(',')[0].split(':')[0].strip() + ' -> ' + st.rsplit(': ', 1)[-1]] += 1
    say(f'  {text}:{ln} {written!r} [{"on the line" if on_line else "NOT ON THE LINE"}] '
        f'{("-> E/" + res + " ") if kind == "E" else ""}{st}')
say(f'  named: {len(NAMED)}; not on their line: {not_on_line}')
for k, n in sorted(counts.items()):
    say(f'    {k}: {n}')
sh_plain, sess_present = [], []
for d, dirs, files in os.walk(E):
    for x in files:
        if x.endswith('.sh'):
            sh_plain.append(os.path.relpath(os.path.join(d, x), E))
    for x in dirs + files:
        rel = os.path.relpath(os.path.join(d, x), E) + ('/' if x in dirs else '')
        if any(rel == s or (s.endswith('/') and rel.startswith(s)) for s in SESSION):
            sess_present.append(rel)
say(f'  files ending .sh in the tree: {len(sh_plain)}; paths of the session\'s Step 2 list in the tree: '
    f'{len(sess_present)}')

say()
say('2. r10 results:')
for mode in ('cs', 'ci'):
    rs = [json.loads(l) for l in open(f'{A}/controls/guard_{mode}_r10/out/results.jsonl', encoding='utf-8')]
    ref = [r for r in rs if r['version'] == 'cand' and r['outcome'] == 'R']
    odd = [r for r in ref if r['stderr'].rstrip('\n').split('\n')[-1] != NOTHING
           or len(r['stderr'].rstrip('\n').split('\n')) != 2]
    say(f'  {mode.upper()}: v4 refusals {len(ref)}; exactly the two lines: {len(ref) - len(odd)}; other: {len(odd)}')
    for r in odd:
        lines = r['stderr'].rstrip('\n').split('\n')
        say(f'    {r["id"]} ({r["kind"]}, expected {r["expected"]}, class {r["outcome_detail"]}, '
            f'{len(lines)} line(s)):')
        for x in lines:
            say(f'      | {x[:150]}')
    faulted = sum(1 for r in rs if r['sim_lines'])
    traced = sum(1 for r in rs if r['trace'])
    say(f'  {mode.upper()}: records with fault lines (sim_lines) {faulted}; with a trace {traced}; kinds '
        + str(dict(collections.Counter(r['kind'] for r in rs))))
    if mode == 'cs':
        sim = [r for r in rs if r['kind'] == 'SIMULATED' and r['version'] == 'cand' and r['group'] != 'K18']
        say(f'  CS: SIMULATED cases outside K18 ({len(sim)}), each with the first line of its fault record:')
        for r in sim:
            first = (r['sim_lines'] or ['(no fault line)'])[0]
            first = re.sub(r'; program sha256 [0-9a-f]+', '', first)
            say(f'    {r["id"]}: {first[:120]}')
        k18 = [r for r in rs if r['group'] == 'K18' and re.search(r'(?i)enoent|vanish|dangl', r['id'] + ' ' +
                                                                  ' '.join(map(str, r['sim_lines'] or [])))]
        say(f'  CS: K18 runs naming ENOENT, a vanished entry or a dangling link: {len(k18)}')
        for r in k18:
            say(f'    {r["id"]} {r["version"]} {r["kind"]}: {r["outcome"]}' +
                (f' ({r["outcome_detail"]})' if r['outcome'] == 'R' else ''))

say()
gl = open(f'{A}/controls/guard_cs_r10/out/guard_log.txt', encoding='utf-8').read().split('\n')
runs = [l for l in gl if re.match(r'#[0-9]{4} \[', l)]
say(f'3. guard_cs_r10/out/guard_log.txt: lines opening a run (#NNNN [id]): {len(runs)}; lines naming stderr[k]: '
    f'{sum(1 for l in gl if re.match(r"        stderr\[[0-9]+\]: ", l))}')

say()
d = open(f'{A}/guard/diff_v3_v4.txt', encoding='utf-8').read().split('\n')
hunks = [l for l in d if l.startswith('@@')]
minus = [l for l in d if l.startswith('-') and not l.startswith('---')]
plus = [l for l in d if l.startswith('+') and not l.startswith('+++')]
say(f'4. diff_v3_v4.txt: hunks {len(hunks)} ({"; ".join(hunks)}); lines removed {len(minus)}, added {len(plus)}; '
    f'all of them comment lines: {all(l[1:].lstrip().startswith("#") for l in minus + plus)}')

with open(f'{A}/text/review_checks_2_{label}.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
