"""review_checks_4.py -- Phase P4, Step 2: facts behind the second reading (A/text/review_of_session_texts_v3.txt) of
the session's third versions, IN4/evidence_README_v3.md and IN4/commit_message_v3.txt.
1. The names that the README's list gives inside the evidence folder, looked up in a staged tree (default
   A/stage_final/place; a second argument names another place root under A). Each name is resolved two ways: (R) as
   the README's new rule states it -- "a path is relative to this folder, and a name in a nested bullet to its parent
   bullet's folder" -- and (B) against the folder of the bullet that holds it. The script says which exists.
2. The files of the subagent's tree under process/subagent/ and guard/controls/earlier_runs/ (names only), and the
   harness file that the r9 invocation record names.
3. File modes in the staged tree: every file whose permission bits are not 0644, and every entry that is not a
   regular file or a directory.
4. The git blob ids (sha1 over "blob <size>" NUL bytes) of the base driver (OPEN/base_driver/...) and of candidate v4
   (A/guard/...candidate_v4.sh, the placed bytes by the report's sha256 8fc29649...), against the two ids of the
   message's paragraph 5.
5. Lines that support or contradict sentences of the two texts: the guard's refusal line in v4; the commission's
   "archives belonging to docs/"; in the report v3, the histories of correction (2), "Parity.blank" and the heading
   of the section that holds the limits; in the previous report (its copy in OPEN), "Parity.blank".
Reads files by name under A, OPEN, IN3 and IN4 only (the staged tree lies under A); no repository path, no Lean
file. Starts no process. Prints and writes (exclusive create) A/text/review_checks_4_<label>.txt.
Usage: python3 -I review_checks_4.py <label> [<place root>]"""
import hashlib
import os
import re
import stat
import sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
OPEN = SP + '/nsc_inputs_open'
IN4 = SP + '/nsc_inputs_p4'
EVIDENCE = 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence'
label = sys.argv[1]
assert re.fullmatch(r'[a-z0-9]+', label), label
PLACE = sys.argv[2] if len(sys.argv) > 2 else A + '/stage_final/place'
assert PLACE.startswith(A + '/') and '..' not in PLACE.split('/'), PLACE
E = PLACE + '/' + EVIDENCE
out = []


def say(s=''):
    out.append(s)
    print(s, flush=True)


def short(p):
    return p.replace(E + '/', 'E/').replace(SP + '/', 'SP/')


say(f'review_checks_4.py {label}; place root {short(PLACE)}; evidence folder present: {os.path.isdir(E)}')
for rel in ['evidence_README_v3.md', 'commit_message_v3.txt']:
    b = open(IN4 + '/' + rel, 'rb').read()
    say(f'  read: IN4/{rel}: {len(b.decode("utf-8").splitlines())} lines, sha256 {hashlib.sha256(b).hexdigest()}')

# 1. names of the README's list: (README line, name as written, folder of the bullet that holds it, folder of the
#    parent bullet of that bullet ('' = this folder), whose: 'session' for the session's paths of the P3/P4 briefs)
NAMES = [
    (22, 'guard/', '', '', 'mine'),
    (24, 'guard_change.diff', 'guard/', 'guard/', 'mine'),
    (25, 'spec_check_v4.txt', 'guard/', 'guard/', 'mine'),
    (26, 'c3_anchors_v4.txt', 'guard/', 'guard/', 'mine'),
    (26, 'c3_cited_lines_v4.txt', 'guard/', 'guard/', 'mine'),
    (28, 'candidates/', 'guard/', 'guard/', 'mine'),
    (31, 'controls/', 'guard/', 'guard/', 'mine'),
    (33, 'run_cs_r10/', 'guard/controls/', 'guard/', 'mine'),
    (33, 'run_ci_r10/', 'guard/controls/', 'guard/', 'mine'),
    (34, 'commands_run.txt', 'guard/controls/', 'guard/', 'mine'),
    (35, 'controls/earlier_runs/', 'guard/controls/', 'guard/', 'mine'),
    (42, 'session_sample/', 'guard/', 'guard/', 'session'),
    (46, 'focused/', '', '', 'mine'),
    (50, 'toolchain.txt', 'focused/', '', 'mine'),  # added for run s2
    (51, 'focused_run/', '', '', 'mine'),
    (52, 'place_v4.py', 'focused_run/', '', 'mine'),
    (54, 'session_cmp_of_five_outputs.txt', 'focused_run/', '', 'session'),
    (56, 'paper/', '', '', 'mine'),
    (60, 'process/', '', '', 'mine'),
    (61, 'process/session/', 'process/', 'process/', 'session'),
    (65, 'process/subagent/', 'process/', 'process/', 'mine'),
    (65, 'README.txt', 'process/subagent/', 'process/', 'mine'),
    (66, 'text/', 'process/subagent/', 'process/', 'mine'),
    (73, 'process/session/untracked_list_digest.txt', '', '', 'session'),
]
say('1. names of the README list: (R) the README rule, (B) the folder of the bullet that holds the name')
mis = 0
for line, name, own, parent, whose in NAMES:
    nested = own != '' and own == parent  # the name heads a nested bullet, or sits inside one
    # (R): "a path is relative to this folder, and a name in a nested bullet to its parent bullet's folder"
    in_nested_bullet = parent != '' and (own == parent or own.startswith(parent))
    r_path = (parent if in_nested_bullet else '') + name
    b_path = own + name
    if whose == 'session':
        say(f'  line {line}: {name!r} -> (R) {r_path} | (B) {b_path} | the session\'s path, not in this tree')
        continue
    r_ok = os.path.exists(os.path.join(E, r_path.rstrip('/')))
    b_ok = os.path.exists(os.path.join(E, b_path.rstrip('/')))
    if not r_ok:
        mis += 1
    say(f'  line {line}: {name!r} -> (R) {r_path} {"exists" if r_ok else "DOES NOT EXIST"} | '
        f'(B) {b_path} {"exists" if b_ok else "DOES NOT EXIST"}')
say(f'  names of this tree that the README rule (R) sends to a path that does not exist: {mis}')

# 2. contents
for sub in ['process/subagent', 'guard/controls/earlier_runs']:
    d = os.path.join(E, sub)
    names = sorted(os.listdir(d)) if os.path.isdir(d) else None
    say(f'2. E/{sub}/: {names}')
inv = [n for n in (os.listdir(os.path.join(E, 'guard/controls/earlier_runs'))
                   if os.path.isdir(os.path.join(E, 'guard/controls/earlier_runs')) else [])
       if 'invocation' in n]
for n in inv:
    t = open(os.path.join(E, 'guard/controls/earlier_runs', n), encoding='utf-8').read()
    harness = sorted(set(re.findall(r'[A-Za-z0-9_]+\.py', t)))
    cand = sorted(set(re.findall(r'candidate_v[0-9]+\.sh', t)))
    say(f'  {n}: .py names {harness}; candidate names {cand}; mentions "cs": {"cs" in t}, "ci_": {"ci_" in t}')
# added for run s2: the invocation records of r9 (inside earlier_runs/run_cs_r9/) and of the two r10 run folders
for sub in ['guard/controls/earlier_runs/run_cs_r9', 'guard/controls/run_cs_r10', 'guard/controls/run_ci_r10']:
    p = os.path.join(E, sub, 'invocation.txt')
    if not os.path.isfile(p):
        say(f'2b. E/{sub}/invocation.txt: not a file; the folder holds {sorted(os.listdir(os.path.join(E, sub))) if os.path.isdir(os.path.join(E, sub)) else None}')
        continue
    first = open(p, encoding='utf-8').read().split('\n')[0]
    harness = re.findall(r'/([A-Za-z0-9_]+\.py)', first)
    cand = re.findall(r'candidate_v[0-9]+\.sh', first)
    rest = re.findall(r"'(CS|CI)', '(r[0-9]+)'", first)
    grp = re.findall(r"'--groups', '([^']*)'", first)
    say(f'2b. E/{sub}/invocation.txt line 1: harness {harness}; volume and run {rest}; candidate {cand}; --groups {grp}')

# 3. modes
odd, nonreg, nfiles = [], [], 0
for root, dirs, files in os.walk(PLACE):
    for n in dirs + files:
        p = os.path.join(root, n)
        st = os.lstat(p)
        if stat.S_ISDIR(st.st_mode):
            continue
        if not stat.S_ISREG(st.st_mode):
            nonreg.append(short(p))
            continue
        nfiles += 1
        if stat.S_IMODE(st.st_mode) != 0o644:
            odd.append(f'{short(p)} {oct(stat.S_IMODE(st.st_mode))}')
say(f'3. files under the place root: {nfiles}; mode other than 0644: {len(odd)}; not a regular file or directory: '
    f'{len(nonreg)}')
for x in odd[:20] + nonreg[:20]:
    say('  ' + x)


# 4. blob ids
def blob(p):
    b = open(p, 'rb').read()
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), hashlib.sha256(b).hexdigest(), len(b)


for name, p, want in [('base driver (OPEN/base_driver)', OPEN + '/base_driver/verify_plateau_slide_failure.sh',
                       '6d086d941c406792abc5f8c7059333990132ee20'),
                      ('candidate v4 (A/guard)', A + '/guard/verify_plateau_slide_failure_candidate_v4.sh',
                       'ceb127cfe17b08f06be7ea08f3981569c935b7fc')]:
    g, s, n = blob(p)
    say(f'4. {name}: git blob {g} ({"equals" if g == want else "DIFFERS FROM"} the message\'s {want[:8]}...); '
        f'sha256 {s[:8]}...; {n} bytes')


# 5. lines
def grep(p, pat, flags=0, limit=12):
    hits = [(i, l.rstrip('\n')) for i, l in enumerate(open(p, encoding='utf-8'), 1) if re.search(pat, l, flags)]
    say(f'5. {short(p)} /{pat}/: {len(hits)} line(s)')
    for i, l in hits[:limit]:
        say(f'  {i}: {l.strip()[:200]}')


grep(A + '/guard/verify_plateau_slide_failure_candidate_v4.sh', r'Nothing was created, built or written')
grep(OPEN + '/commission_nsc.txt', r'archives belonging to docs/')
grep(A + '/text/main_text_v3.md', r'both histories|^\*\*History [uv]|History u|History v')
grep(A + '/text/main_text_v3.md', r'Parity\.blank|one field')
grep(A + '/text/main_text_v3.md', r'^### A[0-9]|reading question|Limits of the placed script')
grep(OPEN + '/prior_report_c03ea00f.md', r'Parity\.blank')
with open(f'{A}/text/review_checks_4_{label}.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
