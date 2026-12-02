"""c1_static_v3.py -- the static controls C1 of brief_nsc.md for candidate v3 against the BASE (the placed script of
c03ea00f, read from its OPEN copy). In-process only (difflib, re, compile); starts no process. Writes (exclusive
create) guard/c1_static_v3.txt under A and prints it.
  C1.1 the reserved list `historical`: 80 names, the candidate's equal to the base's in order (also to the accepted
       verifier's copy), both extracted by the same regular expression;
  C1.2 the difference candidate - base by difflib: every changed base line and every changed candidate line is a
       comment line (the shell header, or a Python comment inside the guard) or lies in the discovery block (base
       267-281; the candidate's block from `queue, visited, position =` to its last `queue.append(...)`);
  C1.3 the forbidden calls: none of os.path.lexists, os.path.exists, os.path.isdir, os.path.islink, os.path.samefile,
       os.walk in the candidate, and every realpath call with strict=True (counted in the base for comparison);
  C1.4 the guard program (the here-document) of each version compiles (compile() only, nothing executed);
  C1.5 the non-comment lines outside the discovery block are equal, in order, between base and candidate.
(sh -n is run by the command that starts this script; its exit is recorded beside this file's output.)"""
import difflib
import hashlib
import re
import sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
BASE = SP + '/nsc_inputs_open/base_driver/verify_plateau_slide_failure.sh'
VERIFIER = SP + '/nsc_inputs_open/verify_parity_c03ea00f.sh'
CAND = A + '/guard/verify_plateau_slide_failure_candidate_v3.sh'
OUT = A + '/guard/c1_static_v3.txt'
out = []


def say(s=''):
    out.append(s)


def historical_of(text):
    block = re.search(r"historical = \[(.*?)\]", text, re.S).group(1)
    return re.findall(r"'([^']+)'", block)


def program_of(text):
    s = text.index("<<'GUARD'\n") + len("<<'GUARD'\n")
    e = text.index('\nGUARD\n', s)
    return text[s:e + 1]


base_b, cand_b = open(BASE, 'rb').read(), open(CAND, 'rb').read()
base_t, cand_t = base_b.decode('utf-8'), cand_b.decode('utf-8')
say(f'C1 of candidate v3: {CAND}')
say(f'  candidate: {len(cand_t.splitlines())} lines, {len(cand_b)} bytes, sha256 {hashlib.sha256(cand_b).hexdigest()}')
say(f'  base:      {len(base_t.splitlines())} lines, {len(base_b)} bytes, sha256 {hashlib.sha256(base_b).hexdigest()}')
ok = {}

# C1.1
hb, hc, hv = historical_of(base_t), historical_of(cand_t), historical_of(open(VERIFIER, encoding='utf-8').read())
ok['C1.1'] = len(hb) == 80 and len(set(hb)) == 80 and hc == hb and hv == hb
say(f'C1.1 reserved list: base {len(hb)} names ({len(set(hb))} distinct), candidate {len(hc)}, verifier copy {len(hv)}; '
    f'candidate == base in order: {hc == hb}; base == verifier: {hv == hb}; first {hc[0]!r}, last {hc[-1]!r} -> '
    f'{"PASS" if ok["C1.1"] else "FAIL"}')

# C1.2
bl, cl = base_t.split('\n')[:-1], cand_t.split('\n')[:-1]
c_start = next(i for i, l in enumerate(cl) if l.startswith('        queue, visited, position = '))
c_end = max(i for i, l in enumerate(cl) if l == "                    queue.append((label + '/' + found_name, path))")
B_START, B_END = 266, 281   # base lines 267-281, 0-based start
assert bl[B_START].strip() == 'try:' and 'archives.setdefault' in bl[B_END - 1]


def is_comment(line):
    return line.lstrip().startswith('#')


sm = difflib.SequenceMatcher(a=bl, b=cl, autojunk=False)
hunks, added, removed, bad = 0, 0, 0, []
for tag, i1, i2, j1, j2 in sm.get_opcodes():
    if tag == 'equal':
        continue
    hunks += 1
    removed += i2 - i1
    added += j2 - j1
    say(f'  opcode {tag:7s} base {i1 + 1}-{i2} ({i2 - i1} lines) -> candidate {j1 + 1}-{j2} ({j2 - j1} lines)')
    for i in range(i1, i2):
        if not (is_comment(bl[i]) or B_START <= i < B_END):
            bad.append(f'base line {i + 1} is neither a comment nor in the discovery block: {bl[i]!r}')
    for j in range(j1, j2):
        if not (is_comment(cl[j]) or c_start <= j <= c_end):
            bad.append(f'candidate line {j + 1} is neither a comment nor in the discovery block: {cl[j]!r}')
header_end_c = next(i for i, l in enumerate(cl) if l == 'set -eu')
changed_c = [j for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag != 'equal' for j in range(j1, j2)]
regions = sorted({'header comment (candidate 2-%d)' % header_end_c if j < header_end_c else
                  ('discovery block (candidate %d-%d)' % (c_start + 1, c_end + 1) if c_start <= j <= c_end
                   else 'guard comment (candidate line %d)' % (j + 1)) for j in changed_c})
ok['C1.2'] = not bad
say(f'C1.2 difference (difflib, line based): {hunks} changed regions, {removed} base lines replaced or removed, {added} '
    f'candidate lines added or replacing; discovery block in the candidate: lines {c_start + 1}-{c_end + 1}')
for b in bad:
    say('  ' + b)
for r in regions:
    say(f'  changed lines lie in: {r}')
say(f'  -> {"PASS" if ok["C1.2"] else "FAIL"} (only comment lines and the discovery block differ)')

# C1.3
tokens = ['os.path.lexists', 'os.path.exists', 'os.path.isdir', 'os.path.islink', 'os.path.samefile', 'os.walk']
counts = {t: (base_t.count(t), cand_t.count(t)) for t in tokens}
real_c = [m.start() for m in re.finditer(r'realpath\(', cand_t)]
real_b = [m.start() for m in re.finditer(r'realpath\(', base_t)]


def call_text(text, at):
    depth, k = 0, text.index('(', at)
    for n in range(k, len(text)):
        depth += {'(': 1, ')': -1}.get(text[n], 0)
        if depth == 0:
            return text[at:n + 1]
    return text[at:]


calls_c = [call_text(cand_t, at) for at in real_c]
calls_b = [call_text(base_t, at) for at in real_b]
ok['C1.3'] = all(c == 0 for _, c in counts.values()) and all('strict=True' in c for c in calls_c)
for t, (b, c) in counts.items():
    say(f'C1.3 {t}: base {b}, candidate {c}')
say(f'C1.3 realpath calls: base {len(calls_b)} {calls_b}; candidate {len(calls_c)} {calls_c}; every candidate call '
    f'with strict=True: {all("strict=True" in c for c in calls_c)} -> {"PASS" if ok["C1.3"] else "FAIL"}')

# C1.4
for name, text in (('base', base_t), ('candidate', cand_t)):
    prog = program_of(text)
    try:
        compile(prog, '<guard>', 'exec')
        res = 'compiles'
        ok['C1.4 ' + name] = True
    except SyntaxError as error:
        res = f'SyntaxError {error}'
        ok['C1.4 ' + name] = False
    say(f'C1.4 the guard program of the {name}: {len(prog.splitlines())} lines, sha256 '
        f'{hashlib.sha256(prog.encode("utf-8")).hexdigest()}: {res}')

# C1.5
nb = [l for i, l in enumerate(bl) if not is_comment(l) and not (B_START <= i < B_END)]
nc = [l for j, l in enumerate(cl) if not is_comment(l) and not (c_start <= j <= c_end)]
ok['C1.5'] = nb == nc
say(f'C1.5 non-comment lines outside the discovery block: base {len(nb)}, candidate {len(nc)}, equal in order: '
    f'{nb == nc} -> {"PASS" if ok["C1.5"] else "FAIL"}')
say('RESULT: ' + ('ALL PASS' if all(ok.values()) else 'FAILED: ' + ', '.join(k for k, v in ok.items() if not v)))
with open(OUT, 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('\n'.join(out))
sys.exit(0 if all(ok.values()) else 1)
