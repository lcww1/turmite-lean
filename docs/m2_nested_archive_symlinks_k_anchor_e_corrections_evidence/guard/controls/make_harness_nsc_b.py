"""make_harness_nsc_b.py (made from make_harness_nsc.py: only its paths, the source sha256 and this line differ;
source = controls/nsc_guard_controls.py, parts = controls/harness_patch_parts_b.txt) -- as make_harness_nsc.py, which makes controls/nsc_guard_controls.py from controls/gka_guard_controls_v2_copy.py (a byte copy
of OPEN/prior_controls/gka_guard_controls_v2.py, checked by its sha256) by the patches of
controls/harness_patch_parts.txt: each OLD text (whole lines) must occur exactly once, beginning at the start of a line
and ending at the end of one, and is replaced by its NEW text, in the order of the file. Writes (exclusive create)
controls/nsc_guard_controls.py and controls/make_harness_nsc_log.txt; compiles the result (compile() only, nothing
executed). Starts no process. Usage: python3 -I make_harness_nsc.py"""
import hashlib

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
SRC = A + '/controls/nsc_guard_controls.py'
SRC_SHA = '3125ef3500e32adf3532b9a0a9e4515bd0a9d6aabf287af9b9c2a689746387f7'
PARTS = A + '/controls/harness_patch_parts_b.txt'
OUT = A + '/controls/nsc_guard_controls_b.py'
LOG = A + '/controls/make_harness_nsc_b_log.txt'


def sha(b):
    return hashlib.sha256(b).hexdigest()


src = open(SRC, 'rb').read()
assert sha(src) == SRC_SHA, 'the source is not the harness of the r9 smoke run'
text = src.decode('utf-8')
lines = open(PARTS, encoding='utf-8').read().split('\n')
assert lines[-1] == ''
lines = lines[:-1]
first = next(i for i, l in enumerate(lines) if l.startswith('@@@@ '))
patches, cur, part = [], None, None
for l in lines[first:]:
    if l.startswith('@@@@ PATCH '):
        assert cur is None, l
        cur = dict(title=l[len('@@@@ PATCH '):], old=[], new=[])
        part = None
    elif l == '@@@@ OLD':
        part = 'old'
    elif l == '@@@@ NEW':
        part = 'new'
    elif l == '@@@@ END':
        assert cur is not None and cur['old'] and cur['new'], cur
        patches.append(cur)
        cur, part = None, None
    else:
        assert l.startswith('@@@@') is False and part is not None, ('a line outside OLD/NEW', l)
        cur[part].append(l)
assert cur is None
log = [f'make_harness_nsc_b.py: source {SRC} sha256 {SRC_SHA} ({len(text.splitlines())} lines); parts {PARTS} sha256 '
       f'{sha(open(PARTS, "rb").read())}; {len(patches)} patches']
for p in patches:
    old, new = '\n'.join(p['old']), '\n'.join(p['new'])
    count = text.count(old)
    assert count == 1, (p['title'], 'occurs', count)
    at = text.index(old)
    assert (at == 0 or text[at - 1] == '\n') and text[at + len(old)] == '\n', (p['title'], 'not whole lines')
    line_no = text[:at].count('\n') + 1
    text = text[:at] + new + text[at + len(old):]
    log.append(f'  {p["title"]}: OLD {len(p["old"])} lines at line {line_no} of the text so far -> NEW {len(p["new"])} '
               f'lines')
compile(text, OUT, 'exec')
out = text.encode('utf-8')
with open(OUT, 'xb') as f:
    f.write(out)
log.append(f'wrote {OUT}: {len(text.splitlines())} lines, {len(out)} bytes, sha256 {sha(out)}; it compiles')
with open(LOG, 'x', encoding='utf-8') as f:
    f.write('\n'.join(log) + '\n')
print('\n'.join(log))
