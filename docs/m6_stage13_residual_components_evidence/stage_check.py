"""Pre-copy and post-copy check of the evidence placement of the m6-stage13-residual-components milestone. Reads the
manifest (one `source<TAB>destination name` per line; sources relative to the scratch directory), every manifest source,
and -- in mode `post` -- every destination file named by the manifest (cmp-style byte comparison) and the NAMES in the
evidence directory (a listing; no other file is read). Prints the files it opened.
Checks (mode `pre`): every source exists; no two entries share a destination; no destination exists yet; per source,
the number of lines holding one of the six forbidden words (assembled at run time) and the number of occurrences of a
path component under a `Claude/` directory other than `turmite-lean` (counted, never printed).
Checks (mode `post`): every destination exists and is byte-identical to its source; the evidence directory holds
exactly the manifest's destinations plus the files listed as already present.
Usage: python3 -I stage_check.py pre|post <scratch dir> <manifest> <evidence dir> [<already present> ...]"""
import os
import re
import sys

mode, S, man, ev = sys.argv[1:5]
present = sys.argv[5:]
opened = [man]
pairs = []
for line in open(man, encoding='utf-8').read().split('\n'):
    if line.strip():
        src, dst = line.split('\t')
        pairs.append((os.path.join(S, src), dst))
dsts = [d for _, d in pairs]
problems = []
if len(set(dsts)) != len(dsts):
    problems.append('duplicate destination names')
words = ['so' + 'rry', 'ad' + 'mit', 'ax' + 'iom', 'native' + '_decide', 'un' + 'safe', 'implemented' + '_by']
comp = re.compile(r'Claude/([A-Za-z0-9_.-]+)')
print('manifest entries:', len(pairs))
for src, dst in pairs:
    if not os.path.isfile(src):
        problems.append('missing source ' + src)
        continue
    opened.append(src)
    data = open(src, 'rb').read()
    text = data.decode('utf-8', errors='replace')
    nword = sum(1 for l in text.split('\n') if any(w in l for w in words))
    other = sum(1 for m in comp.finditer(text) if m.group(1) != 'turmite-lean')
    if other:
        problems.append('a path component other than turmite-lean under Claude/ in ' + src)
    line = '%-48s %8d bytes  forbidden-word lines %3d  other Claude/ components %d' % (dst, len(data), nword, other)
    if mode == 'pre':
        if os.path.lexists(os.path.join(ev, dst)):
            problems.append('destination exists already: ' + dst)
    else:
        dp = os.path.join(ev, dst)
        if not os.path.isfile(dp):
            problems.append('destination missing: ' + dst)
            line += '  MISSING'
        else:
            opened.append(dp)
            same = open(dp, 'rb').read() == data
            line += '  identical' if same else '  DIFFERS'
            if not same:
                problems.append('destination differs: ' + dst)
    print(line)
names = sorted(os.listdir(ev))
expected = sorted(set(dsts) | set(present)) if mode == 'post' else sorted(present)
if mode == 'post':
    extra = [n for n in names if n not in expected]
    missing = [n for n in expected if n not in names]
else:
    extra = [n for n in names if n not in expected]
    missing = [n for n in expected if n not in names]
print('evidence directory names (listing only): %d; expected %d; unexpected %s; missing %s'
      % (len(names), len(expected), extra, missing))
if extra or missing:
    problems.append('evidence directory listing differs from the expectation')
for p in problems:
    print('PROBLEM', p)
print('files opened (%d):' % len(opened))
for p in opened:
    print('  ' + p)
print('STAGE CHECK', mode, 'FAIL' if problems else 'PASS')
sys.exit(1 if problems else 0)
