"""Separation check (brief step 5(c); commission §11 "the separation of the window proof from O1 and the final
contradiction"). Reads the three new modules (arguments), the statements file and OPEN/lean_files_nonreplay.txt; walks
import lines only of files on that list (a *Replay* module met in an import line is recorded by name and never
opened); prints every file it opened. Exit 0 iff:
 (1) neither module 1 nor module 2 imports module 3 or TurmiteLean.Parity.All, directly or transitively;
 (2) the texts of modules 1 and 2 contain none of the names of [S16]–[S23], blankCore, blankRing, blankLap10Trace,
     visitedIter_nine_blank, visitedIter_thirteen_blank (substring test);
 (3) for each declaration of modules 1 and 2, the new declarations its proof names (identifier test, code only) are
     all earlier declarations of modules 1–2; in particular the proofs of [S8]–[S15] name no declaration of module 3.
It also lists every `Classical.byContradiction` / `absurd` site of modules 1 and 2 with its declaration and the new
names that declaration uses. Usage: python3 -I separation_check.py <statements> <nonreplay list> <m1> <m2> <m3>"""
import re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
st_path, nr_path, m1, m2, m3 = sys.argv[1:6]
OPENED = []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
st = rd(st_path)
fixed = re.findall(r'\*\*\[(S\d+)\] ([A-Za-z0-9_]+)\*\*', st)
LAB = {n: l for l, n in fixed}
M3NAMES = [n for l, n in fixed if int(l[1:]) >= 16]
SEPW = ['blankCore', 'blankRing', 'blankLap10Trace', 'visitedIter_nine_blank', 'visitedIter_thirteen_blank'] + M3NAMES
NR = set(l.strip() for l in rd(nr_path).split('\n') if l.strip())
NEW = {'TurmiteLean.Parity.ReturnChronology': m1, 'TurmiteLean.Parity.Stage13ReturnWindow': m2,
       'TurmiteLean.Parity.Stage13ReachabilityExclusion': m3}
REPLAY = set()
def imports_of(mod):
    if 'Replay' in mod:
        REPLAY.add(mod)
        return []
    if mod in NEW:
        p = NEW[mod]
    else:
        rel = mod.replace('.', '/') + '.lean'
        if rel not in NR:
            return []
        p = REPO + '/' + rel
    return [l.split()[1] for l in rd(p).split('\n') if l.startswith('import ')]
def closure(mod):
    seen, stack = set(), [mod]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(imports_of(x))
    return seen
fail = 0
L = []
for mod in ('TurmiteLean.Parity.ReturnChronology', 'TurmiteLean.Parity.Stage13ReturnWindow'):
    direct = imports_of(mod)
    c = closure(mod)
    bad = [x for x in ('TurmiteLean.Parity.Stage13ReachabilityExclusion', 'TurmiteLean.Parity.All') if x in c]
    L.append('(1) %s: direct imports %s; transitive closure %d modules; contains module 3 or All: %s'
             % (mod, direct, len(c) - 1, bad or 'no'))
    fail += bool(bad)
texts = {1: rd(m1), 2: rd(m2), 3: rd(m3)}
for k in (1, 2):
    sep = [w for w in SEPW if w in texts[k]]
    L.append('(2) module %d text: separation words present: %s' % (k, sep or 'none'))
    fail += bool(sep)
gen = re.compile(r'^theorem (\S+)')
decls = []
for k in (1, 2, 3):
    lines = texts[k].split('\n')
    code = strip_comments(texts[k]).split('\n')
    i = 0
    while i < len(lines):
        mm = gen.match(lines[i])
        if not mm:
            i += 1
            continue
        j = i + 1
        while j < len(lines) and (lines[j] == '' or lines[j][0] in ' \t'):
            j += 1
        decls.append((k, mm.group(1), '\n'.join(code[i:j])))
        i = j
names = [n for _, n, _ in decls]
for idx, (k, n, code) in enumerate(decls):
    body = code[code.find(':=') + 2:]
    used = [m for m in names if m != n and re.search(r'(?<![\w.])' + re.escape(m) + r'(?![\w])', body)]
    later = [m for m in used if names.index(m) > idx]
    m3used = [m for m in used if m in M3NAMES]
    tag = LAB.get(n, 'helper')
    if k in (1, 2):
        L.append('(3) module %d [%s] %s uses new: %s' % (k, tag, n, ', '.join('%s[%s]' % (m, LAB.get(m, 'helper')) for m in used) or 'none'))
        if later or m3used:
            fail += 1
            L.append('    FAIL: uses a later or a module-3 declaration: %s %s' % (later, m3used))
        for t in ('Classical.byContradiction', 'absurd'):
            c = len(re.findall(r'(?<![\w.])' + re.escape(t) + r'(?![\w])', body))
            if c:
                L.append('    %s x%d in [%s] %s' % (t, c, tag, n))
    else:
        L.append('(3) module 3 [%s] %s uses new: %s' % (tag, n, ', '.join('%s[%s]' % (m, LAB.get(m, 'helper')) for m in used) or 'none'))
L.append('Replay module names met in import lines (never opened): %s' % sorted(REPLAY))
L.append('files opened (%d):' % len(OPENED))
L += ['  ' + p for p in OPENED]
L.append('SEPARATION CHECK ' + ('PASS' if fail == 0 else 'FAIL (%d)' % fail))
print('\n'.join(L))
sys.exit(0 if fail == 0 else 1)
