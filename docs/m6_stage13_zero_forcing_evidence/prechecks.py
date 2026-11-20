"""Step-4 pre-checks over the two new modules of the m6-stage13-zero-forcing milestone (read-only with respect to the
repository). Adapted by this milestone's agent from the previous milestone agent's prechecks.py (a read-only model).
Checks, per module: the declarations found by the statement generator's line-anchored regex (module 2: exactly the 43
fixed names of the statements file, in its order; module 1: theorems only); no docstring or comment line starting with
a declaration or scope keyword; none of the six forbidden words anywhere (substring test; the words are assembled below
so that this script does not contain them); no if_pos / if_neg / #eval / #reduce / example / +kernel anywhere; `open
Classical` exactly once, on the line after the `namespace` line; the words `instance` / `structure` / `class` nowhere
(word test and substring test); module 1's text free of the words of the brief's §0 (E4) (substring test, and for
`blank` also case-insensitively); no import of TurmiteLean.Parity.All; the import lines and the transitive import
closure (import lines of non-Replay sources only; a *Replay* module met in an import line is recorded by name and never
opened); a clash check of every new name and both module names against the prior printed signatures
(PREV/theorem_statements.txt), against the tracked Lean sources listed by `git ls-files` (TurmiteLean.lean,
TurmiteLean/, scripts/) minus the *Replay* modules, the two generated statement listings and the two new modules, and
against the tracked file NAMES; names free of ? and '. Writes a `#check @name` file for every declaration found.
EVERY file opened is printed at the end.
Usage: python3 -I prechecks.py <statements_s13zf.md> <module1.lean> <module2.lean> <out #check .lean>"""
import os, re, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
PREV = REPO + '/docs/m6_stage13_residual_components_evidence/theorem_statements.txt'
OPENED = []
def rd(p, **kw):
    OPENED.append(p)
    return open(p, encoding='utf-8', **kw).read()
stmts_path, m1_path, m2_path, check_out = sys.argv[1:5]
stext = rd(stmts_path)
fixed = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*', stext)
assert len(fixed) == 43, len(fixed)
FIXED = [n for _, n in fixed]
DEFS = [n for l, n in fixed if l.startswith('D')]
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
kw = re.compile(r'^\s*(theorem|def|structure|instance|class|abbrev|inductive|noncomputable|namespace|section|end)\b')
WORDS = ['sor' + 'ry', 'ad' + 'mit', 'ax' + 'iom', 'native' + '_decide', 'un' + 'safe', 'implemented' + '_by']
E4 = ['lapIter', 'visitedIter', 'blank', 'emptyVisited', 'stage13', 'stage14', 'originIter', 'stageCertificate',
      'historyParity', 'lapSymbols', 'visitCount', 'Exchanged', 'itinerary']
other = re.compile(r'if_pos|if_neg|#eval|#reduce|\bexample\b|\+kernel')
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
fail = 0
names_by = {}
for tag, path in (('module 1', m1_path), ('module 2', m2_path)):
    src = rd(path)
    lines = src.split('\n')
    code = strip_comments(src)
    clines = code.split('\n')
    names = [mm.group(1) for l in lines for mm in [gen.match(l)] if mm]
    names_by[tag] = names
    kinds = {}
    for l in lines:
        mm = re.match(r'^(?:noncomputable\s+)?(def|theorem|abbrev|structure|inductive|instance)\s', l)
        if mm:
            kinds[mm.group(1)] = kinds.get(mm.group(1), 0) + 1
    imports = [l for l in lines if l.startswith('import ')]
    nlines = len(lines) - (1 if lines[-1] == '' else 0)
    width = max(len(l) for l in lines)
    print(f'== {tag} {os.path.basename(path)}: {nlines} lines (max width {width} characters); imports {imports}; '
          f'declarations {len(names)} {kinds}')
    if tag == 'module 2':
        ok = names == FIXED
        print('  declarations equal the 43 fixed names, in the order of the statements file:', ok)
        fail += not ok
        nd = [n for n in names if n not in DEFS and not any(l.startswith('theorem ' + n + ' ') for l in lines)]
        print('  non-definition declarations that are not theorems:', nd)
        fail += bool(nd)
    else:
        nt = [l[:60] for l in lines if gen.match(l) and not l.startswith('theorem ')]
        print('  declarations that are not theorems:', nt)
        fail += bool(nt)
        e4 = [w for w in E4 if w in src]
        e4ci = 'blank' in src.lower()
        print('  words of §0 (E4) anywhere in the text (substring test):', e4, '; `blank` case-insensitively:', e4ci)
        fail += bool(e4) + e4ci
    bad_kw = []
    for n, (l, cl) in enumerate(zip(lines, clines), 1):
        if kw.match(l) and not gen.match(l):
            if not (re.match(r'^(namespace|end)\b', l) and cl.strip() == l.strip()):
                bad_kw.append((n, l[:70]))
        if gen.match(l) and cl.strip() != l.strip():
            bad_kw.append((n, 'declaration regex matches inside a comment: ' + l[:50]))
    print('  keyword-start lines inside docstrings/comments:', bad_kw)
    f1 = [w for w in WORDS if w in src]
    f2 = other.findall(src)
    print('  the six forbidden words anywhere (substring test):', f1, '; if_pos/if_neg/#eval/#reduce/example/+kernel:', f2)
    ns = [n for n, l in enumerate(lines, 1) if l.startswith('namespace ')]
    oc = [n for n, l in enumerate(lines, 1) if l.strip() == 'open Classical']
    oc_ok = len(ns) == 1 and oc == [ns[0] + 1] and lines[ns[0] - 1] == 'namespace TurmiteLean.Parity'
    print('  namespace lines:', ns, '; `open Classical` lines:', oc, '; exactly once, right after the namespace:', oc_ok)
    d2 = re.findall(r'\binstance\b', src); d3 = re.findall(r'\bstructure\b', src); d4 = re.findall(r'\bclass\b', src)
    sub = [w for w in ('instance', 'structure', 'class') if w in src]
    print('  `instance` / `structure` / `class` (word test):', d2, d3, d4, '; (substring test):', sub)
    imp_all = any(l.strip() == 'import TurmiteLean.Parity.All' for l in lines)
    print('  imports TurmiteLean.Parity.All:', imp_all)
    fail += bool(bad_kw) + bool(f1) + bool(f2) + (not oc_ok) + bool(d2) + bool(d3) + bool(d4) + bool(sub) + imp_all
    current = None
    for n, l in enumerate(clines, 1):
        g = gen.match(lines[n - 1])
        if g:
            current = g.group(1)
        for tok in ('decide', 'rfl', 'show', 'unfold', 'simp', 'omega', 'set_option'):
            for _ in re.finditer(r'\b' + tok + r'\b', l):
                print(f'  {tok} at line {n} in {current}: {l.strip()[:110]}')
REPLAY_MET = []
NEW = {'TurmiteLean.Parity.PairChangeConstraints': m1_path, 'TurmiteLean.Parity.Stage13ZeroForcing': m2_path}
def imports_of(mod):
    if 'Replay' in mod:
        REPLAY_MET.append(mod)
        return []
    p = NEW.get(mod, f'{REPO}/' + mod.replace('.', '/') + '.lean')
    if not os.path.exists(p):
        return None
    return [l.split()[1] for l in rd(p).split('\n') if l.startswith('import ')]
def closure(mod):
    seen, stack = set(), [mod]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(imports_of(x) or [])
    return seen
for mod in NEW:
    c = closure(mod)
    outside = sorted(x for x in c if not x.startswith('TurmiteLean'))
    print(f'closure of {mod}: {len(c) - 1} modules besides itself ({len(c) - 1 - len(outside)} of them TurmiteLean '
          f'modules; outside the repository: {outside})')
    print(f'  {mod} imports a *Replay* module (transitively): {any("Replay" in x for x in c)}; imports '
          f'TurmiteLean.Parity.All (transitively): {"TurmiteLean.Parity.All" in c}')
print('Replay module names met in import lines (never opened):', sorted(set(REPLAY_MET)))
allnames = names_by['module 1'] + names_by['module 2']
print('declarations found by the generator regex:', len(allnames), '(module 1:', len(names_by['module 1']),
      '; module 2:', len(names_by['module 2']), ')')
sig = rd(PREV)
SKIP = {'scripts/TheoremStatements.lean', 'scripts/parity/TheoremStatements.lean',
        'TurmiteLean/Parity/PairChangeConstraints.lean', 'TurmiteLean/Parity/Stage13ZeroForcing.lean'}
listed = subprocess.run(['git', '-C', '/Users/liamwelsh/Claude/turmite-lean', 'ls-files', '-z', '--', 'TurmiteLean.lean',
                         'TurmiteLean/', 'scripts/'], capture_output=True, check=True).stdout.decode('utf-8').split('\0')
allnames_files = subprocess.run(['git', '-C', '/Users/liamwelsh/Claude/turmite-lean', 'ls-files', '-z'],
                                capture_output=True, check=True).stdout.decode('utf-8').split('\0')
others, skipped = [], []
for f in listed:
    if not f.endswith('.lean'):
        continue
    if 'Replay' in f or f in SKIP:
        skipped.append(f)
        continue
    full = os.path.join(REPO, f)
    assert not os.path.islink(full), full
    others.append(full)
print('not read (do-not-open list / generated listings / the new modules):', sorted(skipped))
print('tracked Lean sources read for the clash check (git ls-files names):', len(others))
otext = {p: rd(p, errors='replace') for p in others}
clash = 0
for n in allnames:
    hits = []
    if re.search(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', sig):
        hits.append('word in printed signatures')
    for p, t in otext.items():
        if re.search(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', t) or re.search(r'\.' + re.escape(n) + r'\b', t):
            hits.append('use in ' + p)
    if hits:
        clash += 1
        print('CLASH', n, hits[:4])
print(f'clash check: {len(allnames)} new names against {len(otext)} other Lean sources and the prior printed '
      f'signatures: {clash} clashes')
for m in ('PairChangeConstraints', 'Stage13ZeroForcing'):
    refs = [p for p, t in otext.items() if re.search(r'(?<![\w])' + m + r'(?![\w])', t)
            and not p.endswith('/TurmiteLean/Parity/All.lean')]
    fnames = [f for f in allnames_files if os.path.basename(f).startswith(m + '.') or ('/' + m + '/') in f]
    if re.search(r'(?<![\w])' + m + r'(?![\w])', sig) or refs or fnames:
        print('MODULE NAME CLASH', m, refs[:3], fnames[:3]); clash += 1
print('module names checked against the printed signatures, every read source except All.lean, and every tracked '
      'file name: PairChangeConstraints, Stage13ZeroForcing')
names_ok = all(("'" not in n and '?' not in n) for n in allnames)
print("names free of ? and ':", names_ok)
fail += clash + (not names_ok)
with open(check_out, 'w', encoding='utf-8') as f:
    f.write('import TurmiteLean.Parity.Stage13ZeroForcing\n\n')
    for n in allnames:
        f.write(f'#check @TurmiteLean.Parity.{n}\n')
print('#check file written:', check_out, len(allnames), 'names')
print('files opened (%d, each once per read):' % len(OPENED))
for p in OPENED:
    print('  ' + p)
print('PRECHECKS', 'PASS' if fail == 0 else f'FAIL ({fail})')
sys.exit(0 if fail == 0 else 1)
