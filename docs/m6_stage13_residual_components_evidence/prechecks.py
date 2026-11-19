"""Step-5 pre-checks over the three new modules of the m6-stage13-residual-components milestone (read-only with respect to
the repository). Adapted by this milestone's agent from the m6-stage11-residual-components agent's prechecks.py
(scratchpad/s11res/). Checks: the declarations found by the generator regex are exactly the 52 fixed names, each in its
module, in order; no comment or docstring line starting with a declaration keyword or a scope keyword; none of the six
forbidden words anywhere (substring test; the words are assembled below so that this script does not contain them); no
if_pos / if_neg / #eval / #reduce / example / +kernel anywhere; `open Classical` exactly once, on the line after the
`namespace` line; the words `instance` / `structure` / `class` nowhere (word test AND substring test); no `unfold` /
`simp` / `omega` outside comments; every `decide`, `rfl`, `show` and `set_option` listed with its line and declaration;
every `set_option` line is `set_option maxRecDepth <n> in` and the next declaration after it is a theorem;
`Classical.` nowhere outside comments; no import of TurmiteLean.Parity.All; import lines and transitive closure sizes; a
clash check of every new name and the three module names against the prior printed signatures
(PREV/theorem_statements.txt) and the other tracked Lean sources of the repository, taken from `git ls-files` NAMES:
TurmiteLean.lean, TurmiteLean/**/*.lean and scripts/**/*.lean, WITHOUT reading the modules named *Replay*.lean (the
brief's do-not-open list; a declaration clash with them is excluded separately, because the build of
TurmiteLean.Parity.All, which imports them together with the new modules, succeeds) and without the two generated
statement listings scripts/TheoremStatements.lean and scripts/parity/TheoremStatements.lean. docs/, backups/, .lake and
.git are not read (PREV/theorem_statements.txt apart). EVERY file opened is printed at the end.
Usage: python3 -I prechecks.py <statements_s13.md> <out .lean for the #check @ file>"""
import os, re, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
PREV = REPO + '/docs/m6_stage11_residual_components_evidence/theorem_statements.txt'
MODS = ['BlankStage1213', 'Stage13ResidualTarget', 'Stage13Lookahead']
DEFS = ['blankTwo12', 'blankOne12', 'blankStage12', 'blankStage13', 'stage13Corners', 'stage13Candidate', 'stage13Nearby',
        'blankStage14']
OPENED = []
def rd(p, **kw):
    OPENED.append(p)
    return open(p, encoding='utf-8', **kw).read()
stmts_path, check_out = sys.argv[1], sys.argv[2]
stext = rd(stmts_path)
fixed = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*', stext)
def _mod(l):
    k = int(l[1:])
    if l[0] == 'D':
        return 'BlankStage1213' if k <= 4 else ('Stage13ResidualTarget' if k <= 7 else 'Stage13Lookahead')
    return 'BlankStage1213' if k <= 12 else ('Stage13ResidualTarget' if k <= 28 else 'Stage13Lookahead')
fixed_by_mod = {m: [n for l, n in fixed if _mod(l) == m] for m in MODS}
assert sum(len(v) for v in fixed_by_mod.values()) == 52, fixed_by_mod
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
kw = re.compile(r'^\s*(theorem|def|structure|instance|class|abbrev|inductive|noncomputable|namespace|section|end)\b')
WORDS = ['sor' + 'ry', 'ad' + 'mit', 'ax' + 'iom', 'native' + '_decide', 'un' + 'safe', 'implemented' + '_by']
other = re.compile(r'if_pos|if_neg|#eval|#reduce|\bexample\b|\+kernel')
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
fail = 0
allnames = []
for m in MODS:
    src = rd(f'{REPO}/TurmiteLean/Parity/{m}.lean')
    lines = src.split('\n')
    code = strip_comments(src)
    clines = code.split('\n')
    names = [mm.group(1) for l in lines for mm in [gen.match(l)] if mm]
    allnames += names
    kinds = {}
    for l in lines:
        mm = re.match(r'^(?:noncomputable\s+)?(def|theorem|abbrev|structure|inductive|instance)\s', l)
        if mm:
            kinds[mm.group(1)] = kinds.get(mm.group(1), 0) + 1
    imports = [l for l in lines if l.startswith('import ')]
    nlines = len(lines) - (1 if lines[-1] == '' else 0)
    width = max(len(l) for l in lines)
    print(f'== {m}: {nlines} lines (max width {width} characters); imports {imports}; declarations {len(names)} {kinds}')
    order_ok = names == fixed_by_mod[m]
    print('  declarations equal the fixed names of this module, in order:', order_ok)
    fail += not order_ok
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
    print('  the six forbidden words anywhere (substring test):', f1, '; if_pos/if_neg/#eval/#reduce/example/+kernel anywhere:', f2)
    ns = [n for n, l in enumerate(lines, 1) if l.startswith('namespace ')]
    oc = [n for n, l in enumerate(lines, 1) if l.strip() == 'open Classical']
    oc_ok = len(ns) == 1 and oc == [ns[0] + 1] and lines[ns[0] - 1] == 'namespace TurmiteLean.Parity'
    print('  namespace lines:', ns, '; `open Classical` lines:', oc, '; exactly once, right after the namespace:', oc_ok)
    d2 = re.findall(r'\binstance\b', src); d3 = re.findall(r'\bstructure\b', src); d4 = re.findall(r'\bclass\b', src)
    sub = [w for w in ('instance', 'structure', 'class') if w in src]
    d5 = re.findall(r'\bunfold\b', code); d6 = re.findall(r'\bsimp\b', code); d7 = re.findall(r'\bomega\b', code)
    print('  `instance` / `structure` / `class` anywhere (word test):', d2, d3, d4, '; (substring test):', sub,
          '; `unfold` / `simp` / `omega` outside comments:', d5, d6, d7)
    cl_ = [(n, l.strip()[:80]) for n, l in enumerate(clines, 1) if 'Classical.' in l]
    print('  `Classical.` outside comments:', cl_)
    imp_all = any(l.strip() == 'import TurmiteLean.Parity.All' for l in lines)
    print('  imports TurmiteLean.Parity.All:', imp_all)
    fail += bool(bad_kw) + bool(f1) + bool(f2) + (not oc_ok) + bool(d2) + bool(d3) + bool(d4) + bool(sub) + bool(d5)
    fail += bool(d6) + bool(d7) + bool(cl_) + imp_all
    current = None
    for n, l in enumerate(clines, 1):
        g = gen.match(lines[n - 1])
        if g:
            current = g.group(1)
        for tok in ('decide', 'rfl', 'show', 'set_option'):
            for _ in re.finditer(r'\b' + tok + r'\b', l):
                print(f'  {tok} at line {n} in {current}: {l.strip()[:100]}')
    for n, l in enumerate(clines, 1):
        if re.match(r'^\s*set_option\b', l):
            okform = re.fullmatch(r'set_option maxRecDepth \d+ in', l.strip()) is not None and l == l.strip()
            nxt = next((lines[k] for k in range(n, len(lines)) if gen.match(lines[k])), '')
            print(f'  set_option line {n}: form `set_option maxRecDepth <n> in` at column 0: {okform}; next declaration: '
                  f'{nxt[:60]}')
            if not okform or not nxt.startswith('theorem '):
                print('  FAIL set_option line', n); fail += 1
    for l in lines:
        mm = gen.match(l)
        if mm and not l.startswith('theorem ') and mm.group(1) not in DEFS:
            print('  FAIL unexpected non-theorem declaration', mm.group(1)); fail += 1
REPLAY_MET = []
def imports_of(mod):
    p = f'{REPO}/' + mod.replace('.', '/') + '.lean'
    if 'Replay' in mod:
        REPLAY_MET.append(mod)  # never opened (the brief's do-not-open list)
        return []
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
for m in MODS:
    c = closure('TurmiteLean.Parity.' + m)
    src_found = sum(1 for x in c if imports_of(x) is not None)
    print(f'closure of {m}: {len(c) - 1} modules besides itself ({src_found - 1} of them TurmiteLean sources; '
          f'the rest outside the repository: {sorted(x for x in c if imports_of(x) is None)})')
    print(f'  {m} imports a *Replay* module (transitively): {any("Replay" in x for x in c)}')
print('Replay module names met in import lines (never opened):', sorted(set(REPLAY_MET)))
print('declarations found by the generator regex:', len(allnames))
sig = rd(PREV)
SKIP_GEN = {'scripts/TheoremStatements.lean', 'scripts/parity/TheoremStatements.lean'}
listed = subprocess.run(['git', '-C', '/Users/liamwelsh/Claude/turmite-lean', 'ls-files', '-z', '--', 'TurmiteLean.lean',
                         'TurmiteLean/', 'scripts/'], capture_output=True, check=True).stdout.decode('utf-8').split('\0')
others, skipped = [], []
for f in listed:
    if not f.endswith('.lean'):
        continue
    if f in [f'TurmiteLean/Parity/{m}.lean' for m in MODS]:
        continue
    if 'Replay' in f or f in SKIP_GEN:
        skipped.append(f)
        continue
    full = os.path.join(REPO, f)
    assert not os.path.islink(full), full
    others.append(full)
print('not read (do-not-open list / generated listings):', sorted(skipped))
print('tracked Lean sources read for the clash check (git ls-files names):', len(others))
otext = {p: rd(p, errors='replace') for p in others}
clash = 0
for n in allnames:
    hits = []
    if re.search(r'^@?TurmiteLean\.Parity\.' + re.escape(n) + r' :', sig, flags=re.M):
        hits.append('printed signature')
    if re.search(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', sig):
        hits.append('word in printed signatures')
    for p, t in otext.items():
        if re.search(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', t) or re.search(r'\.' + re.escape(n) + r'\b', t):
            hits.append('use in ' + p)
    if hits:
        clash += 1
        print('CLASH', n, hits[:4])
print(f'clash check: {len(allnames)} new names against {len(otext)} other Lean sources and the prior printed signatures: '
      f'{clash} clashes')
for m in MODS:
    refs = [p for p, t in otext.items() if re.search(r'(?<![\w])' + m + r'(?![\w])', t)
            and not p.endswith('/TurmiteLean/Parity/All.lean')]
    if re.search(r'(?<![\w])' + m + r'(?![\w])', sig) or refs:
        print('MODULE NAME CLASH', m, refs[:3]); clash += 1
print('module names checked against the printed signatures and every read source except the new All.lean imports:', MODS)
names_ok = all(("'" not in n and '?' not in n) for n in allnames)
print("names free of ? and ':", names_ok)
fail += clash + (not names_ok) + (len(allnames) != 52)
with open(check_out, 'w', encoding='utf-8') as f:
    f.write('import TurmiteLean.Parity.All\n\n')
    for n in allnames:
        f.write(f'#check @TurmiteLean.Parity.{n}\n')
print('#check file written:', check_out, len(allnames), 'names')
print('files opened (%d, each once per read):' % len(OPENED))
for p in OPENED:
    print('  ' + p)
print('PRECHECKS', 'PASS' if fail == 0 else f'FAIL ({fail})')
sys.exit(0 if fail == 0 else 1)
