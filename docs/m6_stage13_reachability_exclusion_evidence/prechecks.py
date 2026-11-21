"""Step-4 pre-checks over the three new modules of the m6-stage13-reachability-exclusion milestone (read-only with respect
to the repository). Adapted from the previous Lean milestone's prechecks.py (a read-only model in
docs/m6_stage13_zero_forcing_evidence). Checks, per module: the declarations found by the statement generator's
line-anchored regex (all theorems; the fixed names of the statements file appear in their module in its order, the
rest are helpers); no docstring or comment line starting with a declaration or scope keyword; none of the six
forbidden words anywhere (substring test; the words are assembled below so that this script does not contain them);
no if_pos / if_neg / #eval / #reduce / #print / example / +kernel / native forms anywhere; `open Classical` exactly
once, on the line after the `namespace` line; the words `instance` / `structure` / `class` nowhere (word and substring
tests); module 1 free of `blank` (case-insensitively), `stage13`, `Stage13`, `visitedIter` and of a literal stage
index (`lapIter`/`visitedIter` followed by a numeral) and of the numeral 13; modules 1 and 2 free of the names of
[S16]–[S23] and of blankCore, blankRing, blankLap10Trace, visitedIter_nine_blank, visitedIter_thirteen_blank; no
literal index other than 13 and 9 after `lapIter`/`visitedIter` in any module; no import of TurmiteLean.Parity.All;
module 2 does not import module 3; the import lines and the transitive import closure (import lines of non-Replay
sources only, every opened source asserted to be in OPEN/lean_files_nonreplay.txt; a *Replay* module met in an
import line is recorded by name and never opened); a clash check of every new name and the three module names
against OPEN/decl_index.tsv (exact names), against the prior printed signatures (PREV/theorem_statements.txt, word
test) and against the 303 sources of OPEN/lean_files_nonreplay.txt (word test), and of the module names against the
tracked file NAMES (git ls-files, names only); names free of ? and '. Writes a `#check @name` file for every
declaration found. EVERY file opened is printed at the end.
Usage: python3 -I prechecks.py <statements_s13rx.md> <ReturnChronology.lean> <Stage13ReturnWindow.lean>
       <Stage13ReachabilityExclusion.lean> <out #check .lean>"""
import os, re, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
OPEN = SP + '/s13rx_inputs_open'
PREVSIG = REPO + '/docs/m6_stage13_zero_forcing_evidence/theorem_statements.txt'
OPENED = []
def rd(p, **kw):
    OPENED.append(p)
    return open(p, encoding='utf-8', **kw).read()
stmts_path, m1_path, m2_path, m3_path, check_out = sys.argv[1:6]
stext = rd(stmts_path)
fixed = re.findall(r'\*\*\[(S\d+)\] ([A-Za-z0-9_]+)\*\*', stext)
assert [l for l, _ in fixed] == ['S%d' % k for k in range(1, 24)], fixed
FIXED = {l: n for l, n in fixed}
MODS = [('module 1', 'ReturnChronology', m1_path, ['S1', 'S2', 'S3']),
        ('module 2', 'Stage13ReturnWindow', m2_path, ['S%d' % k for k in range(4, 16)]),
        ('module 3', 'Stage13ReachabilityExclusion', m3_path, ['S%d' % k for k in range(16, 24)])]
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
kw = re.compile(r'^\s*(theorem|def|structure|instance|class|abbrev|inductive|noncomputable|namespace|section|end|lemma|example)\b')
WORDS = ['sor' + 'ry', 'ad' + 'mit', 'ax' + 'iom', 'native' + '_decide', 'un' + 'safe', 'implemented' + '_by']
# dry run 1 (00:28:58 UTC) used a bare `native_`, which matched inside `stage13Alternative_...` (false positives);
# now only identifiers BEGINNING with native_ are flagged (the six-word substring test above is unchanged).
other = re.compile(r'if_pos|if_neg|#eval|#reduce|#print|\bexample\b|\+kernel|(?<![\w])native_\w*|ofReduceBool')
SEP = ['blankCore', 'blankRing', 'blankLap10Trace', 'visitedIter_nine_blank', 'visitedIter_thirteen_blank'] + \
      [FIXED['S%d' % k] for k in range(16, 24)]
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
fail = 0
names_by = {}
helpers_by = {}
srcs = {}
for tag, mod, path, labs in MODS:
    src = rd(path)
    srcs[mod] = src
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
    fixed_here = [FIXED[l] for l in labs]
    in_order = [n for n in names if n in fixed_here]
    ok = in_order == fixed_here
    print('  the fixed names of this module appear exactly once each, in the order of the statements file:', ok,
          '; count', len(in_order), 'of', len(fixed_here))
    fail += not ok
    helpers = [n for n in names if n not in fixed_here]
    helpers_by[tag] = helpers
    print('  helper declarations:', helpers)
    nt = [l[:60] for l in lines if gen.match(l) and not l.startswith('theorem ')]
    print('  declarations that are not theorems:', nt)
    fail += bool(nt)
    if tag == 'module 1':
        bad = [w for w in ('stage13', 'Stage13', 'visitedIter') if w in src]
        bci = 'blank' in src.lower()
        idx = re.findall(r'\b(?:lapIter|visitedIter)\s+\(?\s*\d', src)
        n13 = re.findall(r'(?<!\d)13(?!\d)', src)
        print('  module 1: stage13/Stage13/visitedIter (substring):', bad, '; `blank` case-insensitively:', bci,
              '; literal index after lapIter/visitedIter:', idx, '; numeral 13 anywhere:', len(n13))
        fail += bool(bad) + bci + bool(idx) + bool(n13)
    if tag in ('module 1', 'module 2'):
        sep = [w for w in SEP if w in src]
        print('  separation: names of [S16]-[S23] / the three lists / the two visitedness theorems (substring):', sep)
        fail += bool(sep)
        imp3 = any('Stage13ReachabilityExclusion' in l for l in imports)
        print('  imports module 3:', imp3)
        fail += imp3
    lits = sorted(set(re.findall(r'\b(?:lapIter|visitedIter)\s+\(?\s*(\d+)', code)))
    badlit = [x for x in lits if x not in ('13', '9')]
    print('  literal indices after lapIter/visitedIter in code:', lits, '; other than 13 and 9:', badlit)
    fail += bool(badlit)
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
    print('  the six forbidden words anywhere (substring test):', f1,
          '; if_pos/if_neg/#eval/#reduce/#print/example/+kernel/native forms:', f2)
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
    counts = {}
    for n, l in enumerate(clines, 1):
        g = gen.match(lines[n - 1])
        if g:
            current = g.group(1)
        for tok in ('decide', 'rfl', 'show', 'change', 'unfold', 'delta', 'simp', 'simp_all', 'omega', 'set_option',
                    'rewrite', 'rw', 'subst', 'rcases', 'obtain', 'refine', 'exact', 'funext', 'congrArg', 'congrFun',
                    'Classical.byContradiction', 'absurd', 'intro', 'apply', 'have'):
            for _ in re.finditer(r'(?<![\w.])' + re.escape(tok) + r'(?![\w])', l):
                counts[tok] = counts.get(tok, 0) + 1
                if tok in ('decide', 'rfl', 'show', 'change', 'unfold', 'delta', 'simp', 'simp_all', 'omega',
                           'set_option', 'subst', 'absurd', 'Classical.byContradiction'):
                    print(f'  {tok} at line {n} in {current}: {l.strip()[:110]}')
    print('  token counts (code, comments stripped):', dict(sorted(counts.items())))
NONREPLAY = [l.strip() for l in rd(OPEN + '/lean_files_nonreplay.txt').split('\n') if l.strip()]
NRSET = set(NONREPLAY)
REPLAY_MET = []
NEW = {'TurmiteLean.Parity.ReturnChronology': m1_path, 'TurmiteLean.Parity.Stage13ReturnWindow': m2_path,
       'TurmiteLean.Parity.Stage13ReachabilityExclusion': m3_path}
def imports_of(mod):
    if 'Replay' in mod:
        REPLAY_MET.append(mod)
        return []
    if mod in NEW:
        p = NEW[mod]
    else:
        rel = mod.replace('.', '/') + '.lean'
        if rel not in NRSET:
            return None
        p = f'{REPO}/' + rel
    return [l.split()[1] for l in rd(p).split('\n') if l.startswith('import ')]
def closure(mod):
    seen, stack, outside = set(), [mod], set()
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        im = imports_of(x)
        if im is None:
            outside.add(x)
            continue
        stack.extend(im)
    return seen, outside
for mod in NEW:
    c, outside = closure(mod)
    print(f'closure of {mod}: {len(c) - 1} modules besides itself; not in the non-Replay list (not opened): '
          f'{sorted(outside)}')
    print(f'  imports a *Replay* module (transitively): {any("Replay" in x for x in c)}; imports '
          f'TurmiteLean.Parity.All (transitively): {"TurmiteLean.Parity.All" in c}; imports module 3 (transitively): '
          f'{"TurmiteLean.Parity.Stage13ReachabilityExclusion" in c and mod != "TurmiteLean.Parity.Stage13ReachabilityExclusion"}')
    if mod != 'TurmiteLean.Parity.Stage13ReachabilityExclusion' and 'TurmiteLean.Parity.Stage13ReachabilityExclusion' in c:
        fail += 1
    if 'TurmiteLean.Parity.All' in c:
        fail += 1
print('Replay module names met in import lines (never opened):', sorted(set(REPLAY_MET)))
allnames = names_by['module 1'] + names_by['module 2'] + names_by['module 3']
print('declarations found by the generator regex:', len(allnames), {t: len(v) for t, v in names_by.items()},
      '; helpers:', {t: len(v) for t, v in helpers_by.items()})
dup = sorted(set(n for n in allnames if allnames.count(n) > 1))
print('duplicate names among the new declarations:', dup)
fail += bool(dup)
idx_names = set()
for l in rd(OPEN + '/decl_index.tsv').split('\n'):
    if l and not l.startswith('#'):
        parts = l.split('\t')
        idx_names.add(parts[0])
        if len(parts) > 2 and parts[2]:
            idx_names.add(parts[2] + '.' + parts[0])
sig = rd(PREVSIG)
others = []
for rel in NONREPLAY:
    assert 'Replay' not in rel, rel
    full = os.path.join(REPO, rel)
    assert not os.path.islink(full), full
    others.append(full)
otext = {p: rd(p, errors='replace') for p in others}
clash = 0
for n in allnames:
    hits = []
    if n in idx_names or ('TurmiteLean.Parity.' + n) in idx_names:
        hits.append('exact name in decl_index.tsv')
    if re.search(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', sig) or re.search(r'\.' + re.escape(n) + r'(?![\w])', sig):
        hits.append('word in printed signatures')
    for p, t in otext.items():
        if re.search(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', t) or re.search(r'\.' + re.escape(n) + r'\b', t):
            hits.append('use in ' + p)
    if hits:
        clash += 1
        print('CLASH', n, hits[:4])
print(f'clash check: {len(allnames)} new names against decl_index.tsv, the prior printed signatures and the '
      f'{len(otext)} sources of lean_files_nonreplay.txt: {clash} clashes')
tracked = subprocess.run(['git', '-C', '/Users/liamwelsh/Claude/turmite-lean', 'ls-files', '-z'],
                         capture_output=True, check=True).stdout.decode('utf-8').split('\0')
for m in ('ReturnChronology', 'Stage13ReturnWindow', 'Stage13ReachabilityExclusion'):
    # run 3 (00:33:06 UTC) counted the three new import lines of All.lean as module-name clashes; the model excludes
    # All.lean from this reference check, and so does this script now (All.lean stays in the declaration-name check).
    refs = [p for p, t in otext.items() if re.search(r'(?<![\w])' + m + r'(?![\w])', t)
            and not p.endswith('/TurmiteLean/Parity/All.lean')]
    fnames = [f for f in tracked if os.path.basename(f).startswith(m + '.') or ('/' + m + '/') in f]
    insig = bool(re.search(r'(?<![\w])' + m + r'(?![\w])', sig))
    inidx = m in idx_names
    if insig or refs or fnames or inidx:
        print('MODULE NAME CLASH', m, refs[:3], fnames[:3], insig, inidx); clash += 1
print('module names checked against the printed signatures, decl_index.tsv, the 303 non-Replay sources except '
      'All.lean, and every tracked file name (git ls-files, names only): ReturnChronology, Stage13ReturnWindow, '
      'Stage13ReachabilityExclusion')
allref = [m for m in ('ReturnChronology', 'Stage13ReturnWindow', 'Stage13ReachabilityExclusion')
          if ('import TurmiteLean.Parity.' + m) in otext.get(REPO + '/TurmiteLean/Parity/All.lean', '')]
print('All.lean imports the new modules (expected after step 4):', allref)
names_ok = all(("'" not in n and '?' not in n) for n in allnames)
print("names free of ? and ':", names_ok)
fail += clash + (not names_ok)
with open(check_out, 'w', encoding='utf-8') as f:
    f.write('import TurmiteLean.Parity.Stage13ReachabilityExclusion\n\n')
    for n in allnames:
        f.write(f'#check @TurmiteLean.Parity.{n}\n')
print('#check file written:', check_out, len(allnames), 'names')
print('files opened (%d, each once per read):' % len(OPENED))
for p in OPENED:
    print('  ' + p)
print('PRECHECKS', 'PASS' if fail == 0 else f'FAIL ({fail})')
sys.exit(0 if fail == 0 else 1)
