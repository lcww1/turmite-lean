"""Scope scan (brief step 5(a)) of the m6-stage13-reachability-exclusion milestone; FAILURE-EXITING (exit 1 on any
problem). Written for this milestone from the brief's specification, after the layout of the previous Lean milestone's
scope_scan.py (a read-only model). Every file it reads is an argument or is found by `find` restricted to the scratch
directory A (its replicas/ and scan_controls/ subtrees pruned, so that no copy of the repository's sources and no
planted control copy is read as a scratch file); it prints every file it opened. Checks:
 C1 each module's declarations are theorems; the fixed names of the module appear in the order of the statements
    file, each on a line beginning `theorem <name> : <fixed text> :=` (the fixed text byte-identical);
 C2 the TEXT of module 1 (comments and docstrings included) contains none of `blank` (case-insensitively), `stage13`,
    `Stage13`, `visitedIter`, the numeral 13, or a numeral right after `lapIter`;
 C3 in the three modules and in every scratch .lean file, every numeral right after `lapIter` / `visitedIter` (an
    opening parenthesis allowed) is 13 or 9 (brief §0 (E4));
 C4 every `decide` of the modules (code, comments stripped) lies in a declaration of the allowed kind: in module 3 the
    declaration is [S16], [S17] or [S18]; in modules 1 and 2 it is a helper whose statement begins `∀ a : Symbol,` or
    `∀ p : Parity,` and contains none of the watched history-dependent identifiers (the NET below); no `decide +kernel`
    or `decide (kernel` anywhere;
 C5 the three modules contain none of the tactics/terms `rfl`, `unfold`, `delta`, `simp`, `simp_all`, `dsimp`, `show`,
    `change`, `norm_num`, `native_decide`, `cases`, `induction` (code, comments stripped);
 C6 every `omega` of the modules lies in a helper whose statement contains no NET identifier;
 C7 every rule of every `rewrite [...]` of the modules is a name, optionally with arguments and an optional `←`, and
    contains neither `show`, `by`, `fun` nor `from`;
 C8 no `#eval`, `#reduce`, `#print` (except `#print axioms`, the kernel-footprint probe's command, listed apart) in the
    modules or in any scratch .lean file; none of the six forbidden words as whole words in the scratch files;
 C9 (separation, 5(c)) modules 1 and 2 contain none of the names of [S16]–[S23], `blankCore`, `blankRing`,
    `blankLap10Trace`, `visitedIter_nine_blank`, `visitedIter_thirteen_blank` (substring test), and import neither
    module 3 nor TurmiteLean.Parity.All; every `Classical.byContradiction` / `absurd` site of modules 1 and 2 is listed
    with its declaration;
 C10 (with --controls DIR) each control file DIR/Kn.lean holds exactly the three option/import lines and
    `example : <text> := <offered name>` with <text> byte-identical to the block [Kn] of the controls file, differing
    from its base fixed statement in exactly the one token the controls table names, and with the same sequence of
    history-dependent subterms as the base;
 C11 (with --companions FILE) the companions file contains no `decide`, `rfl`, `unfold`, `simp`, `show`, `change`, no
    evaluation command, and C3.
For every module and scratch .lean file the scan also LISTS the NET identifiers it contains, its decide sites and its
literal indices. Usage: python3 -I scope_scan.py <statements_s13rx.md> <controls_s13rx.md> <module1> <module2>
<module3> <scratch dir> [--controls DIR] [--companions FILE]"""
import os, re, subprocess, sys
OPENED = []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
args = sys.argv[1:]
ctl_dir = comp = None
if '--controls' in args:
    i = args.index('--controls'); ctl_dir = args[i + 1]; del args[i:i + 2]
if '--companions' in args:
    i = args.index('--companions'); comp = args[i + 1]; del args[i:i + 2]
st_path, ctl_md, m1_path, m2_path, m3_path, A = args
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
fail = []
def F(msg):
    fail.append(msg); print('  FAIL', msg)
st = rd(st_path)
blocks = re.findall(r'\*\*\[(S\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', st, flags=re.S)
assert [b[0] for b in blocks] == ['S%d' % k for k in range(1, 24)]
TXT = {lab: (name, body) for lab, name, body in blocks}
NAME = {lab: name for lab, name, _ in blocks}
MODLABS = {1: ['S1', 'S2', 'S3'], 2: ['S%d' % k for k in range(4, 16)], 3: ['S%d' % k for k in range(16, 24)]}
NET = ['lapIter', 'visitedIter', 'lapVisited', 'lapSymbols', 'itinerary', 'visitCount', 'W', 'step', 'returnTime',
       'countersIter', 'historyParity', 'stageRecord', 'blank', 'stage13Alternative', 'stage13Change', 'changedField',
       'blankStage13', 'blankStage12', 'blankCore', 'blankRing', 'blankLap10Trace', 'blankReturnChange',
       'BlankReturnDataEq', 'AdmissibleChange', 'GammaCell', 'GammaCells', 'AttachedCells', 'UntouchedDuring',
       'alternatingSum', 'columnChangeParity', 'emptyVisited', 'changeMask', 'changeContribution', 'CompanionCell']
SIX = ['sor' + 'ry', 'ad' + 'mit', 'ax' + 'iom', 'native' + '_decide', 'un' + 'safe', 'implemented' + '_by']
EVAL = re.compile(r'#eval|#reduce|native' + r'_decide|decide\s*\+kernel|decide\s*\(\s*kernel')
PRINT = re.compile(r'#print(?!\s+axioms)')
BANNED = ['rfl', 'unfold', 'delta', 'simp', 'simp_all', 'dsimp', 'show', 'change', 'norm_num', 'native' + '_decide',
          'cases', 'induction']
SEPW = ['blankCore', 'blankRing', 'blankLap10Trace', 'visitedIter_nine_blank', 'visitedIter_thirteen_blank'] + \
       [NAME['S%d' % k] for k in range(16, 24)]
ALLOWED_SCRATCH_DECIDE_LINES = {'example : ¬ (0 : Nat) = 0 := by decide'}
def idents(code):
    return re.findall(r"[A-Za-z_][A-Za-z0-9_'.₀-₉]*", code)
def net_of(code):
    found = {}
    for tok in idents(code):
        for p in tok.split('.'):
            if p in NET:
                found[p] = found.get(p, 0) + 1
    return found
def decls_of(src):
    """(name, start line index, end line index exclusive, statement text up to the first ':=', body code)."""
    lines = src.split('\n')
    code_lines = strip_comments(src).split('\n')
    out = []
    i = 0
    while i < len(lines):
        mm = gen.match(lines[i])
        if not mm:
            i += 1
            continue
        j = i + 1
        while j < len(lines) and (lines[j] == '' or lines[j][0] in ' \t'):
            j += 1
        code = '\n'.join(code_lines[i:j])
        k = code.find(':=')
        head = code[:k] if k >= 0 else code
        hm = re.match(r'^theorem\s+\S+\s*(.*)$', head, flags=re.S)
        stmt = re.sub(r'\s+', ' ', hm.group(1) if hm else head).strip()
        if stmt.startswith(': '):
            stmt = stmt[2:]
        out.append((mm.group(1), i, j, stmt, code))
        i = j
    return out
def literal_indices(code):
    return re.findall(r'\b(lapIter|visitedIter)\s+\(?\s*(\d+)', code)
MODS = [(1, m1_path), (2, m2_path), (3, m3_path)]
srcs = {}
print('== C1-C9 on the modules')
for k, path in MODS:
    src = rd(path)
    srcs[k] = src
    code = strip_comments(src)
    lines = src.split('\n')
    ds = decls_of(src)
    names = [d[0] for d in ds]
    nonthm = [l[:50] for l in lines if gen.match(l) and not l.startswith('theorem ')]
    if nonthm:
        F('C1 module %d: non-theorem declarations %s' % (k, nonthm))
    fixed = [NAME[l] for l in MODLABS[k]]
    if [n for n in names if n in fixed] != fixed:
        F('C1 module %d: fixed names not present once each in order' % k)
    for lab in MODLABS[k]:
        name, body = TXT[lab]
        want = 'theorem %s : %s :=' % (name, body)
        hitl = [l for l in lines if l.startswith(want)]
        if len(hitl) != 1:
            F('C1 module %d [%s] %s: no line begins with the fixed text' % (k, lab, name))
    print('  module %d %s: %d declarations (%d fixed, %d helpers), all theorems: %s; fixed texts byte-identical: %s'
          % (k, os.path.basename(path), len(names), len(fixed), len(names) - len(fixed), not nonthm,
             not any(f.startswith('C1 module %d' % k) for f in fail)))
    if k == 1:
        bad = [w for w in ('stage13', 'Stage13', 'visitedIter') if w in src]
        if 'blank' in src.lower():
            bad.append('blank (case-insensitive)')
        if re.search(r'(?<!\d)13(?!\d)', src):
            bad.append('numeral 13')
        if re.search(r'\blapIter\s+\(?\s*\d', src):
            bad.append('numeral after lapIter')
        if bad:
            F('C2 module 1 text: %s' % bad)
        print('  C2 module 1 text free of blank/stage13/Stage13/visitedIter/13/literal stage index: %s' % (not bad))
    li = literal_indices(code)
    badli = [x for x in li if x[1] not in ('13', '9')]
    if badli:
        F('C3 module %d literal indices %s' % (k, badli))
    print('  C3 module %d literal indices after lapIter/visitedIter: %s; other than 13/9: %s'
          % (k, sorted(set('%s %s' % x for x in li)), badli))
    if EVAL.search(src):
        F('C4/C8 module %d contains an evaluation form' % k)
    for name, a, b, stmt, dcode in ds:
        nd = len(re.findall(r'(?<![\w.])decide(?![\w])', dcode))
        no = len(re.findall(r'(?<![\w.])omega(?![\w])', dcode))
        body = dcode[dcode.find(':=') + 2:] if ':=' in dcode else ''
        if nd:
            if k == 3:
                ok = name in (NAME['S16'], NAME['S17'], NAME['S18'])
            else:
                ok = (stmt.startswith('∀ a : Symbol,') or stmt.startswith('∀ p : Parity,')) and not net_of(stmt)
            print('  C4 decide x%d in module %d, %s (statement: %s): %s' % (nd, k, name, stmt[:110],
                                                                           'allowed' if ok else 'NOT ALLOWED'))
            if not ok:
                F('C4 decide in module %d %s' % (k, name))
        if no:
            ok = not net_of(stmt) and name not in [NAME[l] for l in MODLABS[k]]
            print('  C6 omega x%d in module %d, %s (statement: %s): %s' % (no, k, name, stmt[:110],
                                                                          'allowed' if ok else 'NOT ALLOWED'))
            if not ok:
                F('C6 omega in module %d %s' % (k, name))
    for t in BANNED:
        for m in re.finditer(r'(?<![\w.])' + re.escape(t) + r'(?![\w])', code):
            ln = code[:m.start()].count('\n') + 1
            F('C5 module %d line %d: `%s`' % (k, ln, t))
    for m in re.finditer(r'(?<![\w])rewrite\s*\[(.*?)\]', code, flags=re.S):
        for rule in [r.strip() for r in m.group(1).split(',')]:
            r0 = rule[1:].strip() if rule.startswith('←') else rule
            okr = bool(re.match(r"^[A-Za-z_][\w'.₀-₉]*(\s+[^,]*)?$", r0)) and not re.search(r'\b(show|by|fun|from)\b', r0)
            if not okr:
                F('C7 module %d rewrite rule not a name application: %s' % (k, rule))
    rules = [r.strip() for m in re.finditer(r'(?<![\w])rewrite\s*\[(.*?)\]', code, flags=re.S) for r in m.group(1).split(',')]
    print('  C7 module %d rewrite rules (%d): %s' % (k, len(rules), sorted(set(rules))))
    if PRINT.search(src):
        F('C8 module %d contains #print' % k)
    if k in (1, 2):
        sep = [w for w in SEPW if w in src]
        imps = [l for l in lines if l.startswith('import ')]
        badimp = [l for l in imps if l.strip() in ('import TurmiteLean.Parity.Stage13ReachabilityExclusion',
                                                  'import TurmiteLean.Parity.All')]
        if sep or badimp:
            F('C9 module %d separation: %s %s' % (k, sep, badimp))
        print('  C9 module %d imports %s; separation words present: %s' % (k, [l.split()[1] for l in imps], sep))
        for name, a, b, stmt, dcode in ds:
            for t in ('Classical.byContradiction', 'absurd'):
                c = len(re.findall(r'(?<![\w.])' + re.escape(t) + r'(?![\w])', dcode))
                if c:
                    print('  C9 module %d %s: %s x%d' % (k, name, t, c))
    print('  module %d NET identifiers (code): %s' % (k, ', '.join('%s x%d' % kv for kv in sorted(net_of(code).items()))))
print('== C3/C8 scratch .lean files under %s (find; replicas/ and scan_controls/ pruned)' % A)
A = os.path.realpath(A)
lst = subprocess.run(['find', A, '(', '-path', os.path.join(A, 'replicas'), '-o', '-path', os.path.join(A, 'scan_controls'),
                      ')', '-prune', '-o', '-name', '*.lean', '-print'], capture_output=True, check=True).stdout.decode('utf-8').split('\n')
lst = sorted(p for p in lst if p)
assert all(os.path.realpath(p).startswith(A + os.sep) for p in lst)
for p in lst:
    src = rd(p)
    code = strip_comments(src)
    hits = EVAL.findall(src)
    prints = PRINT.findall(src)
    six = [w for w in SIX if re.search(r'(?<![\w])' + w + r'(?![\w])', src)]
    pa = len(re.findall(r'#print axioms', src))
    if hits:
        F('C8 %s: %s' % (p, hits))
    if prints:
        F('C8 %s: #print (not axioms)' % p)
    if six:
        F('C8 %s: forbidden words %s' % (p, six))
    li = literal_indices(code)
    badli = [x for x in li if x[1] not in ('13', '9')]
    if badli:
        F('C3 %s: literal indices %s' % (p, badli))
    dsites = []
    for name, a, b, stmt, dcode in decls_of(src):
        nd = len(re.findall(r'(?<![\w.])decide(?![\w])', dcode))
        if nd:
            dsites.append('%s x%d' % (name, nd))
            okd = name in (NAME['S16'], NAME['S17'], NAME['S18']) or (
                (stmt.startswith('∀ a : Symbol,') or stmt.startswith('∀ p : Parity,')) and not net_of(stmt))
            if not okd:
                F('C4 scratch %s: decide in %s' % (p, name))
    for ln in code.split('\n'):
        if re.search(r'(?<![\w.])decide(?![\w])', ln) and ln.startswith('example'):
            dsites.append('example line: ' + ln.strip())
            if ln.strip() not in ALLOWED_SCRATCH_DECIDE_LINES:
                F('C4 scratch %s: decide in an example line %s' % (p, ln.strip()))
    print('  %s: eval forms: %s; #print (non-axioms): %s; six words: %s; #print axioms lines: %d; literal indices: %s; '
          'decide sites: %s; NET identifiers: %s' % (os.path.relpath(p, A), hits or 'none', prints or 'none',
          six or 'none', pa, sorted(set('%s %s' % x for x in li)) or 'none', dsites or 'none',
          ', '.join('%s x%d' % kv for kv in sorted(net_of(code).items())) or 'none'))
print('  scratch .lean files scanned: %d' % len(lst))
if ctl_dir:
    print('== C10 control files in %s' % ctl_dir)
    ctext = rd(ctl_md)
    table = re.findall(r'^\| \[(K\d)\] \| \[(S\d+)\] \| (.*?) \| `([^`]+)` \| (.*?) \|$', ctext, flags=re.M)
    assert len(table) == 5, table
    cblocks = dict(re.findall(r'\*\*\[(K\d)\]\*\*\n\n```lean\n(.*?)\n```', ctext, flags=re.S))
    assert sorted(cblocks) == ['K1', 'K2', 'K3', 'K4', 'K5'], sorted(cblocks)
    HS = re.compile(r'lapIter \S+ \S+|visitedIter \S+ blank emptyVisited|stage13Alternative')
    for k, base, mut_desc, offer, prop in table:
        mut = cblocks[k]
        p = os.path.join(ctl_dir, k + '.lean')
        src = rd(p)
        mm = re.findall(r'^example : (.*) := (\S+)$', src, flags=re.M)
        ok_text = len(mm) == 1 and mm[0][0] == mut and mm[0][1] == offer
        base_txt = TXT[base][1]
        bt, mt = base_txt.split(' '), mut.split(' ')
        diffs = [(a, b) for a, b in zip(bt, mt) if a != b] if len(bt) == len(mt) else ['length differs']
        ok_one = len(diffs) == 1
        ok_seq = HS.findall(mut) == HS.findall(base_txt)
        other_lines = [l for l in src.split('\n') if l.strip() and not l.startswith('example : ')]
        print('  [%s] base [%s] offers %s: text byte-identical, offer as named: %s; token differences vs base: %s; '
              'history-dependent subterm sequence equal to the base: %s; other lines: %s'
              % (k, base, offer, ok_text, diffs, ok_seq, other_lines))
        if not ok_text:
            F('C10 %s text or offered name differs' % k)
        if not ok_one:
            F('C10 %s differs from its base in other than one token' % k)
        if not ok_seq:
            F('C10 %s history-dependent subterms differ from the base' % k)
        if EVAL.search(src):
            F('C10 %s contains an evaluation form' % k)
if comp:
    print('== C11 companions file %s' % comp)
    src = rd(comp)
    code = strip_comments(src)
    for t in ['decide', 'rfl', 'unfold', 'simp', 'show', 'change', 'delta', 'omega']:
        if re.search(r'(?<![\w.])' + t + r'(?![\w])', code):
            F('C11 companions contain `%s`' % t)
    if EVAL.search(src) or PRINT.search(src):
        F('C11 companions contain an evaluation/print form')
    li = literal_indices(code)
    if [x for x in li if x[1] not in ('13', '9')]:
        F('C11 companions literal indices %s' % li)
    print('  companions NET identifiers: %s' % ', '.join('%s x%d' % kv for kv in sorted(net_of(code).items())))
print('files opened (%d):' % len(OPENED))
for p in OPENED:
    print('  ' + p)
print('SCOPE SCAN', 'PASS' if not fail else 'FAIL (%d)' % len(fail))
sys.exit(0 if not fail else 1)
