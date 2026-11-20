"""Scope scan (brief step 5(b)) of the m6-stage13-zero-forcing milestone; FAILURE-EXITING (exit 1 on any problem).
Written by this milestone's agent from the brief's specification. Every file it reads is an argument or is found by
`find` restricted to the scratch directory (with its replicas/ subtree pruned, so that no copy of the repository's
sources is read); it prints every file it opened. Checks:
 C1 module 2's declarations are exactly [D1]-[D6], [S1]-[S37], in the order of the statements file, with the fixed
    texts (a statement line must begin `theorem <name> : <fixed text> :=`; a definition line must equal its block);
 C2 module 1 consists of `theorem`s only;
 C3 the TEXT of module 1 (comments and docstrings included) contains none of the words of §0 (E4) (substring test;
    `blank` also case-insensitively);
 C4 in module 2, outside comments, every identifier that names a history-dependent object of §0 (E1), an explicit
    table, a stage-13/14/15 object or an input of §0 (E2) (a broad substring net, below) is one of the allowed names
    (lapIter, visitedIter, blank, emptyVisited, stageRecord, stageCertificate, originIter, stage13Candidate, the four
    input theorems, the general facts of (E2)) or one of the 43 fixed names; every numeral following `lapIter`,
    `visitedIter`, `originIter` or `blank_blockAligned` is 13;
 C5 no `#eval`, `#reduce`, `native_decide` or `decide +kernel` (nor `decide (kernel`) in the two modules nor in any
    `.lean` file under the scratch directory, and none of the six forbidden words as whole words in those scratch
    files (`#print axioms` lines are listed separately: the kernel-footprint probe the brief prescribes);
 C6 every `decide` of the modules is `(by decide : <closed proposition>)` and the decided text contains neither σ, V,
    a word of (E1) nor a new definition's name; module 2's decides (if any) are `13 % 2 = 1` or closed `Parity` facts;
 C7 module 2 has no `simp`, `omega`, `rfl` or `unfold`, and every `show` of module 2 opens only the new definitions:
    replacing, in the `show` text, the body of [D6] by `stage13Alternative` and the body of [D1] by `stage13Change`
    gives exactly the theorem's fixed statement text (whitespace normalised);
 C8 (with --controls DIR) each control file DIR/Knn.lean holds `example : <text> := <offered theorem>` where <text> is
    byte-identical to the block [Knn] of the controls file and the theorem is the one the controls file names, and
    the sequence of the history-dependent subterms (`lapIter 13 blank`, `visitedIter 13 blank emptyVisited`,
    `originIter 13 0`, `stageCertificate blank blank_blockAligned 13`) of <text> equals that of the base statement;
 C9 (with --companions FILE) the companions file obeys C4 (with the module-1 lemma names allowed too), C5 and C6
    (closed Parity facts only).
For every scratch .lean file the scan also LISTS the (E1)-(E2) identifiers it contains (the same net) and its decide
sites. Usage: python3 -I scope_scan.py <statements_s13zf.md> <controls_s13zf.md> <module1> <module2> <scratch dir>
              [--controls DIR] [--companions FILE]"""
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
st_path, ctl_md, m1_path, m2_path, A = args
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
fail = []
def F(msg):
    fail.append(msg); print('  FAIL', msg)
st = rd(st_path)
blocks = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', st, flags=re.S)
assert len(blocks) == 43
FIXED = [n for _, n, _ in blocks]
TXT = {}
for lab, name, body in blocks:
    TXT[lab] = (name, body[1:-len(' : Prop)')] if lab.startswith('S') else body)
D1BODY = 'pairChange (lapIter 13 blank) stage13Candidate'
D6BODY = 'changedField (lapIter 13 blank) stage13Change'
assert TXT['D1'][1].endswith(':= ' + D1BODY) and TXT['D6'][1].endswith(':= ' + D6BODY)
E4 = ['lapIter', 'visitedIter', 'blank', 'emptyVisited', 'stage13', 'stage14', 'originIter', 'stageCertificate',
      'historyParity', 'lapSymbols', 'visitCount', 'Exchanged', 'itinerary']
NET = ['lapIter', 'visitedIter', 'blank', 'Blank', 'emptyVisited', 'stage13', 'stage14', 'stage15', 'lapSymbols', 'lapVisited',
       'visitCount', 'itinerary', 'Exchanged', 'exchanged', 'AttachedAt', 'OnGamma', 'OnCompanion', 'GammaCell', 'gammaCell',
       'CompanionCell', 'companionCell', 'stageRecord', 'stageCertificate', 'historyParity', 'countersIter', 'returnTime',
       'originIter', 'loopHalfEdges', 'Trace', 'increment', 'Stage', 'thirteen', 'fourteen', 'Corners', 'Nearby']
ALLOWED = {'lapIter', 'visitedIter', 'blank', 'emptyVisited', 'stageRecord', 'stageCertificate', 'originIter',
           'stage13Candidate', 'stage13_candidate_residual', 'stage13_candidate_stageAnchorFree',
           'stage13_candidate_not_meetsLine', 'blankResidualOccurrence_thirteen', 'lapIter_reflect', 'visitedIter_reflect',
           'blank_reflInvariant', 'emptyVisited_reflInvariant', 'blank_blockAligned', 'originIter_odd', 'originIter_eq',
           'StageAnchorFree'}
E1W = ['lapIter', 'visitedIter', 'lapSymbols', 'lapVisited', 'visitCount', 'increment', 'itinerary', 'Exchanged',
       'AttachedAt', 'OnGamma', 'OnCompanion', 'GammaCell', 'CompanionCell', 'stageRecord', 'stageCertificate',
       'historyParity', 'countersIter', 'returnTime', 'blank', 'emptyVisited', 'originIter', 'stage13Candidate']
NEWDEFS = ['stage13Change', 'stage13Alternative', 'C13', 'Z13', 'HC13', 'Cor13']
SIX = ['sor' + 'ry', 'ad' + 'mit', 'ax' + 'iom', 'native' + '_decide', 'un' + 'safe', 'implemented' + '_by']
EVAL = re.compile(r'#eval|#reduce|native' + r'_decide|decide\s*\+kernel|decide\s*\(\s*kernel')
def idents(code):
    return re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", code)
def netted(tok):
    parts = tok.split('.')
    return [p for p in parts if p == 'W' or any(n in p for n in NET)]
def decided(code_line):
    res, i = [], 0
    while True:
        k = code_line.find('(by decide :', i)
        if k < 0:
            return res
        depth, j = 0, k
        while j < len(code_line):
            if code_line[j] == '(':
                depth += 1
            elif code_line[j] == ')':
                depth -= 1
                if depth == 0:
                    break
            j += 1
        res.append(code_line[k + len('(by decide :'):j].strip())
        i = j + 1
def decide_check(path, code, closed_parity_only):
    for n, cl in enumerate(code.split('\n'), 1):
        nd = len(re.findall(r'(?<![\w.])decide(?![\w])', cl))
        if not nd:
            continue
        ds = decided(cl)
        if len(ds) != nd:
            F('%s line %d: a `decide` not of the form `(by decide : …)`' % (path, n)); continue
        for d in ds:
            toks = idents(d)
            bad = [t for t in toks if t in ('σ', 'V') or any(w == t or w in t.split('.') for w in E1W + NEWDEFS)]
            if 'σ' in d or re.search(r'(?<![\w])V(?![\w])', d) or bad:
                F('%s line %d: decided text mentions σ, V, an (E1) word or a new definition: %s' % (path, n, d))
            if closed_parity_only and not (d == '13 % 2 = 1' or set(toks) <= {'Parity'}):
                F('%s line %d: decide in module 2 / companions not of the allowed forms: %s' % (path, n, d))
            print('  decide in %s line %d: (by decide : %s)' % (os.path.basename(path), n, d))
def net_check(path, code, extra_allowed):
    found = {}
    imps = [l.strip() for l in code.split('\n') if l.startswith('import ')]
    print('  import lines of %s (module names; not netted): %s' % (os.path.basename(path), imps))
    code = '\n'.join(l for l in code.split('\n') if not l.startswith('import '))
    for tok in idents(code):
        for p in netted(tok):
            found[p] = found.get(p, 0) + 1
    bad = sorted(p for p in found if p not in ALLOWED and p not in FIXED and p not in extra_allowed)
    if bad:
        F('%s: identifiers outside the allowed set: %s' % (path, bad))
    for m in re.finditer(r'(?<![\w.])(lapIter|visitedIter|originIter|blank_blockAligned)\s+(\d+)', code):
        if m.group(2) != '13':
            F('%s: numeral %s after %s' % (path, m.group(2), m.group(1)))
    return found
print('== C1-C7 on the modules')
m1 = rd(m1_path); m2 = rd(m2_path)
m1c, m2c = strip_comments(m1), strip_comments(m2)
l2 = m2.split('\n')
decl2 = [(i, mm.group(1)) for i, l in enumerate(l2) for mm in [gen.match(l)] if mm]
if [n for _, n in decl2] != FIXED:
    F('C1 module 2 declarations differ from the fixed list: %s' % [n for _, n in decl2])
else:
    for (i, n), (lab, name, _) in zip(decl2, blocks):
        line = l2[i]
        if lab.startswith('S'):
            if not line.startswith('theorem %s : %s :=' % (name, TXT[lab][1])):
                F('C1 [%s] %s: statement text differs from the fixed block' % (lab, name))
        elif line != TXT[lab][1]:
            F('C1 [%s] %s: definition text differs from the fixed block' % (lab, name))
print('  C1 module 2 declarations (%d) = the fixed 43 in order with the fixed texts: %s' % (len(decl2), not any(f.startswith('C1') for f in fail)))
d1 = [mm.group(0) for l in m1.split('\n') for mm in [gen.match(l)] if mm]
nt = [x for x in d1 if not x.startswith('theorem ')]
if nt:
    F('C2 module 1 has non-theorem declarations: %s' % nt)
print('  C2 module 1 declarations: %d, all theorems: %s' % (len(d1), not nt))
e4 = [w for w in E4 if w in m1] + (['blank (case-insensitive)'] if 'blank' in m1.lower() else [])
if e4:
    F('C3 module 1 text contains (E4) words: %s' % e4)
print('  C3 module 1 text free of the (E4) words: %s' % (not e4))
found2 = net_check(m2_path, m2c, set())
print('  C4 module 2 netted identifiers (outside comments): %s' % ', '.join('%s ×%d' % kv for kv in sorted(found2.items())))
for path, src in ((m1_path, m1), (m2_path, m2)):
    if EVAL.search(src):
        F('C5 %s contains #eval/#reduce/native-decide/decide +kernel' % path)
decide_check(m1_path, m1c, False)
decide_check(m2_path, m2c, True)
for tok in ('simp', 'omega', 'rfl', 'unfold'):
    if re.search(r'(?<![\w.])' + tok + r'(?![\w])', m2c):
        F('C7 module 2 contains `%s`' % tok)
cl2 = m2c.split('\n')
shows = 0
for i, n in decl2:
    j = i + 1
    while j < len(cl2) and (cl2[j] == '' or cl2[j][0] in ' \t'):
        s = cl2[j].strip()
        if s.startswith('show '):
            k, parts = j, [s[len('show '):]]
            while k + 1 < len(cl2) and cl2[k + 1].startswith('    '):
                k += 1; parts.append(cl2[k].strip())
            txt = re.sub(r'\s+', ' ', ' '.join(parts)).strip()
            back = txt.replace('changedField (lapIter 13 blank) (pairChange (lapIter 13 blank) stage13Candidate)',
                               'stage13Alternative')
            back = back.replace('(stage13Alternative)', 'stage13Alternative')
            back = back.replace('(' + D1BODY + ')', 'stage13Change').replace(D1BODY, 'stage13Change')
            lab = [l for l, nm, _ in blocks if nm == n][0]
            want = re.sub(r'\s+', ' ', TXT[lab][1]).strip()
            shows += 1
            ok = back == want
            print('  C7 show in [%s] %s opens only D1/D6: %s' % (lab, n, ok))
            if not ok:
                F('C7 show in %s does not reduce to the statement: %s' % (n, back))
        j += 1
print('  C7 module 2 `show` sites checked: %d' % shows)
print('== C5 scratch .lean files under %s (find, replicas/ pruned)' % A)
A = os.path.realpath(A)
lst = subprocess.run(['find', A, '-path', os.path.join(A, 'replicas'), '-prune', '-o', '-name', '*.lean', '-print'],
                     capture_output=True, check=True).stdout.decode('utf-8').split('\n')
lst = sorted(p for p in lst if p)
assert all(os.path.realpath(p).startswith(A + os.sep) for p in lst)
for p in lst:
    src = rd(p)
    code = strip_comments(src)
    hits = EVAL.findall(src)
    six = [w for w in SIX if re.search(r'(?<![\w])' + w + r'(?![\w])', src)]
    pa = len(re.findall(r'#print axioms', src))
    if hits:
        F('C5 %s: %s' % (p, hits))
    if six:
        F('C5 %s: forbidden words %s' % (p, six))
    fnd = {}
    for tok in idents(code):
        for q in netted(tok):
            fnd[q] = fnd.get(q, 0) + 1
    nde = len(re.findall(r'(?<![\w.])decide(?![\w])', code))
    print('  %s: #eval/#reduce/native/kernel-decide: %s; six words: %s; #print axioms lines: %d; decide sites: %d; '
          '(E1)-(E2) net identifiers: %s' % (os.path.relpath(p, A), hits or 'none', six or 'none', pa, nde,
                                            ', '.join('%s ×%d' % kv for kv in sorted(fnd.items())) or 'none'))
print('  scratch .lean files scanned: %d' % len(lst))
if ctl_dir:
    print('== C8 control files in %s' % ctl_dir)
    ctext = rd(ctl_md)
    cblocks = re.findall(r'\*\*\[(K\d+)\] base \[(S\d+)\], offers (\S+) — (\w+) — [^\n]*\*\*\n\n```lean\n(.*?)\n```', ctext, flags=re.S)
    assert len(cblocks) == 14, len(cblocks)
    HS = re.compile(r'stageCertificate blank blank_blockAligned 13|visitedIter 13 blank emptyVisited|lapIter 13 blank|originIter 13 0')
    for k, base, offer, kind, body in cblocks:
        mut = body[1:-len(' : Prop)')]
        p = os.path.join(ctl_dir, k + '.lean')
        src = rd(p)
        mm = re.search(r'^example : (.*) := (\S+)$', src, flags=re.M)
        ok_text = bool(mm) and mm.group(1) == mut and mm.group(2) == offer
        seq_mut = HS.findall(mut); seq_base = HS.findall(TXT[base][1])
        ok_seq = seq_mut == seq_base
        print('  [%s] base [%s] offers %s (%s): text byte-identical and theorem as named: %s; history subterms %s = base: %s'
              % (k, base, offer, kind, ok_text, seq_mut, ok_seq))
        if not ok_text:
            F('C8 %s text or offered theorem differs' % k)
        if not ok_seq:
            F('C8 %s history-dependent subterm sequence differs from its base' % k)
        if EVAL.search(src):
            F('C8 %s contains an evaluation command' % k)
if comp:
    print('== C9 companions file %s' % comp)
    src = rd(comp)
    code = strip_comments(src)
    m1names = set(re.findall(r'^theorem (\S+)', m1, flags=re.M))
    fnd = net_check(comp, code, m1names)
    if EVAL.search(src):
        F('C9 companions contain an evaluation command')
    decide_check(comp, code, True)
    print('  C9 netted identifiers: %s' % ', '.join('%s ×%d' % kv for kv in sorted(fnd.items())))
print('files opened (%d):' % len(OPENED))
for p in OPENED:
    print('  ' + p)
print('SCOPE SCAN', 'PASS' if not fail else 'FAIL (%d)' % len(fail))
sys.exit(0 if not fail else 1)
