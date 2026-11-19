"""Scope scan of the m6-stage11-residual-components milestone (a read-only text check: reads files, writes nothing,
computes nothing about cells, curves, laps, walks or configurations). Failure-exiting; its output does not depend on time,
machine state or the paths given. Adapted by this milestone's agent from docs/m6_stage9_residual_components_evidence/
scope_scan.py, with the rules of the orchestrating session's sealed note (N3) and the brief (section 4.3):

  (a) the declarations of the two new modules are exactly [D1]-[D9] and [S1]-[S21] of the fixed statements file, each in
      the module the file assigns it, in the file's order (no helper);
  (b) outside comments, docstrings and import lines (a reference counted also after a dot):
      (b1) no numeral >= 12 follows `lapIter`, `visitedIter` or `BlankResidualOccurrence`; none of the words stageLap,
           returnTime, W, run, step, initial, departureCount, OddBlankReturnDataInjective, DeterminedByData,
           BlankReturnDataEq, AdmissibleChange, ComponentCertificate, historyParity, CompanionCell, OnCompanion, Exchanged,
           StageAnchorFree occurs; neither `lapVisited blankStage11` nor `lapVisited (lapIter 11` occurs;
      (b2) `lapSymbols` occurs only in BlankStage1011.lean, and every occurrence there is one of `lapSymbols blankStage9`,
           `lapSymbols blankStage10`, `congrArg lapSymbols`, `lapSymbols_blankStage9`, `lapSymbols_blankStage10` (it is
           never applied to blankStage11 or to lapIter 11 blank);
      (b3) every `lapIter_succ'` and every `visitedIter_succ'` is followed by the numeral 9 or 10;
      (b4) no `.2.2` projection occurs in the new modules; a hypothesis of the target's type (the hypotheses of the table
           TARGET_HYPS, which must cover every declaration whose statement names AllOddCornerFreeResidual,
           BlankResidualOccurrence or StageAnchorFree) is destructured only by an `obtain`/`rcases` pattern whose FIRST
           component is `_`; every numeric projection of such a hypothesis is listed; in every `obtain`/`rcases` pattern
           of Stage11ResidualTarget.lean each named component is used later in its declaration;
      (b5) in the WHOLE source text (comments included): no `#eval`, `#reduce`, `+kernel`, and none of the six forbidden
           words (assembled below, so that this script does not contain them);
      (b6) `set_option` occurs only as a line `set_option maxRecDepth <n> in` at column 0 whose next declaration is a
           theorem, with nothing but a docstring between them;
  (c) statement shape. In the module sources: every theorem statement and every definition equals its fixed block. If a
      printed-statements file is given, on the printed statements (normalised): the checks of the sealed note (N3 (c));
  (d) if a printed-statements file AND a conformance output are given: the printed statement of each of the 21 theorems
      equals (whitespace-normalised, the prefixes TurmiteLean.Parity. and TurmiteLean. removed) the type printed by the
      conformance run for its fixed block, and the printed signature of each of the 9 definitions equals the type the
      conformance run printed for the declared type of its block;
  (e) proof dependencies in the source (N3 (e));
  (f) for each `--negative <file>`: the WHOLE TEXT of that Lean-level control file (comments included), scanned before the
      file is compiled: (f1) no numeral >= 12 follows `lapIter`, `visitedIter` or `BlankResidualOccurrence`; (f2) none of
      `lapSymbols blankStage11`, `lapSymbols (lapIter 11`, `lapVisited blankStage11`, `lapVisited (lapIter 11` occurs;
      (f3) none of the words of (b1) occurs; (f4) NO STAGE INDEX IS MUTATED: each control is marked by a line
      `-- [<label>] from [S<n>]` before its `example`, and the sequence of numerals that follow `lapIter`, `visitedIter`
      and `BlankResidualOccurrence` in its stated proposition (for a refutation `¬ (<statement>)`, in the statement)
      equals that sequence in the fixed statement [S<n>] (compared by script); every `example` of the file is marked.

Module files are read from <modules dir>/<name>.lean, or, for the scratch TEXT copies of the negative controls (which never
end in .lean and are never compiled), from <modules dir>/<name>.lean.txt.
Usage: python3 -I scope_scan.py <statements_s11.md> <modules dir> [<theorem_statements.txt> [<conformance output>]]
       [--negative <control file>]...
"""
import os, re, sys
args = sys.argv[1:]
negs = []
while '--negative' in args:
    k = args.index('--negative')
    negs.append(args[k + 1])
    args = args[:k] + args[k + 2:]
stmts_md, mdir = args[0], args[1]
stmts = args[2] if len(args) > 2 else None
conf = args[3] if len(args) > 3 else None
MODS = ['BlankStage1011', 'Stage11ResidualTarget']
problems = []
text = open(stmts_md, encoding='utf-8').read()
sec9 = text[text.index('## 9. The fixed statements'):]
assign = {}
order = {m: [] for m in MODS}
parts = re.split(r'\n### 9\.\d+ `([A-Za-z0-9]+)\.lean`', sec9)
for k in range(1, len(parts), 2):
    mod, body = parts[k], parts[k + 1]
    for lab, name in re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*', body):
        assign[name] = (lab, mod)
        order[mod].append(name)
blocks = dict((name, body) for lab, name, body in
              re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S))
lab_of = {n: assign[n][0] for n in assign}
name_of = {assign[n][0]: n for n in assign}
print('(a) fixed statements file: %d declarations assigned to %d modules' % (len(assign), len(set(m for _, m in assign.values()))))
if len(assign) != 30 or sorted(set(m for _, m in assign.values())) != sorted(MODS):
    problems.append('(a) the fixed statements file does not list 30 declarations in the two modules')
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
def mod_path(m):
    p = '%s/%s.lean' % (mdir, m)
    return p if os.path.exists(p) else p + '.txt'
src = {m: open(mod_path(m), encoding='utf-8').read() for m in MODS}
print('(a) module files read: %s' % [os.path.basename(mod_path(m)) for m in MODS])
code = {m: '\n'.join('' if l.startswith('import ') else l for l in strip_comments(src[m]).split('\n')) for m in MODS}
found = {m: [mm.group(1) for l in src[m].split('\n') for mm in [gen.match(l)] if mm] for m in MODS}
for m in MODS:
    ok = found[m] == order[m]
    print('(a) %-21s %2d declarations; equal to the fixed list for this module, in order: %s' % (m, len(found[m]), ok))
    if not ok:
        problems.append('(a) %s: found %s, expected %s' % (m, found[m], order[m]))
spans = {}
for m in MODS:
    lines = code[m].split('\n')
    starts = [k for k, l in enumerate(lines) if gen.match(l)]
    for n, k in enumerate(starts):
        end = starts[n + 1] if n + 1 < len(starts) else len(lines)
        chunk = '\n'.join(lines[k:end]).split('\nend TurmiteLean.Parity')[0]
        chunk = re.sub(r'\nset_option [^\n]*\s*$', '', chunk)
        spans[gen.match(lines[k]).group(1)] = (m, chunk)
stext, ptext = {}, {}
for name, (m, chunk) in spans.items():
    mm = re.match(r'^theorem ([\w.]+) : (.*?) :=(.*)$', chunk, flags=re.S)
    if mm:
        stext[name] = mm.group(2)
        ptext[name] = mm.group(3)
def occurs(word, s):
    return re.search(r'(?<![\w\'])' + re.escape(word) + r'(?![\w\'])', s) is not None
flat = {m: re.sub(r'\s+', ' ', code[m]) for m in MODS}
HIPAT = (r'(?<![\w\'])lapIter\s+(\d+)', r'(?<![\w\'])visitedIter\s+(\d+)', r'(?<![\w\'])BlankResidualOccurrence\s+(\d+)')
def high(c):
    hi = []
    for pat in HIPAT:
        for mm in re.finditer(pat, c):
            if int(mm.group(1)) >= 12:
                hi.append(mm.group(0))
    return hi
def numerals(s):
    return [mm.group(2) for mm in re.finditer(r"(?<![\w'])(lapIter|visitedIter|BlankResidualOccurrence)\s+(\d+)", s)]
LAPTERMS = ('lapVisited blankStage11', 'lapVisited (lapIter 11')
# (b1)
for m in MODS:
    c = code[m]
    hi = high(c)
    lv = [w for w in LAPTERMS if w in flat[m]]
    print('(b1) %-21s stage indices >= 12: %s; lapVisited of the stage-11 field: %s' % (m, hi, lv))
    if hi or lv:
        problems.append('(b1) %s: %s %s' % (m, hi, lv))
BALL = ['stageLap', 'returnTime', 'W', 'run', 'step', 'initial', 'departureCount', 'OddBlankReturnDataInjective',
        'DeterminedByData', 'BlankReturnDataEq', 'AdmissibleChange', 'ComponentCertificate', 'historyParity',
        'CompanionCell', 'OnCompanion', 'Exchanged', 'StageAnchorFree']
for m in MODS:
    hits = [w for w in BALL if occurs(w, code[m]) or re.search(r'\.' + re.escape(w) + r'(?![\w\'])', code[m])]
    print('(b1) %-21s forbidden names outside comments, docstrings and imports: %s' % (m, hits))
    if hits:
        problems.append('(b1) %s mentions %s outside comments' % (m, hits))
# (b2)
for m in MODS:
    c = flat[m]
    occ = [mm.start() for mm in re.finditer(r'(?<![\w\'])lapSymbols', c)]
    bad = []
    for pos in occ:
        before = c[max(0, pos - 9):pos]
        after = c[pos + len('lapSymbols'):]
        okp = (before == 'congrArg '
               or re.match(r' blankStage(9|10)(?![\w\'])', after) is not None
               or re.match(r'_blankStage(9|10)(?![\w\'])', after) is not None)
        if not okp or m != 'BlankStage1011':
            bad.append(c[max(0, pos - 12):pos + 30])
    print('(b2) %-21s lapSymbols occurrences: %d; not of an allowed form (or outside BlankStage1011): %s' % (m, len(occ), bad))
    if bad:
        problems.append('(b2) %s: lapSymbols in a form or module not allowed: %s' % (m, bad))
# (b3)
for m in MODS:
    nums = re.findall(r"(?<![\w'])(lapIter_succ'|visitedIter_succ')\s+(\S+)", code[m])
    badn = [(a, b) for a, b in nums if b not in ('9', '10')]
    print("(b3) %-21s lapIter_succ' / visitedIter_succ' indices: %s; others: %s" % (m, [b for _, b in nums], badn))
    if badn:
        problems.append("(b3) %s: lapIter_succ'/visitedIter_succ' with index %s" % (m, badn))
# (b4)
for m in MODS:
    proj = re.findall(r'\.2\.2', code[m])
    print('(b4) %-21s `.2.2` projections outside comments: %d' % (m, len(proj)))
    if proj:
        problems.append('(b4) a `.2.2` projection occurs in %s (lookahead guard)' % os.path.basename(mod_path(m)))
TARGET_HYPS = {'stage11_no_allOddCornerFreeResidual': ['h'], 'no_blankResidualOccurrence_eleven': ['h', 'hres'],
               'blankResidualOccurrence_lower_bound_thirteen': ['h']}
PRED = ['AllOddCornerFreeResidual', 'BlankResidualOccurrence', 'StageAnchorFree']
need = sorted(n for n in stext if any(occurs(p, stext[n]) for p in PRED))
print('(b4) declarations whose statement names a target predicate: %s; covered by TARGET_HYPS: %s'
      % (need, need == sorted(TARGET_HYPS)))
if need != sorted(TARGET_HYPS):
    problems.append('(b4) TARGET_HYPS does not cover exactly the declarations whose statement names a target predicate')
for name, hyps in TARGET_HYPS.items():
    m, chunk = spans.get(name, (None, ''))
    pr = ptext.get(name, '')
    for mm in re.finditer(r'(?:obtain|rcases) ⟨([^⟩]*)⟩ := (\w+)\s*$', pr, flags=re.M):
        if mm.group(2) in hyps:
            comps = [x.strip() for x in mm.group(1).split(',')]
            print('(b4) %s: destructuring of the target-typed hypothesis %s: pattern %s; first component `_`: %s'
                  % (name, mm.group(2), comps, comps[0] == '_'))
            if comps[0] != '_':
                problems.append('(b4) %s: the target-typed hypothesis %s is destructured with a named first component' % (name, mm.group(2)))
    for mm in re.finditer(r'rcases (\w+) with ⟨([^⟩]*)⟩', pr):
        if mm.group(1) in hyps:
            comps = [x.strip() for x in mm.group(2).split(',')]
            print('(b4) %s: rcases of %s: %s' % (name, mm.group(1), comps))
            if comps[0] != '_':
                problems.append('(b4) %s: rcases of %s with a named first component' % (name, mm.group(1)))
    projs = [mm.group(0) for h in hyps for mm in re.finditer(r'(?<![\w.])' + re.escape(h) + r'(\.\d)+', pr)]
    print('(b4) %s: numeric projections of its target-typed hypotheses %s: %s' % (name, hyps, projs))
    if any('.2.2' in x for x in projs):
        problems.append('(b4) %s: a .2.2 projection of a target-typed hypothesis' % name)
for name, (m, chunk) in spans.items():
    if m != 'Stage11ResidualTarget':
        continue
    for mm in re.finditer(r'(?:obtain|rcases) ⟨([^⟩]*)⟩ := ', chunk):
        comps = [x.strip() for x in mm.group(1).split(',')]
        rest = chunk[mm.end():]
        unused = [x for x in comps if x != '_' and not occurs(x, rest)]
        print('(b4) %s: obtain pattern %s; named components unused later: %s' % (name, comps, unused))
        if unused:
            problems.append('(b4) %s: obtain binds %s without using it (should be _)' % (name, unused))
# (b5)
WORDS = ['sor' + 'ry', 'ad' + 'mit', 'ax' + 'iom', 'native' + '_decide', 'un' + 'safe', 'implemented' + '_by']
for m in MODS:
    ev = [w for w in ['#eval', '#reduce', '+kernel'] + WORDS if w in src[m]]
    print('(b5) %-21s #eval / #reduce / +kernel / the six words anywhere in the source: %s' % (m, ev))
    if ev:
        problems.append('(b5) %s contains %s' % (m, ev))
# (b6)
for m in MODS:
    raw_lines = src[m].split('\n')
    clines = strip_comments(src[m]).split('\n')
    so = [n for n, l in enumerate(clines) if re.search(r'\bset_option\b', l)]
    bad6 = []
    for n in so:
        l = raw_lines[n]
        if not re.fullmatch(r'set_option maxRecDepth \d+ in', l):
            bad6.append((n + 1, l))
            continue
        k = n + 1
        while k < len(raw_lines) and not gen.match(raw_lines[k]) and clines[k].strip() == '':
            k += 1
        if k >= len(raw_lines) or not raw_lines[k].startswith('theorem '):
            bad6.append((n + 1, 'not followed by a theorem (only a docstring between): ' + (raw_lines[k][:40] if k < len(raw_lines) else 'EOF')))
    print('(b6) %-21s set_option lines: %d (%s); not of the allowed form or placement: %s'
          % (m, len(so), ', '.join('%d -> %s' % (n + 1, next((gen.match(raw_lines[j]).group(1) for j in range(n + 1, len(raw_lines))
                                                                 if gen.match(raw_lines[j])), '?')) for n in so), bad6))
    if bad6:
        problems.append('(b6) %s: %s' % (m, bad6))
# (c) source shape
diff = [n for n in stext if lab_of.get(n, 'D').startswith('S') and stext[n] != blocks[n][1:-len(' : Prop)')]]
print('(c) source statements differing from their fixed blocks: %s (of %d theorems)' % (diff, len(stext)))
if diff:
    problems.append('(c) source statements differ from the fixed blocks: %s' % diff)
if len(stext) != 21:
    problems.append('(c) %d theorem statements parsed, expected 21' % len(stext))
ddiff = []
for n in assign:
    if lab_of[n].startswith('D'):
        m, chunk = spans[n]
        if chunk.rstrip('\n').rstrip() != blocks[n].rstrip():
            ddiff.append(n)
print('(c) source definitions differing from their fixed blocks: %s (of 9)' % ddiff)
if ddiff:
    problems.append('(c) source definitions differ from the fixed blocks: %s' % ddiff)
def norm(s):
    s = s.replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
    return re.sub(r'\s+', ' ', s).strip()
if stmts:
    printed = {}
    cur = None
    for line in open(stmts, encoding='utf-8').read().split('\n'):
        mm = re.match(r'^@?TurmiteLean\.Parity\.([\w.\']+) : (.*)$', line)
        if mm:
            cur = mm.group(1)
            printed[cur] = mm.group(2)
        elif cur is not None and (line.startswith(' ') or line == ''):
            printed[cur] += '\n' + line
        else:
            cur = None
    P = {n: norm(printed.get(n, '')) for n in assign}
    absent = [n for n in assign if n not in printed]
    print('(c) of the 30 names, printed statements found: %d' % (len(assign) - len(absent)))
    if absent:
        problems.append('(c) printed statements missing for %s' % absent)
    checks = [
        ('[S20] is ∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 11 p',
         P[name_of['S20']] == '∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 11 p'),
        ('[S19] is the universally quantified negation of the target at stage 11',
         P[name_of['S19']] == '∀ (p : LatticeHalfEdge), ¬AllOddCornerFreeResidual (lapIter 11 blank) '
                              '(visitedIter 11 blank emptyVisited) p'),
        ('[S2] is lapIter 10 blank = blankStage10', P[name_of['S2']] == 'lapIter 10 blank = blankStage10'),
        ('[S7] is lapIter 11 blank = blankStage11', P[name_of['S7']] == 'lapIter 11 blank = blankStage11'),
        ('[S4] has the length 44', P[name_of['S4']] == '∃ lap, lap.length = 44'),
        ('[S9] has the length 20', P[name_of['S9']] == '∃ lap, lap.length = 20'),
        ('[S11] names visitedIter 10', 'visitedIter 10 ' in P[name_of['S11']]),
        ('[S12] names visitedIter 11, blankCore, blankRing and blankLap10Trace',
         all(w in P[name_of['S12']] for w in ('visitedIter 11 ', 'blankCore', 'blankRing', 'blankLap10Trace'))),
        ('[S13] names blankThree11 and blankOne11', all(w in P[name_of['S13']] for w in ('blankThree11', 'blankOne11'))),
        ('[S14] names blankStage11Trace', 'blankStage11Trace' in P[name_of['S14']]),
        ('[S15] ends in x ∈ blankOff11', P[name_of['S15']].endswith('x ∈ blankOff11')),
        ('[S16] concludes a CurveConnected statement of tiling (lapIter 11 blank)',
         P[name_of['S16']].endswith('(tiling (lapIter 11 blank)).CurveConnected p q')),
        ('[S17] concludes an existence ending in = 0', '∃ q' in P[name_of['S17']] and P[name_of['S17']].endswith('= 0')),
        ('[S18] concludes an existence ending in = 0', '∃ w s,' in P[name_of['S18']] and P[name_of['S18']].endswith('= 0')),
        ('[S21] ends in 13 ≤ r', P[name_of['S21']].endswith('13 ≤ r')),
    ]
    for label, okc in checks:
        print('(c) printed: %s: %s' % (label, okc))
        if not okc:
            problems.append('(c) printed: %s' % label)
    if conf:
        msgs = []
        for line in open(conf, encoding='utf-8').read().split('\n'):
            if line and not line.startswith(' '):
                msgs.append(line)
            elif msgs and line.startswith(' '):
                msgs[-1] += '\n' + line
        theorems = sorted([n for n in assign if lab_of[n].startswith('S')], key=lambda n: int(lab_of[n][1:]))
        defs = sorted([n for n in assign if lab_of[n].startswith('D')], key=lambda n: int(lab_of[n][1:]))
        want = len(theorems) + len(defs)
        print('(d) conformance messages: %d; theorems: %d; definitions: %d' % (len(msgs), len(theorems), len(defs)))
        if len(msgs) != want:
            problems.append('(d) the conformance output does not consist of %d messages' % want)
        else:
            eq = 0
            for n, t in zip(theorems, msgs[:len(theorems)]):
                tt = norm(t)
                if tt.endswith(' : Prop') and P[n] == tt[:-len(' : Prop')]:
                    eq += 1
                else:
                    problems.append('(d) printed statement of %s differs from the conformance type' % n)
            print('(d) printed theorem statements equal to the conformance types (normalised): %d of %d' % (eq, len(theorems)))
            eqd = 0
            for n, t in zip(defs, msgs[len(theorems):]):
                tt = norm(t)
                if tt.endswith(' : Type') and P[n] == tt[:-len(' : Type')]:
                    eqd += 1
                else:
                    problems.append('(d) printed signature of %s differs from the declared type of its block' % n)
            print('(d) printed definition signatures equal to the declared types of their blocks: %d of %d' % (eqd, len(defs)))
# (e)
def w(n):
    return r"(?<![\w'])" + re.escape(n) + r"(?![\w'])"
dep = [('S4', ['exists_lap_of_first_return']), ('S9', ['exists_lap_of_first_return']),
       ('S5', ['visitCount_eq_count_of_first_return']), ('S10', ['visitCount_eq_count_of_first_return']),
       ('S1', ['visitCount_blankStage9']), ('S6', ['visitCount_blankStage10']),
       ('S2', ["lapIter_succ'", 'lapIter_nine_blank', 'lapSymbols_blankStage9']),
       ('S7', ["lapIter_succ'", 'lapIter_ten_blank', 'lapSymbols_blankStage10']),
       ('S11', ["visitedIter_succ'", 'visitedIter_nine_blank', 'visitCount_blankStage9']),
       ('S12', ["visitedIter_succ'", 'visitedIter_ten_blank', 'visitCount_blankStage10']),
       ('S13', ['lapIter_eleven_blank']),
       ('S14', ['lapIter_eleven_blank', 'gammaCell_iff', 'visitCount_blankStage11']),
       ('S15', ['stage11_odd_iff', 'gammaCell_stage11_iff']),
       ('S16', ['lapIter_eleven_blank']), ('S17', ['lapIter_eleven_blank']),
       ('S18', ['stage11_odd_off_iff', 'stage11Nearby_even', 'stage11Nearby_connected']),
       ('S19', ['allOddCornerFreeResidual_own_cell', 'stage11_component_has_even_cell']),
       ('S20', ['stage11_no_allOddCornerFreeResidual']),
       ('S21', ['blankResidualOccurrence_lower_bound_eleven', 'no_blankResidualOccurrence_eleven'])]
for lab, names in dep:
    n = name_of[lab]
    pr = ptext.get(n, '')
    miss = [x for x in names if not re.search(w(x), pr)]
    print('(e) proof of [%s] %s uses %s: %s' % (lab, n, names, not miss))
    if miss:
        problems.append('(e) the proof of [%s] %s lacks %s' % (lab, n, miss))
# (f)
FIXED_STMT = {lab: blocks[name_of[lab]][1:-len(' : Prop)')] for lab in ['S%d' % k for k in range(1, 22)]}
for neg in negs:
    t = open(neg, encoding='utf-8').read()
    hi = high(t)
    bad = [x for x in ('lapSymbols blankStage11', 'lapSymbols (lapIter 11', 'lapVisited blankStage11', 'lapVisited (lapIter 11')
           if x in re.sub(r'\s+', ' ', t)]
    hits = [x for x in BALL if occurs(x, t)]
    tl = t.split('\n')
    exs = [k for k, l in enumerate(tl) if l.startswith('example')]
    marks = {}
    for k, l in enumerate(tl):
        mm = re.match(r'^-- \[((?:K\d+)|(?:C\d+))\] from \[(S\d+)\]', l)
        if mm:
            nxt = next((j for j in range(k + 1, len(tl)) if tl[j].startswith('example')), None)
            marks[nxt] = (mm.group(1), mm.group(2))
    f4 = []
    unmarked = [k + 1 for k in exs if k not in marks]
    for k in exs:
        if k not in marks:
            continue
        label, src_lab = marks[k]
        mm = re.match(r'^example : (.*?) :=(?=\s|$)', tl[k])
        stated = mm.group(1) if mm else tl[k]
        n1, n0 = numerals(stated), numerals(FIXED_STMT[src_lab])
        if n1 != n0:
            f4.append('%s (from [%s]): %s vs %s' % (label, src_lab, n1, n0))
    print('(f) control file %s (whole text): stage indices >= 12 after lapIter/visitedIter/BlankResidualOccurrence: %s; a lap '
          'or a visited-set update of the stage-11 field: %s; words of (b1): %s; examples: %d, marked: %d, unmarked lines: '
          '%s; (f4) mutated stage-index sequences: %s'
          % (os.path.basename(neg), hi, bad, hits, len(exs), len([k for k in exs if k in marks]), unmarked, f4))
    if hi or bad or hits or f4 or unmarked:
        problems.append('(f) the control file %s: %s %s %s %s %s' % (os.path.basename(neg), hi, bad, hits, f4, unmarked))
for p in problems:
    print('PROBLEM', p)
print('SCOPE SCAN', 'PASS' if not problems else 'FAIL (%d)' % len(problems))
sys.exit(0 if not problems else 1)
