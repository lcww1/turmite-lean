"""Scope scan of the m6-stage9-residual-components milestone (a read-only text check: reads files, writes nothing,
computes nothing about cells, curves, laps, walks or configurations). Failure-exiting; its output does not depend on time,
machine state or the paths given. Adapted by this milestone's agent from docs/m6_stage7_residual_components_evidence/
scope_scan.py, with the rules of the orchestrating session's sealed note (N3) and the brief (section 4.3):

  (a) the declarations of the two new modules are exactly [D1]-[D4] and [S1]-[S18] of the fixed statements file, each in
      the module the file assigns it, in the file's order (no helper);
  (b) outside comments, docstrings and import lines (a reference counted also after a dot):
      (b1) no numeral >= 10 follows `lapIter` or `visitedIter`; beyond the note, none follows `BlankResidualOccurrence`;
           none of the words stageLap, returnTime, W, run, step, initial, departureCount, OddBlankReturnDataInjective,
           DeterminedByData, BlankReturnDataEq, AdmissibleChange, ComponentCertificate, historyParity, CompanionCell,
           OnCompanion, Exchanged, StageAnchorFree occurs; neither `lapVisited blankStage9` nor `lapVisited (lapIter 9`
           occurs;
      (b2) `lapSymbols` occurs only in BlankStage89.lean, and every occurrence there is one of `lapSymbols blankStage7`,
           `lapSymbols blankStage8`, `congrArg lapSymbols`, `lapSymbols_blankStage7`, `lapSymbols_blankStage8` (it is never
           applied to blankStage9 or to lapIter 9 blank);
      (b3) every `lapIter_succ'` and every `visitedIter_succ'` is followed by the numeral 7 or 8;
      (b4) no `.2.2` projection occurs in the new modules; in every `obtain` / `rcases` pattern of
           Stage9ResidualTarget.lean, each named component is used later in its declaration (the unused ones are `_`);
      (b5) in the WHOLE source text (comments included): no `#eval`, `#reduce`, `+kernel`, and none of the six forbidden
           words (assembled below, so that this script does not contain them);
  (c) statement shape. In the module sources: every theorem statement and every definition equals its fixed block. If a
      printed-statements file is given, on the printed statements (normalised): [S17] is
      `∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 9 p`; [S16] is the universally quantified negation of
      `AllOddCornerFreeResidual (lapIter 9 blank) (visitedIter 9 blank emptyVisited) p`; [S2] is
      `lapIter 8 blank = blankStage8` and [S7] is `lapIter 9 blank = blankStage9`; [S12] names `visitedIter 9`,
      `blankCore` and `blankRing`; [S13] and [S14] end in `x ∈ blankEast`; [S15] names `lapIter 9 blank` twice and is an
      implication into `GammaCell`; [S18] ends in `11 ≤ r`; [S4] and [S9] have the length 4;
  (d) if a printed-statements file AND a conformance output are given: the printed statement of each of the 18 theorems
      equals (whitespace-normalised, the prefixes TurmiteLean.Parity. and TurmiteLean. removed) the type printed by the
      conformance run for its fixed block, and the printed signature of each of the 4 definitions equals the type the
      conformance run printed for the declared type of its block;
  (e) proof dependencies in the source (N3): [S4], [S9] use exists_lap_of_first_return; [S5], [S10] use
      visitCount_eq_count_of_first_return; [S1] uses visitCount_blankStage7; [S6] uses visitCount_blankStage8; [S2] uses
      lapIter_succ', lapIter_seven_blank, lapSymbols_blankStage7; [S7] uses lapIter_succ', lapIter_eight_blank,
      lapSymbols_blankStage8; [S11] uses visitedIter_succ', visitedIter_seven_blank, visitCount_blankStage7; [S12] uses
      visitedIter_succ', visitedIter_eight_blank, visitCount_blankStage8; [S14] uses lapIter_nine_blank, gammaCell_iff,
      visitCount_blankStage9; [S15] uses stage9_odd_iff and gammaCell_stage9_iff; [S16] uses
      allOddCornerFreeResidual_own_cell and no_odd_cell_off_origin_curve_stage9; [S17] uses
      stage9_no_allOddCornerFreeResidual; [S18] uses blankResidualOccurrence_lower_bound_nine and
      no_blankResidualOccurrence_nine;
  (f) if `--negative <file>` is given: the WHOLE TEXT of that Lean-level negative-control file (comments included), to be
      scanned before the file is compiled: no numeral >= 10 follows `lapIter`, `visitedIter` or `BlankResidualOccurrence`;
      none of `lapSymbols blankStage9`, `lapSymbols (lapIter 9`, `lapVisited blankStage9`, `lapVisited (lapIter 9`
      occurs; none of the words of (b1) occurs.

Module files are read from <modules dir>/<name>.lean, or, for the scratch TEXT copies of the negative controls (which never
end in .lean and are never compiled), from <modules dir>/<name>.lean.txt.
Usage: python3 -I scope_scan.py <statements_s9.md> <modules dir> [<theorem_statements.txt> [<conformance output>]]
       [--negative <negative-control file>]
"""
import os, re, sys
args = sys.argv[1:]
neg = None
if '--negative' in args:
    k = args.index('--negative')
    neg = args[k + 1]
    args = args[:k] + args[k + 2:]
stmts_md, mdir = args[0], args[1]
stmts = args[2] if len(args) > 2 else None
conf = args[3] if len(args) > 3 else None
MODS = ['BlankStage89', 'Stage9ResidualTarget']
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
if len(assign) != 22 or sorted(set(m for _, m in assign.values())) != sorted(MODS):
    problems.append('(a) the fixed statements file does not list 22 declarations in the two modules')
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
            if int(mm.group(1)) >= 10:
                hi.append(mm.group(0))
    return hi
# (b1)
for m in MODS:
    c = code[m]
    hi = high(c)
    lv = [w for w in ('lapVisited blankStage9', 'lapVisited (lapIter 9') if w in flat[m]]
    print('(b1) %-21s stage indices >= 10: %s; lapVisited of the stage-9 field: %s' % (m, hi, lv))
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
               or re.match(r' blankStage[78](?![\w\'])', after) is not None
               or re.match(r'_blankStage[78](?![\w\'])', after) is not None)
        if not okp or m != 'BlankStage89':
            bad.append(c[max(0, pos - 12):pos + 30])
    print('(b2) %-21s lapSymbols occurrences: %d; not of an allowed form (or outside BlankStage89): %s' % (m, len(occ), bad))
    if bad:
        problems.append('(b2) %s: lapSymbols in a form or module not allowed: %s' % (m, bad))
# (b3)
for m in MODS:
    nums = re.findall(r"(?<![\w'])(lapIter_succ'|visitedIter_succ')\s+(\S+)", code[m])
    badn = [(a, b) for a, b in nums if b not in ('7', '8')]
    print("(b3) %-21s lapIter_succ' / visitedIter_succ' indices: %s; others: %s" % (m, [b for _, b in nums], badn))
    if badn:
        problems.append("(b3) %s: lapIter_succ'/visitedIter_succ' with index %s" % (m, badn))
# (b4)
for m in MODS:
    proj = re.findall(r'\.2\.2', code[m])
    print('(b4) %-21s `.2.2` projections outside comments: %d' % (m, len(proj)))
    if proj:
        problems.append('(b4) a `.2.2` projection occurs in %s (lookahead guard)' % os.path.basename(mod_path(m)))
for name, (m, chunk) in spans.items():
    if m != 'Stage9ResidualTarget':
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
# (c) source shape
diff = [n for n in stext if lab_of.get(n, 'D').startswith('S') and stext[n] != blocks[n][1:-len(' : Prop)')]]
print('(c) source statements differing from their fixed blocks: %s (of %d theorems)' % (diff, len(stext)))
if diff:
    problems.append('(c) source statements differ from the fixed blocks: %s' % diff)
if len(stext) != 18:
    problems.append('(c) %d theorem statements parsed, expected 18' % len(stext))
ddiff = []
for n in assign:
    if lab_of[n].startswith('D'):
        m, chunk = spans[n]
        if chunk.rstrip('\n').rstrip() != blocks[n].rstrip():
            ddiff.append(n)
print('(c) source definitions differing from their fixed blocks: %s (of 4)' % ddiff)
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
    print('(c) of the 22 names, printed statements found: %d' % (len(assign) - len(absent)))
    if absent:
        problems.append('(c) printed statements missing for %s' % absent)
    checks = [
        ('[S17] is ∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 9 p',
         P[name_of['S17']] == '∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 9 p'),
        ('[S16] is the universally quantified negation of the target at stage 9',
         P[name_of['S16']] == '∀ (p : LatticeHalfEdge), ¬AllOddCornerFreeResidual (lapIter 9 blank) '
                              '(visitedIter 9 blank emptyVisited) p'),
        ('[S2] is lapIter 8 blank = blankStage8', P[name_of['S2']] == 'lapIter 8 blank = blankStage8'),
        ('[S7] is lapIter 9 blank = blankStage9', P[name_of['S7']] == 'lapIter 9 blank = blankStage9'),
        ('[S12] names visitedIter 9, blankCore and blankRing',
         all(w in P[name_of['S12']] for w in ('visitedIter 9 ', 'blankCore', 'blankRing'))),
        ('[S13] ends in x ∈ blankEast', P[name_of['S13']].endswith('x ∈ blankEast')),
        ('[S14] ends in x ∈ blankEast', P[name_of['S14']].endswith('x ∈ blankEast')),
        ('[S15] names lapIter 9 blank twice and is an implication into GammaCell',
         P[name_of['S15']].count('lapIter 9 blank') == 2 and '→ GammaCell (lapIter 9 blank) w' in P[name_of['S15']]),
        ('[S18] ends in 11 ≤ r', P[name_of['S18']].endswith('11 ≤ r')),
        ('[S4] has the length 4', P[name_of['S4']] == '∃ lap, lap.length = 4'),
        ('[S9] has the length 4', P[name_of['S9']] == '∃ lap, lap.length = 4'),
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
       ('S1', ['visitCount_blankStage7']), ('S6', ['visitCount_blankStage8']),
       ('S2', ["lapIter_succ'", 'lapIter_seven_blank', 'lapSymbols_blankStage7']),
       ('S7', ["lapIter_succ'", 'lapIter_eight_blank', 'lapSymbols_blankStage8']),
       ('S11', ["visitedIter_succ'", 'visitedIter_seven_blank', 'visitCount_blankStage7']),
       ('S12', ["visitedIter_succ'", 'visitedIter_eight_blank', 'visitCount_blankStage8']),
       ('S14', ['lapIter_nine_blank', 'gammaCell_iff', 'visitCount_blankStage9']),
       ('S15', ['stage9_odd_iff', 'gammaCell_stage9_iff']),
       ('S16', ['allOddCornerFreeResidual_own_cell', 'no_odd_cell_off_origin_curve_stage9']),
       ('S17', ['stage9_no_allOddCornerFreeResidual']),
       ('S18', ['blankResidualOccurrence_lower_bound_nine', 'no_blankResidualOccurrence_nine'])]
for lab, names in dep:
    n = name_of[lab]
    pr = ptext.get(n, '')
    miss = [x for x in names if not re.search(w(x), pr)]
    print('(e) proof of [%s] %s uses %s: %s' % (lab, n, names, not miss))
    if miss:
        problems.append('(e) the proof of [%s] %s lacks %s' % (lab, n, miss))
# (f)
if neg:
    t = open(neg, encoding='utf-8').read()
    hi = high(t)
    bad = [x for x in ('lapSymbols blankStage9', 'lapSymbols (lapIter 9', 'lapVisited blankStage9', 'lapVisited (lapIter 9')
           if x in re.sub(r'\s+', ' ', t)]
    hits = [x for x in BALL if occurs(x, t)]
    print('(f) negative-control file %s (whole text): stage indices >= 10 after lapIter/visitedIter/BlankResidualOccurrence: '
          '%s; a lap or a visited-set update of the stage-9 field: %s; words of (b1): %s' % (os.path.basename(neg), hi, bad, hits))
    if hi or bad or hits:
        problems.append('(f) the negative-control file names %s %s %s' % (hi, bad, hits))
for p in problems:
    print('PROBLEM', p)
print('SCOPE SCAN', 'PASS' if not problems else 'FAIL (%d)' % len(problems))
sys.exit(0 if not problems else 1)
