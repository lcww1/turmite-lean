"""Scope scan of the m6-stage13-residual-components milestone (a read-only text check: reads files, writes nothing,
computes nothing about cells, curves, laps, walks or configurations). Failure-exiting; its output does not depend on time
or machine state; it prints every file it opened. Adapted by this milestone's agent from the m6-stage11 agent's
scope_scan.py (docs/m6_stage11_residual_components_evidence/), with the rules of the orchestrating session's sealed note
(N3), as amended by its continuation message (A1), and the brief (section 4.3):

  (a) the declarations of the three new modules are exactly [D1]-[D8] and [S1]-[S44] of the fixed statements file, each
      in the module the file assigns it, in the file's order (no helper);
  (b) outside comments, docstrings and import lines (a reference counted also after a dot):
      (b0) in ALL three: none of the words stageLap, returnTime, W, run, step, initial, departureCount,
           OddBlankReturnDataInjective, DeterminedByData, BlankReturnDataEq, AdmissibleChange, ComponentCertificate,
           historyParity; none of `lapVisited blankStage13`, `lapVisited (lapIter 13`, `lapVisited blankStage14`,
           `lapVisited (lapIter 14`; in the WHOLE source (comments included) no `#eval`, `#reduce`, `+kernel` and none of
           the six forbidden words (assembled below, so that this script does not contain them); `set_option` only as a
           line `set_option maxRecDepth <n> in` at column 0 whose next declaration is a theorem;
      (b1) BlankStage1213.lean: no numeral >= 14 after `lapIter`, `visitedIter` or `BlankResidualOccurrence`; none of
           CompanionCell, OnCompanion, Exchanged, AttachedAt, StageAnchorFree, blankStage14; every `lapSymbols` is one
           of `lapSymbols blankStage11`, `lapSymbols blankStage12`, `congrArg lapSymbols`, `lapSymbols_blankStage11`,
           `lapSymbols_blankStage12`; every `lapIter_succ'` and `visitedIter_succ'` is followed by 11 or 12;
      (b2) Stage13ResidualTarget.lean (stage 13 ONLY): no numeral >= 14 after the three; NONE of lapSymbols, lapVisited,
           lapIter_succ', visitedIter_succ', CompanionCell, OnCompanion, Exchanged, AttachedAt, blankStage14; no `.2.2`;
      (b3) Stage13Lookahead.lean: no numeral >= 15 after the three; `visitedIter` followed only by 13; every
           `lapIter_succ'` followed by 13; `visitedIter_succ'` and `lapVisited` do not occur; every `lapSymbols` is one of
           `lapSymbols blankStage13`, `lapSymbols (lapIter 13 blank)`, `congrArg lapSymbols`, `lapSymbols_blankStage13`;
           (amendment A1) the texts `lapSymbols blankStage14`, `lapSymbols (lapIter 14` and `blankStage14 <term> +
           increment` occur NOWHERE;
      (b4) informative: every obtain/rcases destructuring of a target-typed hypothesis and its projections are listed;
           in every obtain/rcases pattern of the three modules each named component is used later in its declaration;
  (c) statement shape. In the module sources: every theorem statement and every definition equals its fixed block. If a
      printed-statements file is given, on the printed statements (normalised): the checks of N3 (c);
  (d) if a printed-statements file AND a conformance output are given: the printed statement of each of the 44 theorems
      equals (whitespace-normalised, the prefixes TurmiteLean.Parity. and TurmiteLean. removed) the type printed by the
      conformance run for its fixed block, and the printed signature of each of the 8 definitions equals the type the
      conformance run printed for the declared type of its block;
  (e) proof dependencies in the source (N3 (e), with A1 for [S35]);
  (f) for each `--negative <file>`: the WHOLE TEXT of that Lean-level control file (comments included), scanned before the
      file is compiled: (f1) no numeral >= 15 after `lapIter`, `visitedIter` or `BlankResidualOccurrence`; (f2) none of
      `lapSymbols blankStage14`, `lapSymbols (lapIter 14`, `lapVisited` occurs; (f3) none of the words of (b0) occurs;
      (f4) NO STAGE INDEX IS MUTATED: each control is marked by a line `-- [<label>] from [S<n>]` before its `example`, and
      the sequence of numerals that follow `lapIter`, `visitedIter` and `BlankResidualOccurrence` in its stated
      proposition (for a refutation `¬ (<statement>)`, in the statement) equals that sequence in [S<n>]; (f5) the
      sequence of `lapSymbols <argument>` applications there equals that of [S<n>]; every `example` of the file is marked.
Module files are read from <modules dir>/<name>.lean, or, for the scratch TEXT copies of the negative controls (which never
end in .lean and are never compiled), from <modules dir>/<name>.lean.txt.
Usage: python3 -I scope_scan.py <statements_s13.md> <modules dir> [<theorem_statements.txt> [<conformance output>]]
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
MODS = ['BlankStage1213', 'Stage13ResidualTarget', 'Stage13Lookahead']
B1, R2, L3 = MODS
problems = []
opened = []
def rd(p):
    opened.append(p)
    return open(p, encoding='utf-8').read()
text = rd(stmts_md)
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
if len(assign) != 52 or sorted(set(m for _, m in assign.values())) != sorted(MODS):
    problems.append('(a) the fixed statements file does not list 52 declarations in the three modules')
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
def mod_path(m):
    p = '%s/%s.lean' % (mdir, m)
    return p if os.path.exists(p) else p + '.txt'
src = {m: rd(mod_path(m)) for m in MODS}
print('(a) module files read: %s' % [os.path.basename(mod_path(m)) for m in MODS])
code = {m: '\n'.join('' if l.startswith('import ') else l for l in strip_comments(src[m]).split('\n')) for m in MODS}
found = {m: [mm.group(1) for l in src[m].split('\n') for mm in [gen.match(l)] if mm] for m in MODS}
for m in MODS:
    ok = found[m] == order[m]
    print('(a) %-22s %2d declarations; equal to the fixed list for this module, in order: %s' % (m, len(found[m]), ok))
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
def occurs_any(word, s):
    return occurs(word, s) or re.search(r'\.' + re.escape(word) + r'(?![\w\'])', s) is not None
flat = {m: re.sub(r'\s+', ' ', code[m]) for m in MODS}
def stage_refs(c):
    return [(mm.group(1), int(mm.group(2))) for mm in
            re.finditer(r"(?<![\w'])(lapIter|visitedIter|BlankResidualOccurrence)\s+(\d+)", c)]
def numerals(s):
    return [mm.group(2) for mm in re.finditer(r"(?<![\w'])(lapIter|visitedIter|BlankResidualOccurrence)\s+(\d+)", s)]
def lapsym_apps(s):
    s = re.sub(r'\s+', ' ', s)
    return [mm.group(1) for mm in re.finditer(r"(?<![\w'])lapSymbols ((?:\([^()]*\))|[\w.']+)", s)]
# (b0)
BALL = ['stageLap', 'returnTime', 'W', 'run', 'step', 'initial', 'departureCount', 'OddBlankReturnDataInjective',
        'DeterminedByData', 'BlankReturnDataEq', 'AdmissibleChange', 'ComponentCertificate', 'historyParity']
LAPV = ('lapVisited blankStage13', 'lapVisited (lapIter 13', 'lapVisited blankStage14', 'lapVisited (lapIter 14')
WORDS = ['sor' + 'ry', 'ad' + 'mit', 'ax' + 'iom', 'native' + '_decide', 'un' + 'safe', 'implemented' + '_by']
for m in MODS:
    hits = [w for w in BALL if occurs_any(w, code[m])]
    lv = [w for w in LAPV if w in flat[m]]
    ev = [w for w in ['#eval', '#reduce', '+kernel'] + WORDS if w in src[m]]
    print('(b0) %-22s words of (b0): %s; lapVisited of stage 13/14: %s; #eval/#reduce/+kernel/the six words anywhere: %s'
          % (m, hits, lv, ev))
    if hits or lv or ev:
        problems.append('(b0) %s: %s %s %s' % (m, hits, lv, ev))
    raw_lines = src[m].split('\n')
    clines = strip_comments(src[m]).split('\n')
    so = [n for n, l in enumerate(clines) if re.search(r'\bset_option\b', l)]
    bad6 = []
    for n in so:
        l = raw_lines[n]
        if not re.fullmatch(r'set_option maxRecDepth \d+ in', l):
            bad6.append((n + 1, l)); continue
        k = n + 1
        while k < len(raw_lines) and not gen.match(raw_lines[k]) and clines[k].strip() == '':
            k += 1
        if k >= len(raw_lines) or not raw_lines[k].startswith('theorem '):
            bad6.append((n + 1, 'not followed by a theorem'))
    print('(b0) %-22s set_option lines: %d; not of the allowed form or placement: %s' % (m, len(so), bad6))
    if bad6:
        problems.append('(b0) %s: %s' % (m, bad6))
def lapsym_check(m, allowed_after, label):
    c = flat[m]
    occ = [mm.start() for mm in re.finditer(r"(?<![\w'])lapSymbols", c)]
    bad = []
    for pos in occ:
        before = c[max(0, pos - 9):pos]
        after = c[pos + len('lapSymbols'):]
        okp = before == 'congrArg ' or any(re.match(a, after) for a in allowed_after)
        if not okp:
            bad.append(c[max(0, pos - 12):pos + 34])
    print('%s %-22s lapSymbols occurrences: %d; not of an allowed form: %s' % (label, m, len(occ), bad))
    if bad:
        problems.append('%s %s: lapSymbols in a form not allowed: %s' % (label, m, bad))
def succ_check(m, allowed, label):
    nums = re.findall(r"(?<![\w'])(lapIter_succ'|visitedIter_succ')\s+(\S+)", code[m])
    badn = [(a, b) for a, b in nums if b not in allowed.get(a, ())]
    print("%s %-22s lapIter_succ' / visitedIter_succ' indices: %s; not allowed: %s" % (label, m, nums, badn))
    if badn:
        problems.append("%s %s: %s" % (label, m, badn))
# (b1)
hi = [r for r in stage_refs(code[B1]) if r[1] >= 14]
nm = [w for w in ['CompanionCell', 'OnCompanion', 'Exchanged', 'AttachedAt', 'StageAnchorFree', 'blankStage14']
      if occurs_any(w, code[B1])]
print('(b1) %-22s stage references >= 14: %s; forbidden names: %s' % (B1, hi, nm))
if hi or nm:
    problems.append('(b1) %s: %s %s' % (B1, hi, nm))
lapsym_check(B1, [r' blankStage1[12](?![\w\'])', r'_blankStage1[12](?![\w\'])'], '(b1)')
succ_check(B1, {"lapIter_succ'": ('11', '12'), "visitedIter_succ'": ('11', '12')}, '(b1)')
# (b2)
hi = [r for r in stage_refs(code[R2]) if r[1] >= 14]
nm = [w for w in ['lapSymbols', 'lapVisited', "lapIter_succ'", "visitedIter_succ'", 'CompanionCell', 'OnCompanion',
                  'Exchanged', 'AttachedAt', 'blankStage14'] if occurs_any(w, code[R2])]
proj = re.findall(r'\.2\.2', code[R2])
print('(b2) %-22s stage references >= 14: %s; forbidden names: %s; `.2.2` projections: %d' % (R2, hi, nm, len(proj)))
if hi or nm or proj:
    problems.append('(b2) %s: %s %s %d' % (R2, hi, nm, len(proj)))
# (b3)
hi = [r for r in stage_refs(code[L3]) if r[1] >= 15]
vi = [r for r in stage_refs(code[L3]) if r[0] == 'visitedIter' and r[1] != 13]
nm = [w for w in ["visitedIter_succ'", 'lapVisited'] if occurs_any(w, code[L3])]
f14 = [x for x in ('lapSymbols blankStage14', 'lapSymbols (lapIter 14') if x in flat[L3]]
f14 += re.findall(r"blankStage14 (?:\([^()]*\)|[\w.']+) \+ increment", flat[L3])
print('(b3) %-22s stage references >= 15: %s; visitedIter other than 13: %s; forbidden names: %s; the symbol after lap 14 '
      '(A1: nowhere): %s' % (L3, hi, vi, nm, f14))
if hi or vi or nm or f14:
    problems.append('(b3) %s: %s %s %s %s' % (L3, hi, vi, nm, f14))
lapsym_check(L3, [r' blankStage13(?![\w\'])', r' \(lapIter 13 blank\)', r'_blankStage13(?![\w\'])'], '(b3)')
succ_check(L3, {"lapIter_succ'": ('13',)}, '(b3)')
# (b4) informative + unused components
TARGET_HYPS = {'allOddCornerFreeResidual_of_connected': ['h'], 'stage13_residual_only_on_candidate_loop': ['h'],
               'blankResidualOccurrence_thirteen_iff': ['h']}
for name, hyps in TARGET_HYPS.items():
    pr = ptext.get(name, '')
    for mm in re.finditer(r'(?:obtain|rcases) ⟨([^⟩]*)⟩ := (\w+)\s*$', pr, flags=re.M):
        if mm.group(2) in hyps:
            print('(b4) %s: destructuring of the target-typed hypothesis %s: pattern ⟨%s⟩' % (name, mm.group(2), mm.group(1)))
    projs = [mm.group(0) for h in hyps for mm in re.finditer(r'(?<![\w.])' + re.escape(h) + r'(\.\d)+', pr)]
    print('(b4) %s: numeric projections of its target-typed hypotheses %s: %s' % (name, hyps, projs))
for name, (m, chunk) in spans.items():
    for mm in re.finditer(r'(?:obtain|rcases) [^⟨\n]*?⟨([^⟩\n]*)⟩', chunk):
        comps = [x.strip() for x in re.split(r'[,|]', mm.group(1))]
        rest = chunk[mm.end():]
        unused = [x for x in comps if x and x != '_' and not occurs(x, rest)]
        if unused:
            print('(b4) %s: pattern ⟨%s⟩: named components unused later: %s' % (name, mm.group(1), unused))
            problems.append('(b4) %s: a pattern binds %s without using it (should be _)' % (name, unused))
print('(b4) obtain/rcases patterns checked for unused named components in all three modules')
# (c) source shape
diff = [n for n in stext if lab_of.get(n, 'D').startswith('S') and stext[n] != blocks[n][1:-len(' : Prop)')]]
print('(c) source statements differing from their fixed blocks: %s (of %d theorems)' % (diff, len(stext)))
if diff:
    problems.append('(c) source statements differ from the fixed blocks: %s' % diff)
if len(stext) != 44:
    problems.append('(c) %d theorem statements parsed, expected 44' % len(stext))
ddiff = [n for n in assign if lab_of[n].startswith('D') and spans[n][1].rstrip('\n').rstrip() != blocks[n].rstrip()]
print('(c) source definitions differing from their fixed blocks: %s (of 8)' % ddiff)
if ddiff:
    problems.append('(c) source definitions differ from the fixed blocks: %s' % ddiff)
def norm(s):
    s = s.replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
    return re.sub(r'\s+', ' ', s).strip()
if stmts:
    printed = {}
    cur = None
    for line in rd(stmts).split('\n'):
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
    print('(c) of the 52 names, printed statements found: %d' % (len(assign) - len(absent)))
    if absent:
        problems.append('(c) printed statements missing for %s' % absent)
    S = lambda k: P[name_of['S%d' % k]]
    checks = [
        ('[S42] is ∃ p, BlankResidualOccurrence 13 p', S(42) == '∃ p, BlankResidualOccurrence 13 p'),
        ('[S41] is BlankResidualOccurrence 13 stage13Candidate', S(41) == 'BlankResidualOccurrence 13 stage13Candidate'),
        ('[S43] is a universally quantified equivalence ending in p ∈ loopHalfEdges (0, 2)',
         S(43).startswith('∀ (p : LatticeHalfEdge), BlankResidualOccurrence 13 p ↔') and
         S(43).endswith('p ∈ loopHalfEdges (0, 2)')),
        ('[S44] ends in 13 ≤ r', S(44).endswith('13 ≤ r')),
        ('[S2] is lapIter 12 blank = blankStage12', S(2) == 'lapIter 12 blank = blankStage12'),
        ('[S7] is lapIter 13 blank = blankStage13', S(7) == 'lapIter 13 blank = blankStage13'),
        ('[S30] is lapIter 14 blank = blankStage14', S(30) == 'lapIter 14 blank = blankStage14'),
        ('[S4] has the length 4', S(4) == '∃ lap, lap.length = 4'),
        ('[S9] has the length 4', S(9) == '∃ lap, lap.length = 4'),
        ('[S32] has the length 4', S(32) == '∃ lap, lap.length = 4'),
        ('[S11] names visitedIter 12, blankCore, blankRing and blankLap10Trace',
         all(w in S(11) for w in ('visitedIter 12 ', 'blankCore', 'blankRing', 'blankLap10Trace'))),
        ('[S12] names visitedIter 13, blankCore, blankRing and blankLap10Trace',
         all(w in S(12) for w in ('visitedIter 13 ', 'blankCore', 'blankRing', 'blankLap10Trace'))),
        ('[S15] ends in x ∈ blankOne12', S(15).endswith('x ∈ blankOne12')),
        ('[S16] ends in x ∈ stage13Corners', S(16).endswith('x ∈ stage13Corners')),
        ('[S17] ends in q ∈ loopHalfEdges (0, 2)', S(17).endswith('q ∈ loopHalfEdges (0, 2)')),
        ('[S24] names MeetsLine, AboveLine, IsCornerCell, GammaCell (lapIter 13 blank) and not lapSymbols',
         all(w in S(24) for w in ('MeetsLine', 'AboveLine', 'IsCornerCell', 'GammaCell (lapIter 13 blank)')) and
         'lapSymbols' not in S(24)),
        ('[S28] ends in p ∈ loopHalfEdges (0, 2)', S(28).endswith('p ∈ loopHalfEdges (0, 2)')),
        ('[S35] is a universally quantified negation naming lapIter 14 blank',
         S(35).startswith('∀ ') and '¬AttachedAt (lapIter 14 blank)' in S(35)),
        ('[S36] is a universally quantified negation naming lapIter 14 blank',
         S(36).startswith('∀ ') and '¬CompanionCell (lapIter 14 blank)' in S(36)),
        ('[S37] names lapSymbols (lapIter 13 blank)', 'lapSymbols (lapIter 13 blank)' in S(37)),
        ('[S38] names lapSymbols (lapIter 13 blank)', 'lapSymbols (lapIter 13 blank)' in S(38)),
        ('[S39] is StageAnchorFree (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate',
         S(39) == 'StageAnchorFree (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate'),
    ]
    for label, okc in checks:
        print('(c) printed: %s: %s' % (label, okc))
        if not okc:
            problems.append('(c) printed: %s' % label)
    if conf:
        msgs = []
        for line in rd(conf).split('\n'):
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
       ('S32', ['exists_lap_of_first_return']),
       ('S5', ['visitCount_eq_count_of_first_return']), ('S10', ['visitCount_eq_count_of_first_return']),
       ('S33', ['visitCount_eq_count_of_first_return']),
       ('S1', ['visitCount_blankStage11']), ('S6', ['visitCount_blankStage12']), ('S29', ['visitCount_blankStage13']),
       ('S2', ["lapIter_succ'", 'lapIter_eleven_blank', 'lapSymbols_blankStage11']),
       ('S7', ["lapIter_succ'", 'lapIter_twelve_blank', 'lapSymbols_blankStage12']),
       ('S30', ["lapIter_succ'", 'lapIter_thirteen_blank', 'lapSymbols_blankStage13']),
       ('S11', ["visitedIter_succ'", 'visitedIter_eleven_blank', 'visitCount_blankStage11']),
       ('S12', ["visitedIter_succ'", 'visitedIter_twelve_blank', 'visitCount_blankStage12']),
       ('S13', ['lapIter_thirteen_blank']),
       ('S14', ['lapIter_thirteen_blank', 'gammaCell_iff', 'visitCount_blankStage13']),
       ('S15', ['stage13_odd_iff', 'gammaCell_stage13_iff']),
       ('S16', ['visitedIter_thirteen_blank', 'isCornerCell_iff_pairs']),
       ('S17', ['connected_iff_two_orbits', 'orbit_iff_period_representatives'])] + \
      [('S%d' % k, ['stage13_candidate_component']) for k in range(18, 24)] + \
      [('S24', ['stage13_candidate_visited', 'stage13_candidate_off_gamma', 'stage13_candidate_not_meetsLine',
                'stage13_candidate_above', 'stage13_candidate_odd', 'stage13_candidate_no_corner']),
       ('S27', ['gammaCell_stage13_iff', 'isCornerCell_stage13_iff']),
       ('S28', ['allOddCornerFreeResidual_own_cell', 'stage13_odd_off_iff', 'stage13_candidate_cases',
                'stage13Nearby_connected']),
       ('S34', ['lapIter_fourteen_blank', 'gammaCell_iff', 'visitCount_blankStage14']),
       ('S35', ['exchanged_iff', 'lapIter_fourteen_blank', 'visitCount_blankStage14']),
       ('S36', ['stage14_no_attachment']),
       ('S37', ['stage13_candidate_component', "lapIter_succ'"]),
       ('S38', ['stage14_no_companionCell']),
       ('S39', ['stage13_candidate_visited', 'stage13_candidate_off_gamma', 'stage13_candidate_off_next_gamma',
                'stage13_candidate_no_next_companion']),
       ('S40', ['stage13_candidate_stageAnchorFree']), ('S41', ['stage13_candidate_residual']),
       ('S42', ['blankResidualOccurrence_thirteen']),
       ('S43', ['stage13_residual_only_on_candidate_loop', 'allOddCornerFreeResidual_of_connected',
                'stage13_candidate_residual']),
       ('S44', ['exists_blankResidualOccurrence_thirteen', 'blankResidualOccurrence_lower_bound_thirteen'])]
for lab, names in dep:
    n = name_of[lab]
    pr = ptext.get(n, '')
    miss = [x for x in names if not re.search(w(x), pr)]
    print('(e) proof of [%s] %s uses %s: %s' % (lab, n, names, not miss))
    if miss:
        problems.append('(e) the proof of [%s] %s lacks %s' % (lab, n, miss))
# (f)
FIXED_STMT = {lab: blocks[name_of[lab]][1:-len(' : Prop)')] for lab in ['S%d' % k for k in range(1, 45)]}
for neg in negs:
    t = rd(neg)
    hi = [r for r in stage_refs(t) if r[1] >= 15]
    bad = [x for x in ('lapSymbols blankStage14', 'lapSymbols (lapIter 14', 'lapVisited') if x in re.sub(r'\s+', ' ', t)]
    hits = [x for x in BALL if occurs(x, t)]
    tl = t.split('\n')
    exs = [k for k, l in enumerate(tl) if l.startswith('example')]
    marks = {}
    for k, l in enumerate(tl):
        mm = re.match(r'^-- \[((?:K\d+)|(?:C\d+))\] from \[(S\d+)\]', l)
        if mm:
            nxt = next((j for j in range(k + 1, len(tl)) if tl[j].startswith('example')), None)
            marks[nxt] = (mm.group(1), mm.group(2))
    f4, f5 = [], []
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
        a1, a0 = lapsym_apps(stated), lapsym_apps(FIXED_STMT[src_lab])
        if a1 != a0:
            f5.append('%s (from [%s]): %s vs %s' % (label, src_lab, a1, a0))
    print('(f) control file %s (whole text): stage references >= 15: %s; (f2) %s; (f3) words of (b0): %s; examples: %d, '
          'marked: %d, unmarked lines: %s; (f4) mutated stage-index sequences: %s; (f5) mutated lapSymbols sequences: %s'
          % (os.path.basename(neg), hi, bad, hits, len(exs), len([k for k in exs if k in marks]), unmarked, f4, f5))
    if hi or bad or hits or f4 or f5 or unmarked:
        problems.append('(f) the control file %s: %s %s %s %s %s %s' % (os.path.basename(neg), hi, bad, hits, f4, f5, unmarked))
print('files opened:')
for p in opened:
    print('  ' + p)
for p in problems:
    print('PROBLEM', p)
print('SCOPE SCAN', 'PASS' if not problems else 'FAIL (%d)' % len(problems))
sys.exit(0 if not problems else 1)
