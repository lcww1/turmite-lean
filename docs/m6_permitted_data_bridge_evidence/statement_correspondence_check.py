"""Statement correspondence check of the m6-permitted-data-bridge milestone (reads files only and writes nothing; when
the root is the repository it also runs two read-only `git -C <repository>` queries for check (k)). It SUPPLEMENTS,
and does not replace, the reading of the statements and proofs recorded in docs/m6_permitted_data_bridge_report.md.
Layers: (i) the conformance file and its Lean output (the seventeen statement texts [S1]-[S17] extracted by script
from section 9 of the brief, each elaborated with `#check` and closed by `example : <text> := <name>`); (ii) the
printed statements of docs/m6_permitted_data_bridge_evidence/theorem_statements.txt and the module sources, checked
against (i), against the extracted texts (brief_statements.txt) and structurally, for the commission's audit points:
(a) printed = layer (i) = source; (b) complete record equality and unchanged timestamps; (c) original restricted
oracle domains; (d) full-function agreement; (e) no oddness in the bridge; (f) independent indices; (g) both
directions of the common-package equivalence; (h) the existential half-edge; (i) both directions of COR-DET and its
negation; (j) nothing established; (k) existing propositions unchanged; (l) witnesses only in proofs; (m) scope
sentences; (n) hygiene and the append-only prefix of the return-separation report. Every verdict is collected in one
flag and the script ends with sys.exit(0 if ok else 1). Environment: CORRESPONDENCE_ROOT (default: the repository);
CORRESPONDENCE_STATEMENTS (default: <root>/docs/m6_permitted_data_bridge_evidence/theorem_statements.txt) and
CORRESPONDENCE_BRIDGE_SOURCE (default: <root>/TurmiteLean/Parity/ReturnDataBridge.lean) - the negative controls point
them at mutated scratch copies; CORRESPONDENCE_REPORT (default: <root>/docs/m6_permitted_data_bridge_report.md) lets a
run read the finished report text from scratch before its one placement; CORRESPONDENCE_DRYRUN=1 marks a missing
report as pending (dry runs only)."""
import os, re, sys, hashlib, subprocess
from pathlib import Path
REPO = '/Users/liamwelsh/Claude/turmite-lean'
BASE = 'f0324f70adc8c40aeaea37fc78bef7faf9d6d229'
BRIEF_SHA = 'b9309ecade2b7973b5603e5591496ec3f2b9961f53e763542102c878fc8594b8'
root = Path(os.environ.get('CORRESPONDENCE_ROOT', REPO))
ev = root/'docs/m6_permitted_data_bridge_evidence'
prior = root/'docs/m6_return_separation_evidence'
stmts_path = Path(os.environ.get('CORRESPONDENCE_STATEMENTS', str(ev/'theorem_statements.txt')))
bridge_path = Path(os.environ.get('CORRESPONDENCE_BRIDGE_SOURCE', str(root/'TurmiteLean/Parity/ReturnDataBridge.lean')))
dryrun = os.environ.get('CORRESPONDENCE_DRYRUN') == '1'
ok = True; npass = 0; nfail = 0
def check(label, cond):
    global ok, npass, nfail
    print(f'{"PASS" if cond else "FAIL"}  {label}')
    if cond: npass += 1
    else: nfail += 1
    ok &= bool(cond)
def blocks(path):
    out = {}; cur = None
    for line in Path(path).read_text(encoding='utf-8').splitlines():
        m = re.match(r'^@?TurmiteLean\.Parity\.(\S+) :', line)
        if m and not line.startswith(' '):
            cur = m.group(1); assert cur not in out, cur; out[cur] = [line]
        else:
            assert cur is not None and line.startswith(' '), ('unparsed', line[:80]); out[cur].append(line)
    return {k: '\n'.join(v) for k, v in out.items()}
def norm(s):
    s = re.sub(r'\s+', ' ', s).strip()
    return s.replace('( ', '(').replace(' )', ')')
def short(s):
    return norm(s).replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
def body(block):
    return short(re.sub(r'^@?TurmiteLean\.Parity\.\S+ :', '', block, count=1))
def top_split(s, sep):
    parts, depth, cur, i = [], 0, '', 0
    while i < len(s):
        c = s[i]
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        if depth == 0 and s.startswith(sep, i):
            parts.append(cur); cur = ''; i += len(sep); continue
        cur += c; i += 1
    parts.append(cur)
    return [p.strip() for p in parts]
def strip_outer(p):
    p = p.strip()
    if p.startswith('(') and p.endswith(')'):
        depth = 0
        for i, c in enumerate(p):
            if c == '(': depth += 1
            elif c == ')': depth -= 1
            if depth == 0 and i < len(p) - 1: return p
        return p[1:-1].strip()
    return p
def forall_split(s):
    if not s.startswith('∀ '): return None, s
    depth = 0
    for i, c in enumerate(s):
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == ',' and depth == 0: return s[2:i].strip(), s[i + 1:].strip()
    return None, s
def exists_split(s):
    m = re.match(r'^∃ ([^,]+), (.*)$', s)
    return (m.group(1).split(), m.group(2)) if m else (None, s)
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
def flat(s): return re.sub(r'\s+', ' ', s).lower()
# ---------- inputs
bs = (ev/'brief_statements.txt').read_text(encoding='utf-8')
BT = {m.group(1): (m.group(2), m.group(3)) for m in re.finditer(r'^\[((?:D|S)\d+)\] (\S+)\n(.*?)\n\n', bs, flags=re.M | re.S)}
LABS = ['S%d' % k for k in range(1, 18)]
check('brief_statements.txt holds [D1], [D2], [S1]-[S17] and names the brief sha256',
      sorted(BT) == sorted(['D1', 'D2'] + LABS) and BRIEF_SHA in bs)
briefp = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/brief_bridge.md')
if briefp.exists() and hashlib.sha256(briefp.read_bytes()).hexdigest() == BRIEF_SHA:
    sec9 = briefp.read_text(encoding='utf-8'); sec9 = sec9[sec9.index('## 9. The fixed statements'):]
    re_ex = {f[0]: (f[1], f[2]) for f in re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n```lean\n(.*?)\n```', sec9, flags=re.S)}
    check('brief_statements.txt equals a fresh extraction from the brief (present in scratch, sha256 checked)', re_ex == BT)
else:
    print('INFO  the brief is not readable at its scratch path; brief_statements.txt is taken as recorded')
NAME = {lab: BT[lab][0] for lab in LABS}
STX = {lab: BT[lab][1][1:-len(' : Prop)')] for lab in LABS}
N = blocks(stmts_path); P = blocks(prior/'theorem_statements.txt')
MODS = ['ReturnDataBridge', 'ReturnDataInjectivity', 'ReturnDataRecovery']
srcm = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in MODS}
srcm['ReturnDataBridge'] = bridge_path.read_text(encoding='utf-8')
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
decl = {m: [(g.group(1), g.group(2)) for l in srcm[m].split('\n') for g in [gen.match(l)] if g] for m in MODS}
newn = [n for m in MODS for _, n in decl[m]]
check(f'every new declaration is printed ({len(newn)} declarations)', newn and all(n in N for n in newn))
st = {n: body(N[n]) for n in newn if n in N}
def source_of(name):
    """(module, the source text of a declaration from its keyword line to the next blank line)"""
    for m in MODS:
        mm = re.search(r'(?ms)^(?:theorem|def) ' + re.escape(name) + r'\b.*?(?=\n\n|\nend TurmiteLean\.Parity)', srcm[m])
        if mm: return m, mm.group(0)
    return None, ''
# ---------- layer (i)
src_i = (ev/'statement_conformance.lean.txt').read_text(encoding='utf-8')
out_i = (ev/'statement_conformance_output.txt').read_text(encoding='utf-8')
lines_i = src_i.split('\n')
check('(i) the conformance source imports exactly TurmiteLean.Parity.All',
      [l for l in lines_i if l.startswith('import ')] == ['import TurmiteLean.Parity.All'])
opens = [l for l in lines_i if l.startswith('open ')]
check(f'(i) every open line is `open TurmiteLean TurmiteLean.Parity in` ({len(opens)} lines)',
      len(opens) == 34 and all(l == 'open TurmiteLean TurmiteLean.Parity in' for l in opens))
checks_i = re.findall(r'(?ms)^#check (\(.*?: Prop\))$', src_i)
examples_i = re.findall(r'(?ms)^example : (.*?) := (\w+)$', src_i)
check('(i) seventeen #check lines and seventeen examples closed by the bare theorem names, in the order [S1]-[S17]',
      len(checks_i) == 17 and [e[1] for e in examples_i] == [NAME[k] for k in LABS])
check('(i) the seventeen #check texts are the extracted blocks of section 9, byte for byte', checks_i == [BT[k][1] for k in LABS])
check('(i) the seventeen example statements are the blocks without the outer parentheses and ` : Prop`',
      [e[0] for e in examples_i] == [STX[k] for k in LABS])
check('(i) the conformance output carries no error and no warning', not re.search(r'error|warning', out_i, re.I))
outs = []; cur = None
for line in out_i.split('\n'):
    if not line.strip(): continue
    if not line.startswith(' '):
        cur = [line]; outs.append(cur)
    else:
        cur.append(line)
outs = ['\n'.join(o) for o in outs]
check(f'(i) the conformance output has exactly seventeen printed types, each ending in `: Prop` ({len(outs)})',
      len(outs) == 17 and all(o.rstrip().endswith(': Prop') for o in outs))
printed_i = {k: short(re.sub(r'\s*: Prop\s*$', '', outs[i])) for i, k in enumerate(LABS)} if len(outs) == 17 else {}
# ---------- (a) printed = layer (i) = source text
for k in LABS:
    n = NAME[k]
    check(f'(a) [{k}] {n}: printed statement = printed type of its #check in layer (i)', n in st and printed_i.get(k) == st[n])
def stmt_of(name):
    m = re.match(r'(?s)theorem ' + re.escape(name) + r' :(.*?) :=', source_of(name)[1])
    return m.group(1) if m else None
bad_src = [k for k in LABS if stmt_of(NAME[k]) is None or norm(stmt_of(NAME[k])) != norm(STX[k])]
check(f'(a) every theorem of the modules is stated with exactly the section-9 text (whitespace-normalised; mismatches {bad_src})', not bad_src)
# ---------- (b) complete record equality and unchanged timestamps
_, d1src = source_of('BlankReturnDataEq')
check('(b) [D1] source in ReturnDataBridge.lean = the section-9 text (whitespace-normalised)', norm(d1src) == norm(BT['D1'][1]))
d1body = d1src.split(':=', 1)[1] if ':=' in d1src else ''
conj = top_split(norm(d1body), ' ∧ ')
check(f'(b) [D1] is the conjunction of exactly three equalities [{len(conj)}]', len(conj) == 3)
REC3 = 'stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) = stageRecord (lapIter j blank) (visitedIter j blank emptyVisited)'
check('(b) [D1] conjuncts: visited sets i = j; rotors j = i; COMPLETE records i = j',
      conj == ['visitedIter i blank emptyVisited = visitedIter j blank emptyVisited',
               '(∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x))', REC3])
check('(b) [D1] has no `.erase` and no field projection of a record',
      not re.search(r'\.erase|\.(arcs0|arcsAtt|arcs1|arcsFos|c0|c1|F0|F1|N|π|Material)\b', d1src))
s1 = st.get('blankReturnDataEq_iff', '')
b1, rest1 = forall_split(s1)
lr = top_split(rest1, ' ↔ ')
check('(b) printed [S1] shows the same three equalities',
      b1 == '(i j : Nat)' and len(lr) == 2 and lr[0] == 'BlankReturnDataEq i j' and top_split(lr[1], ' ∧ ') ==
      ['visitedIter i blank emptyVisited = visitedIter j blank emptyVisited',
       '(∀ (x : Cell), rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x))', REC3])
KP = (prior/'kernel_axiom_audit.txt').read_text(encoding='utf-8').splitlines()
KN = (ev/'kernel_axiom_audit.txt').read_text(encoding='utf-8').splitlines()
def recline(K, n):
    hits = [l for l in K if l.startswith(f"'TurmiteLean.Parity.{n}' ")]
    return hits[0] if len(hits) == 1 else None
def same(n):
    return n in P and P[n] == N.get(n) and recline(KP, n) is not None and recline(KP, n) == recline(KN, n)
RECN = ['StoredArcState', 'stageRecord', 'observeArcs', 'observeArcs_eq_stageRecord', 'RealisesArcs', 'StoredArcState.erase',
        'StoredArcState.Material']
bad = [n for n in RECN if not same(n)]
check(f'(b) printed statements and kernel records of the record layer identical to the prior evidence (changed/missing: {bad})', not bad)
# ---------- (c) original restricted oracle domains
OT = {'o': '{c : Cell // ¬ R.Material c} → Rotor', 'ov': '{u : Cell // ¬ R.erase.NDom u} → Bool'}
bad_src_dom, groups_src = [], {}
for k in LABS:
    for names, typ in re.findall(r'\(((?:ov|o)[₁₂]?(?: (?:ov|o)[₁₂]?)*) : ([^()]*)\)', BT[k][1]):
        kinds = {('ov' if x.startswith('ov') else 'o') for x in names.split()}
        groups_src.setdefault(k, []).append(names)
        if len(kinds) != 1 or typ != OT[kinds.pop()]: bad_src_dom.append((k, names, typ))
check(f'(c) source blocks: every oracle binder carries its original domain explicitly (groups {groups_src}; bad {bad_src_dom})',
      not bad_src_dom and sorted(groups_src) == sorted(['S4', 'S5', 'S6', 'S7', 'S10']) and all(len(v) == 2 for v in groups_src.values()))
PT = {'o': '{ c // ¬R.Material c } → Rotor', 'ov': '{ u // ¬R.erase.NDom u } → Bool'}
bad_pr, univ = [], []
for n, s in st.items():
    for names, typ in re.findall(r'\(((?:ov|o)[₁₂]?(?: (?:ov|o)[₁₂]?)*) : ([^()]*)\)', s):
        kinds = {('ov' if x.startswith('ov') else 'o') for x in names.split()}
        univ.append((n, names))
        if len(kinds) != 1 or typ != PT[kinds.pop()]: bad_pr.append((n, names, typ))
check(f'(c) printed: every universally bound oracle has the original domain type ({univ}; bad {bad_pr})',
      not bad_pr and sorted(univ) == sorted([('blankReturnDataEq_of_package', 'o₁ o₂'), ('blankReturnDataEq_of_package', 'ov₁ ov₂')]))
bad_ex, exl = [], []
for n, s in st.items():
    for m in re.finditer(r'∃ ([^,]+),', s):
        bound = m.group(1).split()
        for x in bound:
            if re.fullmatch(r'o[₁₂]?', x):
                exl.append((n, x))
                if 'R' not in bound or not re.search(r'RotorOracleCorrect blank blank_blockAligned \w+ R ' + x + r'(?![\w₁₂])', s): bad_ex.append((n, x))
            elif re.fullmatch(r'ov[₁₂]?', x):
                exl.append((n, x))
                if 'R' not in bound or not re.search(r'VisOracleCorrect blank blank_blockAligned \w+ R\.erase ' + x + r'(?![\w₁₂])', s): bad_ex.append((n, x))
check(f'(c) printed: every existentially bound oracle is the last argument of RotorOracleCorrect … R _ / VisOracleCorrect … R.erase _ with the same bound R ({len(exl)} oracles; bad {bad_ex})',
      not bad_ex and len(exl) == 10)
bad_cell = [n for n, s in st.items() if re.search(r': Cell → (Rotor|Bool)\)', s)]
check(f'(c) no binder of type `Cell → Rotor` or `Cell → Bool` in a new printed statement (offenders {bad_cell})', not bad_cell)
# ---------- (d) full-function agreement
s4 = st.get('blankReturnDataEq_of_package', '')
b4, rest4 = forall_split(s4)
p4 = top_split(rest4, ' → ')
ANT4 = ['RealisesArcs R blank i', 'RotorOracleCorrect blank blank_blockAligned i R o₁', 'VisOracleCorrect blank blank_blockAligned i R.erase ov₁',
        'RealisesArcs R blank j', 'RotorOracleCorrect blank blank_blockAligned j R o₂', 'VisOracleCorrect blank blank_blockAligned j R.erase ov₂',
        '(∀ (c : { c // ¬R.Material c }), o₁ c = o₂ c)', '(∀ (u : { u // ¬R.erase.NDom u }), ov₁ u = ov₂ u)']
check(f'(d) printed [S4]: exactly the eight antecedents, the last two the full-function agreements, and the conclusion BlankReturnDataEq i j [{len(p4) - 1}]',
      p4[:-1] == ANT4 and p4[-1] == 'BlankReturnDataEq i j')
s7 = st.get('blankReturnDataEq_iff_agreeingPackages', '')
b7, rest7 = forall_split(s7)
lr7 = top_split(rest7, ' ↔ ')
ex7, body7 = exists_split(lr7[1]) if len(lr7) == 2 else (None, '')
c7 = [strip_outer(c) for c in top_split(body7, ' ∧ ')]
check('(d) printed [S7]: the two full-function agreements are conjuncts',
      c7[-2:] == ['∀ (c : { c // ¬R.Material c }), o₁ c = o₂ c', '∀ (u : { u // ¬R.erase.NDom u }), ov₁ u = ov₂ u'] and len(c7) == 8)
bridge_names = [n for _, n in decl['ReturnDataBridge']]
bad_q = [n for n in bridge_names if re.search(r'Query|AgreesWith|transcript|observation|exploration|fuel', st.get(n, ''), re.I)]
check(f'(d) no printed statement of the bridge module mentions Query, AgreesWith, transcript, observation, exploration or fuel (offenders {bad_q})',
      not bad_q)
# ---------- (e) no oddness in the bridge
bad_odd = [n for n in bridge_names if '% 2' in st.get(n, '')] + (['[D1] source'] if '% 2' in d1src else [])
check(f'(e) no printed statement of ReturnDataBridge.lean and no line of [D1] contains `% 2` (offenders {bad_odd})', not bad_odd)
# ---------- (f) independent indices
ORD = ['i = j', 'i ≤ j', 'i < j', 'j < i', 'i ≠ j']
bad_f = []
for k in ['S4', 'S5', 'S6', 'S7']:
    s = st.get(NAME[k], ''); b, _ = forall_split(s)
    if not b or not b.startswith('(i j : Nat)') or any(o in s for o in ORD): bad_f.append(k)
check(f'(f) [S4]-[S7] quantify (i j : Nat) and contain none of {ORD} (offenders {bad_f})', not bad_f)
_, d2src = source_of('OddBlankReturnDataInjective')
check('(f) [D2] source in ReturnDataInjectivity.lean = the section-9 text (whitespace-normalised)', norm(d2src) == norm(BT['D2'][1]))
d2b, d2rest = forall_split(norm(d2src.split(':=', 1)[1]) if ':=' in d2src else '')
check(f'(f) [D2]: binders (i j : Nat), antecedents i % 2 = 1, j % 2 = 1, BlankReturnDataEq i j, conclusion i = j [{d2b}; {d2rest}]',
      d2b == '(i j : Nat)' and top_split(d2rest, ' → ') == ['i % 2 = 1', 'j % 2 = 1', 'BlankReturnDataEq i j', 'i = j'])
check('(f) [D2] contains neither historyParity nor DeterminedByData', not re.search(r'historyParity|DeterminedByData', d2src))
check('(f) printed [S8] unfolds [D2] to exactly that statement',
      st.get('oddBlankReturnDataInjective_iff') == 'OddBlankReturnDataInjective ↔ ∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → i = j')
check('(f) printed types of the two definitions: BlankReturnDataEq : Nat → Nat → Prop, OddBlankReturnDataInjective : Prop',
      st.get('BlankReturnDataEq') == 'Nat → Nat → Prop' and st.get('OddBlankReturnDataInjective') == 'Prop')
# ---------- (g) both directions of the common-package equivalence
def iff_parts(n):
    b, r = forall_split(st.get(n, '')); return b, top_split(r, ' ↔ ')
b6, lr6 = iff_parts('blankReturnDataEq_iff_commonPackage')
check('(g) printed [S6] is ∀ (i j : Nat), BlankReturnDataEq i j ↔ ∃ R o ov, …',
      b6 == '(i j : Nat)' and len(lr6) == 2 and lr6[0] == 'BlankReturnDataEq i j' and lr6[1].startswith('∃ R o ov, '))
check('(g) printed [S7] is ∀ (i j : Nat), BlankReturnDataEq i j ↔ ∃ R o₁ o₂ ov₁ ov₂, …',
      b7 == '(i j : Nat)' and len(lr7) == 2 and lr7[0] == 'BlankReturnDataEq i j' and lr7[1].startswith('∃ R o₁ o₂ ov₁ ov₂, '))
s5 = st.get('commonPackage_of_blankReturnDataEq', '')
b5, r5 = forall_split(s5); p5 = top_split(r5, ' → ')
check('(g) [S4] and [S5] are printed: [S5] is ∀ (i j : Nat), BlankReturnDataEq i j → ∃ R o ov, … (six conjuncts)',
      bool(s4) and b5 == '(i j : Nat)' and len(p5) == 2 and p5[0] == 'BlankReturnDataEq i j' and p5[1].startswith('∃ R o ov, ')
      and len(top_split(exists_split(p5[1])[1], ' ∧ ')) == 6)
# ---------- (h) the existential half-edge
LBL = 'historyParity blank blank_blockAligned i e ≠ historyParity blank blank_blockAligned j e'
s9 = st.get('collision_label_witness', ''); b9, r9 = forall_split(s9); p9 = top_split(r9, ' → ')
check(f'(h) printed [S9] concludes ∃ e, {LBL}', p9 == ['i < j', 'BlankReturnDataEq i j', '∃ e, ' + LBL] and b9 == '(i j : Nat)')
s10 = st.get('collision_package_witness', ''); b10, r10 = forall_split(s10); p10 = top_split(r10, ' → ')
ex10, body10 = exists_split(p10[-1]) if p10 else (None, '')
check('(h) printed [S10] concludes ∃ R o ov e, … ∧ ' + LBL,
      b10 == '(i j : Nat)' and p10[:-1] == ['i < j', 'BlankReturnDataEq i j'] and ex10 == ['R', 'o', 'ov', 'e']
      and top_split(body10, ' ∧ ')[-1] == LBL and len(top_split(body10, ' ∧ ')) == 7)
bad_all_e = [n for n, s in st.items() if re.search(r'∀ \(e : LatticeHalfEdge\)|∀ e,', s)]
check(f'(h) no new printed statement contains a universal half-edge binder (offenders {bad_all_e})', not bad_all_e)
_, p15src = source_of('not_determinedByData_of_collision')
mo = re.search(r'obtain ⟨(\w+), (\w+)⟩ := (collision_label_witness|returns_label_separation)\b', p15src)
mi = re.search(r'intro i j hij hi hj h (\w+)\n', p15src)
E = mo.group(1) if mo else None
H = mi.group(1) if mi else None
ma = re.search(r'\b' + re.escape(H or '§') + r' (\S+) (\S+) (\S+) (\S+) (\S+) (\S+) (\S+) (\S+) ', p15src) if H else None
binders_E = re.findall(r'⟨[^⟩]*\b' + re.escape(E) + r'\b[^⟩]*⟩', p15src) if E else []
intro_E = re.search(r'intro[^\n]*\b' + re.escape(E) + r'\b', p15src) if E else None
check(f'(h) the proof of [S15] obtains the half-edge from collision_label_witness/returns_label_separation ({mo.group(3) if mo else None}) and '
      f'passes THAT half-edge to the DeterminedByData hypothesis {H} (argument: {ma.group(8) if ma else None}; pattern binders of it: '
      f'{binders_E}; bound by intro: {bool(intro_E)})',
      bool(mo and H and ma and E and ma.group(8) == E and ma.group(1) == 'i' and ma.group(2) == 'j' and len(binders_E) == 1 and not intro_E))
# ---------- (i) both directions of COR-DET and its negation
check('(i) printed [S13] is DeterminedByData ↔ OddBlankReturnDataInjective',
      st.get('determinedByData_iff_oddBlankReturnDataInjective') == 'DeterminedByData ↔ OddBlankReturnDataInjective')
check('(i) printed [S11] is OddBlankReturnDataInjective → DeterminedByData and [S12] is DeterminedByData → OddBlankReturnDataInjective',
      st.get('determinedByData_of_oddBlankReturnDataInjective') == 'OddBlankReturnDataInjective → DeterminedByData'
      and st.get('oddBlankReturnDataInjective_of_determinedByData') == 'DeterminedByData → OddBlankReturnDataInjective')
check('(i) printed [S14] is ¬DeterminedByData ↔ ∃ i j, i < j ∧ i % 2 = 1 ∧ j % 2 = 1 ∧ BlankReturnDataEq i j',
      st.get('not_determinedByData_iff_collision') == '¬DeterminedByData ↔ ∃ i j, i < j ∧ i % 2 = 1 ∧ j % 2 = 1 ∧ BlankReturnDataEq i j')
check('(i) printed [S15] is ∀ (i j : Nat), i < j → i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → ¬DeterminedByData',
      st.get('not_determinedByData_of_collision') == '∀ (i j : Nat), i < j → i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → ¬DeterminedByData')
check('(i) printed [S16] and [S17]: DeterminedByFiniteObservations / C2EventualRecovery ↔ OddBlankReturnDataInjective',
      st.get('determinedByFiniteObservations_iff_oddBlankReturnDataInjective') == 'DeterminedByFiniteObservations ↔ OddBlankReturnDataInjective'
      and st.get('c2EventualRecovery_iff_oddBlankReturnDataInjective') == 'C2EventualRecovery ↔ OddBlankReturnDataInjective')
# ---------- (j) nothing established
BAD = {'OddBlankReturnDataInjective', '¬OddBlankReturnDataInjective', 'DeterminedByData', '¬DeterminedByData', 'C2EventualRecovery',
       '¬C2EventualRecovery', 'DeterminedByFiniteObservations', '¬DeterminedByFiniteObservations'}
bad_j = [n for n, s in st.items() if (s in BAD and n != 'OddBlankReturnDataInjective') or s.startswith('∃ i j, i < j')]
bad_j += [n for n, s in st.items() if n == 'OddBlankReturnDataInjective' and s != 'Prop']
check(f'(j) no new printed statement is (or concludes without hypotheses) injectivity, determination, recovery, their negations or ∃ i j, i < j ∧ … (offenders {bad_j})',
      not bad_j)
# ---------- (k) existing propositions unchanged
KEEP = ['DeterminedByData', 'DeterminedByFiniteObservations', 'C2EventualRecovery', 'determination_equiv',
        'determinedByData_iff_c2EventualRecovery', 'determinedByFiniteObservations_iff_c2EventualRecovery', 'c2EventualRecovery_iff',
        'returns_label_separation', 'blank_returns_classification', 'RotorOracleCorrect', 'VisOracleCorrect', 'visitedLookup_correct_arcs',
        'visitedLookup_ext', 'rotorLookup_ext_returns', 'RealisesArcs.eq_observeArcs', 'realisesArcs_iff_eq', 'observeArcs_realises',
        'actualRotorOracle', 'actualRotorOracle_correct', 'actualRotorOracle_eq_lapIter', 'actualVisOracle', 'actualVisOracle_correct',
        'visOracleCorrect_of_visited_eq', 'W_returnTime_symbols', 'W_returnTime_visited', 'historyParity', 'c2Recover',
        'blank', 'blank_blockAligned', 'visitedIter', 'lapIter', 'rotorOf', 'emptyVisited', 'returnTime', 'W', 'visitedLookup']
bad_k = [n for n in KEEP if not same(n)]
check(f'(k) the {len(KEEP)} reviewed names keep their printed statements and kernel records (changed or missing: {bad_k})', not bad_k)
if (root/'.git').exists():
    d = subprocess.run(['git', '-C', str(root), 'diff', '--name-only', BASE, '--', 'TurmiteLean'], capture_output=True, text=True)
    s = subprocess.run(['git', '-C', str(root), 'status', '--porcelain', '--untracked-files=all', '--', 'TurmiteLean'], capture_output=True, text=True)
    allowed = {'TurmiteLean/Parity/All.lean'} | {f'TurmiteLean/Parity/{m}.lean' for m in MODS}
    dn = set(d.stdout.split()); sn = {l[3:] for l in s.stdout.splitlines() if l.strip()}
    check(f'(k) git -C <repository> diff {BASE[:8]} and status over TurmiteLean list only All.lean and the new modules (diff {sorted(dn)}; status {sorted(sn)})',
          d.returncode == 0 and s.returncode == 0 and 'TurmiteLean/Parity/All.lean' in dn and dn <= allowed and sn <= allowed)
else:
    print('INFO  (k) git checks skipped: the root is not the repository (scratch dry run)')
# ---------- (l) witnesses only in proofs; no other definitions
bad_l = [n for n, s in st.items() if re.search(r'actualRotorOracle|actualVisOracle', s)]
defs = [(m, n) for m in MODS for k, n in decl[m] if k != 'theorem']
check(f'(l) the actual oracles occur in no new printed statement (offenders {bad_l})', not bad_l)
check(f'(l) the new modules declare no def other than [D1] and [D2] and no instance ({defs})',
      defs == [('ReturnDataBridge', 'BlankReturnDataEq'), ('ReturnDataInjectivity', 'OddBlankReturnDataInjective')])
check('(l) no def body mentions the actual oracles, and no module mentions Decidable',
      not re.search(r'actualRotorOracle|actualVisOracle', d1src + d2src) and not any('Decidable' in t for t in srcm.values()))
# ---------- (m) scope sentences
need = ['These are equivalences of properties', 'Neither injectivity nor determination is established',
        'No algorithm for recovering the return index is constructed', 'no M6/M7 residual input is eliminated',
        'no collision is constructed', 'The bridge itself requires no oddness', 'The relation is semantic, not an operational equality test',
        'witnesses inside these semantic proofs, not implementations from stored data', 'nothing is evaluated',
        'duration bounds and convex-corner avoidance are not formalised', 'U1 is unresolved', 'The C2 and replay budgets are unchanged']
hdr = flat(' '.join(srcm.values()))
miss_hdr = [p for p in need if flat(p) not in hdr]
check(f'(m) the scope sentences are present in the module headers (missing: {miss_hdr})', not miss_hdr)
rep = Path(os.environ.get('CORRESPONDENCE_REPORT', str(root/'docs/m6_permitted_data_bridge_report.md')))
if rep.exists():
    rt = flat(rep.read_text(encoding='utf-8'))
    miss_rep = [p for p in need if flat(p) not in rt]
    check(f'(m) the scope sentences are present in the report (missing: {miss_rep})', not miss_rep)
elif dryrun:
    print('PENDING  (m) the scope sentences in the report: the report is not written yet (dry run)')
else:
    check('(m) the report docs/m6_permitted_data_bridge_report.md exists', False)
# ---------- (n) hygiene, imports, counts, the append-only prefix
exp_imports = {'ReturnDataBridge': ['import TurmiteLean.Parity.SemanticState', 'import TurmiteLean.Parity.StageRecord'],
               'ReturnDataInjectivity': ['import TurmiteLean.Parity.ReturnDataBridge', 'import TurmiteLean.Parity.ReturnSeparation',
                                         'import TurmiteLean.Parity.DeterminationEquivalence'],
               'ReturnDataRecovery': ['import TurmiteLean.Parity.ReturnDataInjectivity', 'import TurmiteLean.Parity.C2RecoveryEquivalence']}
exp_counts = {'ReturnDataBridge': (1, 7), 'ReturnDataInjectivity': (1, 8), 'ReturnDataRecovery': (0, 2)}
for m in MODS:
    imps = [l for l in srcm[m].split('\n') if l.startswith('import ')]
    kinds = [k for k, _ in decl[m]]
    cnt = (kinds.count('def'), kinds.count('theorem'))
    print(f'     {m}: imports {imps}; declarations {len(kinds)} (def {cnt[0]}, theorem {cnt[1]})')
    check(f'(n) {m}: imports and declaration counts as recorded', imps == exp_imports[m] and cnt == exp_counts[m] and len(kinds) == sum(cnt))
    check(f'(n) {m}: no #eval, #reduce, example, decide or placeholder',
          not re.search(r'#eval|#reduce|^example\b|\bdecide\b|\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', srcm[m], re.M))
rs = (root/'docs/m6_return_separation_report.md').read_bytes()
check('(n) the return-separation report keeps its 26,144-byte prefix (sha256 43fd34ee…b8ac, the baseline blob) and only grew',
      len(rs) > 26144 and hashlib.sha256(rs[:26144]).hexdigest() == '43fd34ee67a7235b3b43ad49c41b54b88bbd51d7cdc094b09c65b00679f5b8ac')
rv = (root/'docs/m6_permitted_data_bridge_instruction_verbatim.md').read_bytes()
check('(n) the verbatim record ends with the 112-line commission (sha256 786a61f1…b5dd)',
      hashlib.sha256(b''.join(rv.splitlines(keepends=True)[-112:])).hexdigest() == '786a61f127c8201ff37ac38cc7b03f2eb967ac91f830328fa5407238081db5dd')
print(f'passed: {npass}; failed: {nfail}')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
