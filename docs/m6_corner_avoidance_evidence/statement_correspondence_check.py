"""Statement correspondence check of the m6-corner-avoidance milestone. It SUPPLEMENTS, and does not replace, the
reading of the statements and proofs recorded in docs/m6_corner_avoidance_report.md. It reads files only and writes
nothing; when the root is the repository it also runs read-only `git -C <repository>` queries against the FIXED
baseline commit 156d65b6 (`ls-tree` and `show` of baseline blobs), whose answers do not depend on the working state.
Every printed line is state-independent: counts, fixed labels and PASS/FAIL, never a live `git status`/`git diff`
listing, so the output is identical before and after the milestone's commit.
Layers: (i) the conformance file and its Lean output (the twenty-eight statement texts [S1]-[S28] extracted by script
from section 9 of the brief, each elaborated with `#check` and closed by `example : <text> := <name>`), and the
Lean-level negative controls' output; (ii) the printed statements of
docs/m6_corner_avoidance_evidence/theorem_statements.txt and the module sources, checked against (i), against the
extracted texts (brief_statements.txt) and structurally, for the commission's audit points: (a) printed = layer (i) =
source; (b) all four adjacent-neighbour pairs; (c) prescribed-cell rather than existential-cell coverage;
(d) visitedness versus pending arrival; (e) both interval endpoints; (f) the explicit use of blankness; (g) natural
counts versus counts modulo four; (h) no unnecessary oddness or record hypotheses; (i) corner avoidance versus
collision exclusion; (j) existing propositions unchanged; (k) nothing operational; (l) scope sentences; (m) hygiene and
the append-only prefix of the permitted-data-bridge report. Every verdict is collected in one flag and the script
ends with sys.exit(0 if ok else 1). Environment: CORRESPONDENCE_ROOT (default: the repository);
CORRESPONDENCE_STATEMENTS (default: <root>/docs/m6_corner_avoidance_evidence/theorem_statements.txt) and
CORRESPONDENCE_CELLS_SOURCE (default: <root>/TurmiteLean/Parity/CornerCells.lean) - the negative controls point them
at mutated scratch copies; CORRESPONDENCE_DRYRUN=1 marks a missing report as pending and accepts a not yet regenerated
scripts/parity/TheoremStatements.lean (dry runs only)."""
import os, re, sys, hashlib, subprocess
from pathlib import Path
REPO = '/Users/liamwelsh/Claude/turmite-lean'
BASE = '156d65b620370f4f127600a42e388c1240b91704'
BRIEF_SHA = 'd796df20b133961e9bcf110a19dee86d1003867c1e2c9891a0501d9e9a95dc4b'
root = Path(os.environ.get('CORRESPONDENCE_ROOT', REPO))
ev = root/'docs/m6_corner_avoidance_evidence'
prior = root/'docs/m6_permitted_data_bridge_evidence'
stmts_path = Path(os.environ.get('CORRESPONDENCE_STATEMENTS', str(ev/'theorem_statements.txt')))
cells_path = Path(os.environ.get('CORRESPONDENCE_CELLS_SOURCE', str(root/'TurmiteLean/Parity/CornerCells.lean')))
dryrun = os.environ.get('CORRESPONDENCE_DRYRUN') == '1'
is_repo = str(root) == REPO and (root/'.git').exists()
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
def telescope(s):
    """the binder groups and hypotheses of a printed statement, in order, and its conclusion: a depth-0 `∀`/`∃`
    inside a part (not at its start) belongs to the conclusion"""
    items = []
    while True:
        s = s.strip()
        if s.startswith('∀ '):
            b, rest = forall_split(s)
            if b is None: break
            items.append(('∀', b)); s = rest; continue
        depth, i, cut = 0, 0, None
        while i < len(s):
            c = s[i]
            if c in '([{': depth += 1
            elif c in ')]}': depth -= 1
            elif depth == 0 and (s.startswith('∀ ', i) or s.startswith('∃ ', i)): break
            elif depth == 0 and s.startswith(' → ', i): cut = i; break
            i += 1
        if cut is None: break
        items.append(('hyp', s[:cut].strip())); s = s[cut + 3:]
    return items, s.strip()
def hyps(s):
    return [x for k, x in telescope(s)[0] if k == 'hyp']
def concl(s):
    return telescope(s)[1]
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
def flat(s): return re.sub(r'\s+', ' ', s).lower()
# ---------- inputs
bs = (ev/'brief_statements.txt').read_text(encoding='utf-8')
BT = {m.group(1): (m.group(2), m.group(3)) for m in re.finditer(r'^\[((?:D|S)\d+)\] (\S+)\n(.*?)\n\n', bs, flags=re.M | re.S)}
LABS = ['S%d' % k for k in range(1, 29)]
check('brief_statements.txt holds [D1], [S1]-[S28] and names the brief sha256',
      sorted(BT) == sorted(['D1'] + LABS) and BRIEF_SHA in bs)
briefp = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/brief_corner.md')
if briefp.exists() and hashlib.sha256(briefp.read_bytes()).hexdigest() == BRIEF_SHA:
    sec9 = briefp.read_text(encoding='utf-8'); sec9 = sec9[sec9.index('## 9. The fixed statements'):]
    re_ex = {f[0]: (f[1], f[2]) for f in re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n```lean\n(.*?)\n```', sec9, flags=re.S)}
    check('brief_statements.txt equals a fresh extraction from the brief (present in scratch, sha256 checked)', re_ex == BT)
else:
    print('INFO  the brief is not readable at its scratch path; brief_statements.txt is taken as recorded')
NAME = {lab: BT[lab][0] for lab in LABS}
STX = {lab: BT[lab][1][1:-len(' : Prop)')] for lab in LABS}
N = blocks(stmts_path); P = blocks(prior/'theorem_statements.txt')
MODS = ['CornerCells', 'CornerVisits', 'BlankReturnCorners', 'CornerAvoidance']
srcm = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in MODS}
srcm['CornerCells'] = cells_path.read_text(encoding='utf-8')
codem = {m: strip_comments(t) for m, t in srcm.items()}
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
decl = {m: [(g.group(1), g.group(2)) for l in srcm[m].split('\n') for g in [gen.match(l)] if g] for m in MODS}
newn = [n for m in MODS for _, n in decl[m]]
check(f'every new declaration is printed ({len(newn)} declarations)', len(newn) == 29 and all(n in N for n in newn))
st = {n: body(N[n]) for n in newn if n in N}
def source_of(name):
    """(module, the source text of a declaration from its keyword line to the next blank line)"""
    for m in MODS:
        mm = re.search(r'(?ms)^(?:theorem|def) ' + re.escape(name) + r'\b.*?(?=\n\n|\nend TurmiteLean\.Parity)', codem[m])
        if mm: return m, mm.group(0)
    return None, ''
def proof_of(name):
    s = source_of(name)[1]
    return s.split(':=', 1)[1] if ':=' in s else ''
# ---------- layer (i)
src_i = (ev/'statement_conformance.lean.txt').read_text(encoding='utf-8')
out_i = (ev/'statement_conformance_output.txt').read_text(encoding='utf-8')
lines_i = src_i.split('\n')
check('(i) the conformance source imports exactly TurmiteLean.Parity.All',
      [l for l in lines_i if l.startswith('import ')] == ['import TurmiteLean.Parity.All'])
opens = [l for l in lines_i if l.startswith('open ')]
check(f'(i) every open line is `open TurmiteLean TurmiteLean.Parity in` ({len(opens)} lines)',
      len(opens) == 56 and all(l == 'open TurmiteLean TurmiteLean.Parity in' for l in opens))
checks_i = re.findall(r'(?ms)^#check (\(.*?: Prop\))$', src_i)
examples_i = re.findall(r'(?ms)^example : (.*?) := (\w+)$', src_i)
check('(i) twenty-eight #check lines and twenty-eight examples closed by the bare theorem names, in the order [S1]-[S28]',
      len(checks_i) == 28 and [e[1] for e in examples_i] == [NAME[k] for k in LABS])
check('(i) the twenty-eight #check texts are the extracted blocks of section 9, byte for byte', checks_i == [BT[k][1] for k in LABS])
check('(i) the twenty-eight example statements are the blocks without the outer parentheses and ` : Prop`',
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
check(f'(i) the conformance output has exactly twenty-eight printed types, each ending in `: Prop` ({len(outs)})',
      len(outs) == 28 and all(o.rstrip().endswith(': Prop') for o in outs))
printed_i = {k: short(re.sub(r'\s*: Prop\s*$', '', outs[i])) for i, k in enumerate(LABS)} if len(outs) == 28 else {}
neg_out = (ev/'statement_negative_control_output.txt').read_text(encoding='utf-8')
neg_src = (ev/'statement_negative_control.lean.txt').read_text(encoding='utf-8')
diag = [l for l in neg_out.split('\n') if re.search(r': (error|warning)', l)]
check(f'(i) the Lean-level negative controls: {len(re.findall(r"(?m)^example : ", neg_src))} examples, output exactly seven errors, each `Type mismatch`, no warning ({len(diag)})',
      len(re.findall(r'(?m)^example : ', neg_src)) == 7 and len(diag) == 7 and all(l.endswith('error: Type mismatch') for l in diag))
# ---------- (a) printed = layer (i) = source text
for k in LABS:
    n = NAME[k]
    check(f'(a) [{k}] {n}: printed statement = printed type of its #check in layer (i)', n in st and printed_i.get(k) == st[n])
def stmt_of(name):
    m = re.match(r'(?s)theorem ' + re.escape(name) + r' :(.*?) :=', source_of(name)[1])
    return m.group(1) if m else None
bad_src = [k for k in LABS if stmt_of(NAME[k]) is None or norm(stmt_of(NAME[k])) != norm(STX[k])]
check(f'(a) every theorem of the modules is stated with exactly the section-9 text (whitespace-normalised; mismatches {bad_src})', not bad_src)
# ---------- (b) all four adjacent-neighbour pairs
_, d1src = source_of('IsCornerCell')
check('(b) [D1] source in CornerCells.lean = the section-9 text (whitespace-normalised)', norm(d1src) == norm(BT['D1'][1]))
check('(b) [D1] source contains `s ≠ t ∧ s ≠ t.opposite` (adjacent: distinct and not opposite)', 's ≠ t ∧ s ≠ t.opposite' in d1src)
check('(b) [D1] is printed with type (Cell → Bool) → Cell → Prop', st.get('IsCornerCell') == '(Cell → Bool) → Cell → Prop')
PAIRS = [('north', 'east'), ('east', 'south'), ('south', 'west'), ('west', 'north')]
s2 = st.get('adjacent_sides_iff_pairs', '')
b2, r2 = forall_split(s2); lr2 = top_split(r2, ' ↔ ')
ORD8 = [('north', 'east'), ('east', 'north'), ('east', 'south'), ('south', 'east'), ('south', 'west'), ('west', 'south'),
        ('west', 'north'), ('north', 'west')]
check('(b) printed [S2]: distinct and not opposite ↔ exactly the eight ordered pairs, in order',
      b2 == '(s t : Side)' and len(lr2) == 2 and lr2[0] == 's ≠ t ∧ s ≠ t.opposite'
      and top_split(lr2[1], ' ∨ ') == [f's = Side.{x} ∧ t = Side.{y}' for x, y in ORD8])
s3 = st.get('isCornerCell_iff_pairs', '')
b3, r3 = forall_split(s3); lr3 = top_split(r3, ' ↔ ')
c3 = top_split(lr3[1], ' ∧ ') if len(lr3) == 2 else []
d3 = top_split(strip_outer(c3[1]), ' ∨ ') if len(c3) == 2 else []
check('(b) printed [S3]: D c = true ∧ exactly the four disjuncts north/east, east/south, south/west, west/north',
      b3 == '(D : Cell → Bool) (c : Cell)' and len(lr3) == 2 and lr3[0] == 'IsCornerCell D c' and len(c3) == 2
      and c3[0] == 'D c = true'
      and d3 == [f'D (neighbour c Side.{x}) = false ∧ D (neighbour c Side.{y}) = false' for x, y in PAIRS])
FORCED = {('north', 'east'): ('east', 'north', 'right', 'left'), ('east', 'south'): ('east', 'south', 'left', 'right'),
          ('south', 'west'): ('west', 'south', 'right', 'left'), ('west', 'north'): ('west', 'north', 'left', 'right')}
s5 = st.get('corner_forced_table', '')
t5, c5 = telescope(s5)
comp5 = [strip_outer(x) for x in top_split(c5, ' ∧ ')]
exp5 = []
for (x, y) in PAIRS:
    ho, he, ro, re_ = FORCED[(x, y)]
    exp5.append((['h.opposite ≠ Side.' + x, 'h.opposite ≠ Side.' + y, 'turn r h ≠ Side.' + x, 'turn r h ≠ Side.' + y],
                 f'(h = if odd = true then Side.{ho} else Side.{he}) ∧ r = if odd = true then Rotor.{ro} else Rotor.{re_}'))
got5 = [(hyps(x), concl(x)) for x in comp5]
check('(b) printed [S5]: on the arrival class, four components with the pairs north/east, east/south, south/west, '
      'west/north and the eight forced (heading, rotor) values (odd | even): (east, right | north, left), '
      '(east, left | south, right), (west, right | south, left), (west, left | north, right)',
      t5 == [('∀', '(odd : Bool) (h : Side) (r : Rotor)'), ('hyp', 'entryB odd h.opposite = true')] and got5 == exp5)
s8 = st.get('corner_visit_forced_table', '')
t8, c8 = telescope(s8)
comp8 = [strip_outer(x) for x in top_split(c8, ' ∧ ')]
exp8 = []
for (x, y) in PAIRS:
    ho, he, ro, re_ = FORCED[(x, y)]
    exp8.append(([f'¬neighbour c Side.{x} ∈ walkFootprint σ₀ a b', f'¬neighbour c Side.{y} ∈ walkFootprint σ₀ a b'],
                 f'((W σ₀ n).heading = if oddColour c = true then Side.{ho} else Side.{he}) ∧ '
                 f'rotorOf ((W σ₀ n).symbols c) = if oddColour c = true then Rotor.{ro} else Rotor.{re_}'))
got8 = [(hyps(x), concl(x)) for x in comp8]
T8 = [('∀', '(σ₀ : SymbolField) (a b : Nat)'), ('hyp', '(W σ₀ a).cell = (W σ₀ b).cell'), ('hyp', '(W σ₀ a).heading = (W σ₀ b).heading'),
      ('∀', '(c : Cell) (n : Nat)'), ('hyp', 'a ≤ n'), ('hyp', 'n < b'), ('hyp', '(W σ₀ n).cell = c')]
check('(b) printed [S8]: at a visit n ∈ [a, b) to the prescribed c, four components with the four pairs absent from the '
      'footprint and the same eight forced values at oddColour c', t8 == T8 and got8 == exp8)
rot = [(m, w) for m in MODS for w in re.findall(r'\b(?:rotate|rotation|reflect|symmetry)\b', codem[m])]
check(f'(b) no `rotate`, `rotation`, `reflect` or `symmetry` identifier outside comments in the new modules ({len(rot)})', not rot)
# ---------- (c) prescribed-cell coverage
UNIV = ['S7', 'S8', 'S9', 'S10', 'S11', 'S16', 'S19', 'S20', 'S22', 'S23', 'S25', 'S26', 'S27']
bad_u = [k for k in UNIV if not any(kk == '∀' and re.search(r'(^|\) )\(c : Cell\)', b) for kk, b in telescope(st.get(NAME[k], ''))[0])]
check(f'(c) printed {", ".join(UNIV)} bind the cell universally, `∀ (c : Cell)` (offenders {bad_u})', not bad_u)
bad_e = [k for k in LABS if re.search(r'∃ \(?[cx]\b', st.get(NAME[k], ''))]
check(f'(c) none of the twenty-eight printed statements contains `∃ c` or `∃ x` (offenders {bad_e})', not bad_e)
exn = [(m, w) for m in MODS for w in re.findall(r'extremal_single_visit|extremal_cell_visits|exists_topRight|exists_lexMax', codem[m])]
check(f'(c) the module sources name none of extremal_single_visit, extremal_cell_visits, exists_topRight, exists_lexMax outside comments ({len(exn)})', not exn)
# ---------- (d) visitedness versus pending arrival
check('(d) printed [S14] is ∀ (k : Nat) (x : Cell), visitedIter k blank emptyVisited x = true ↔ x ∈ walkFootprint blank 0 (returnTime blank ⋯ k)',
      st.get('visitedIter_blank_iff_walkFootprint') == '∀ (k : Nat) (x : Cell), visitedIter k blank emptyVisited x = true ↔ x ∈ walkFootprint blank 0 (returnTime blank ⋯ k)')
p14 = proof_of('visitedIter_blank_iff_walkFootprint')
check('(d) the proof of [S14] uses the exact visited-set theorem W_visited_iff (with W_returnTime_visited, mem_walkFootprint)',
      all(re.search(r'\b' + w + r'\b', p14) for w in ['W_visited_iff', 'W_returnTime_visited', 'mem_walkFootprint']))
OTHER = ['W_visited_iff', 'mem_walkFootprint', 'W_returnTime_visited', 'visited_iff_stepped', 'cell_mem_walkFootprint']
p16 = proof_of('blank_corner_footprint'); p19 = proof_of('blank_corner_departureCount')
check('(d) the proof of [S16] takes membership and absence from [S14] (visitedIter_blank_iff_walkFootprint) and from no other source',
      'visitedIter_blank_iff_walkFootprint' in p16 and not any(re.search(r'\b' + w + r'\b', p16) for w in OTHER))
check('(d) the proof of [S19] takes membership and absence from [S16] (blank_corner_footprint) and from no other source',
      'blank_corner_footprint' in p19 and not any(re.search(r'\b' + w + r'\b', p19) for w in OTHER + ['visitedIter_blank_iff_walkFootprint']))
KP = (prior/'kernel_axiom_audit.txt').read_text(encoding='utf-8').splitlines()
KN = (ev/'kernel_axiom_audit.txt').read_text(encoding='utf-8').splitlines()
def recline(K, n):
    hits = [l for l in K if l.startswith(f"'TurmiteLean.Parity.{n}' ")]
    return hits[0] if len(hits) == 1 else None
def same(n):
    return n in P and P[n] == N.get(n) and recline(KP, n) is not None and recline(KP, n) == recline(KN, n)
VIS = ['W_visited_iff', 'walkFootprint', 'mem_walkFootprint', 'departureCount']
check(f'(d) printed statements and kernel records of {", ".join(VIS)} identical to the prior evidence (changed or missing: {[n for n in VIS if not same(n)]})',
      all(same(n) for n in VIS))
# ---------- (e) both interval endpoints
check('(e) printed [S7] and [S8] carry `a ≤ n → n < b`; printed [S9] carries `a ≤ n → n < b` and `a ≤ m → m < b`',
      all('a ≤ n → n < b' in st.get(NAME[k], '') for k in ['S7', 'S8', 'S9']) and 'a ≤ m → m < b' in st.get(NAME['S9'], ''))
END = 'returnTime blank ⋯ i ≤ n → n < returnTime blank ⋯ j'
CNT0 = 'departureCount blank (returnTime blank ⋯ i) (returnTime blank ⋯ j - returnTime blank ⋯ i) c = 0'
check(f'(e) printed [S26] and [S27] carry `{END}` and the count `{CNT0}`',
      all(END in st.get(NAME[k], '') and CNT0 in st.get(NAME[k], '') for k in ['S26', 'S27']))
check('(e) printed [S28] is present: under V_i = V_j and equal rotors, ¬IsCornerCell (visitedIter i blank emptyVisited) (0, 0)',
      concl(st.get(NAME['S28'], '')) == '¬IsCornerCell (visitedIter i blank emptyVisited) (0, 0)')
p7 = proof_of('visit_avoids_absent_side')
check('(e) the proof of [S7] uses pred_mem_walkFootprint_start (the predecessor of the closing arrival), '
      'pred_mem_walkFootprint_later and succ_mem_walkFootprint',
      all(re.search(r'\b' + w + r'\b', p7) for w in ['pred_mem_walkFootprint_start', 'pred_mem_walkFootprint_later', 'succ_mem_walkFootprint']))
# ---------- (f) the explicit use of blankness
check('(f) printed [S17] is ∀ (x : Cell), (W blank 0).symbols x = 0',
      st.get('blank_start_symbol') == '∀ (x : Cell), (W blank 0).symbols x = 0')
check('(f) printed [S18] is ∀ (k : Nat) (x : Cell), lapIter k blank x = increment (departureCount blank 0 (returnTime blank ⋯ k) x)',
      st.get('blank_return_symbol_eq_increment') == '∀ (k : Nat) (x : Cell), lapIter k blank x = increment (departureCount blank 0 (returnTime blank ⋯ k) x)')
p18 = proof_of('blank_return_symbol_eq_increment')
check('(f) the proof of [S18] uses blank_start_symbol and W_symbols_interval',
      all(re.search(r'\b' + w + r'\b', p18) for w in ['blank_start_symbol', 'W_symbols_interval']))
# ---------- (g) natural counts versus counts modulo four
c12 = concl(st.get('departureCount_add', ''))
check('(g) printed [S12] is an exact equality of departureCount terms with `+`, without increment or `% 4`',
      c12 == 'departureCount σ₀ a (m + n) c = departureCount σ₀ a m c + departureCount σ₀ (a + m) n c')
c24 = concl(st.get('blank_return_count_decomposition', ''))
check('(g) printed [S24] concludes departureCount … T_j = departureCount … T_i + departureCount blank T_i (T_j - T_i) c, without increment or `% 4`',
      c24 == 'departureCount blank 0 (returnTime blank ⋯ j) c = departureCount blank 0 (returnTime blank ⋯ i) c + '
             'departureCount blank (returnTime blank ⋯ i) (returnTime blank ⋯ j - returnTime blank ⋯ i) c'
      and 'increment' not in st.get('blank_return_count_decomposition', ''))
check('(g) printed [S25] concludes an equality of two departureCount terms',
      concl(st.get('corner_prefix_counts_agree', '')) == 'departureCount blank 0 (returnTime blank ⋯ i) c = departureCount blank 0 (returnTime blank ⋯ j) c')
p26 = proof_of('corner_avoidance')
check('(g) the proof of [S26] uses blank_return_count_decomposition and corner_prefix_counts_agree',
      all(re.search(r'\b' + w + r'\b', p26) for w in ['blank_return_count_decomposition', 'corner_prefix_counts_agree']))
bad_m4 = [k for k in ['S12', 'S19', 'S24', 'S25', 'S26', 'S27'] if '% 4' in st.get(NAME[k], '')]
check(f'(g) none of printed [S12], [S19], [S24]-[S27] contains `% 4` (offenders {bad_m4})', not bad_m4)
# ---------- (h) no unnecessary oddness or record hypotheses
bad_m2 = [n for n, s in st.items() if '% 2' in s] + [m for m in MODS if '% 2' in codem[m]]
check(f'(h) no new printed statement and no non-comment source line of the new modules contains `% 2` (offenders {bad_m2})', not bad_m2)
bad_rec = [k for k in LABS if re.search(r'stageRecord|StoredArcState|RealisesArcs|RotorOracleCorrect|VisOracleCorrect', st.get(NAME[k], ''))]
check(f'(h) none of the twenty-eight printed statements contains stageRecord, StoredArcState, RealisesArcs, RotorOracleCorrect or VisOracleCorrect (offenders {bad_rec})', not bad_rec)
bde = [n for n, s in st.items() if 'BlankReturnDataEq' in s]
check(f'(h) BlankReturnDataEq occurs in printed [S27] only ({bde})', bde == ['corner_avoidance_of_blankReturnDataEq'])
HV = 'visitedIter i blank emptyVisited = visitedIter j blank emptyVisited'
HR = '(∀ (x : Cell), rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x))'
HC = 'IsCornerCell (visitedIter i blank emptyVisited) c'
check('(h) printed [S25] has exactly the hypotheses V_i = V_j and the rotor equality (no i < j, no oddness, no record)',
      telescope(st.get(NAME['S25'], ''))[0] == [('∀', '(i j : Nat)'), ('hyp', HV), ('hyp', HR), ('∀', '(c : Cell)'), ('hyp', HC)])
check('(h) printed [S26] has exactly the hypotheses i < j, V_i = V_j and the rotor equality',
      telescope(st.get(NAME['S26'], ''))[0] == [('∀', '(i j : Nat)'), ('hyp', 'i < j'), ('hyp', HV), ('hyp', HR), ('∀', '(c : Cell)'), ('hyp', HC)])
check('(h) printed [S28] has exactly the hypotheses i < j, V_i = V_j and the rotor equality',
      telescope(st.get(NAME['S28'], ''))[0] == [('∀', '(i j : Nat)'), ('hyp', 'i < j'), ('hyp', HV), ('hyp', HR)])
check('(h) printed [S27] has exactly the hypotheses i < j and BlankReturnDataEq i j',
      telescope(st.get(NAME['S27'], ''))[0] == [('∀', '(i j : Nat)'), ('hyp', 'i < j'), ('hyp', 'BlankReturnDataEq i j'), ('∀', '(c : Cell)'), ('hyp', HC)])
# ---------- (i) corner avoidance versus collision exclusion
bad_i = [n for n, s in st.items() if re.search(r'OddBlankReturnDataInjective|DeterminedByData|DeterminedByFiniteObservations|C2EventualRecovery|historyParity', s)]
check(f'(i) no new printed statement mentions OddBlankReturnDataInjective, DeterminedByData, DeterminedByFiniteObservations, C2EventualRecovery or historyParity (offenders {bad_i})', not bad_i)
bad_c = [n for n, s in st.items() if concl(s) in ('i = j', 'False') or concl(s).startswith('¬BlankReturnDataEq')]
check(f'(i) no new printed statement concludes `i = j`, `False` or `¬BlankReturnDataEq` (offenders {bad_c})', not bad_c)
# ---------- (j) existing propositions unchanged
KEEP = ['BlankReturnDataEq', 'OddBlankReturnDataInjective', 'DeterminedByData', 'DeterminedByFiniteObservations', 'C2EventualRecovery',
        'determinedByData_iff_oddBlankReturnDataInjective', 'not_determinedByData_iff_collision',
        'determinedByFiniteObservations_iff_oddBlankReturnDataInjective', 'c2EventualRecovery_iff_oddBlankReturnDataInjective',
        'corner_forced', 'extremal_visit_forced', 'extremal_cell_visits', 'extremal_single_visit', 'core_state_no_repeat', 'arrival_W',
        'W_symbols_interval', 'exists_departure_with_count', 'departureCount_pos', 'W_returnTime_symbols', 'W_returnTime_visited',
        'atOrigin_W_returnTime', 'returnTime_lt_of_lt']
bad_k = [n for n in KEEP if not same(n)]
check(f'(j) the {len(KEEP)} reviewed names keep their printed statements and kernel records (changed or missing: {bad_k})', not bad_k)
if is_repo:
    ls = subprocess.run(['git', '-C', REPO, 'ls-tree', '-r', '--name-only', BASE, '--', 'TurmiteLean', 'scripts/parity'],
                        capture_output=True, text=True)
    paths = [p for p in ls.stdout.split('\n') if p.endswith('.lean')]
    differ = []
    for p in paths:
        b = subprocess.run(['git', '-C', REPO, 'show', f'{BASE}:{p}'], capture_output=True)
        w = (root/p).read_bytes() if (root/p).exists() else None
        if b.returncode != 0 or w != b.stdout: differ.append(p)
    want = ['TurmiteLean/Parity/All.lean', 'scripts/parity/TheoremStatements.lean']
    good = ls.returncode == 0 and len(paths) > 0 and (differ == want or (dryrun and differ in (want, want[:1])))
    check(f'(j) the {len(paths)} .lean files tracked at the baseline under TurmiteLean/ and scripts/parity/, compared with '
          f'git show {BASE[:8]}:<path>: exactly TurmiteLean/Parity/All.lean and scripts/parity/TheoremStatements.lean differ', good)
else:
    print('INFO  (j) the baseline comparison of tracked .lean files is skipped: the root is not the repository (scratch dry run)')
# ---------- (k) nothing operational
defs = [(m, n) for m in MODS for k, n in decl[m] if k != 'theorem']
check(f'(k) the new modules declare no def other than [D1] and no instance ({defs})', defs == [('CornerCells', 'IsCornerCell')])
check('(k) no new module mentions Decidable or instance', not any(re.search(r'Decidable|\binstance\b', t) for t in srcm.values()))
# ---------- (l) scope sentences
need = ['excludes visits to corners of the common visited set during a hypothetical collision interval',
        'it does not exclude every collision', 'nor a visit to a boundary cell that is not a corner',
        'corner deletion is not iterated', 'is not an authentic visited set', 'nor its negation is inferred',
        'no return index is recovered', 'residual input is eliminated', 'departures in [t_i, t_j)',
        'the closing arrival at t_j is excluded', 'no oddness', 'the corner condition is local', 'nothing is evaluated',
        'duration bounds are not formalised', 'u1 is unresolved', 'the c2 and replay budgets are unchanged']
hdr = flat(' '.join(srcm.values()))
miss_hdr = [p for p in need if p not in hdr]
check(f'(l) the {len(need)} scope sentences are present in the module headers (missing: {miss_hdr})', not miss_hdr)
rep = root/'docs/m6_corner_avoidance_report.md'
if rep.exists():
    rt = flat(rep.read_text(encoding='utf-8'))
    miss_rep = [p for p in need if p not in rt]
    check(f'(l) the {len(need)} scope sentences are present in the report (missing: {miss_rep})', not miss_rep)
elif dryrun:
    print('PENDING  (l) the scope sentences in the report: the report is not written yet (dry run)')
else:
    check('(l) the report docs/m6_corner_avoidance_report.md exists', False)
# ---------- (m) hygiene, imports, counts, decide, the append-only prefix
exp_imports = {'CornerCells': ['import TurmiteLean.Lattice'], 'CornerVisits': ['import TurmiteLean.Parity.NonRepetition'],
               'BlankReturnCorners': ['import TurmiteLean.Parity.CornerCells', 'import TurmiteLean.Parity.CornerVisits',
                                      'import TurmiteLean.Parity.History'],
               'CornerAvoidance': ['import TurmiteLean.Parity.BlankReturnCorners', 'import TurmiteLean.Parity.BoundedReturns',
                                   'import TurmiteLean.Parity.ReturnDataBridge']}
exp_counts = {'CornerCells': (1, 4), 'CornerVisits': (0, 8), 'BlankReturnCorners': (0, 11), 'CornerAvoidance': (0, 5)}
DEC_OK = {'adjacent_sides_iff_pairs', 'isCornerCell_iff_pairs', 'corner_forced_table', 'corner_forced_unique',
          'blank_return_symbol_eq_increment', 'blank_corner_symbol', 'corner_symbol_table', 'corner_prefix_counts_agree'}
dec_in = set()
for m in MODS:
    imps = [l for l in srcm[m].split('\n') if l.startswith('import ')]
    kinds = [k for k, _ in decl[m]]
    cnt = (kinds.count('def'), kinds.count('theorem'))
    print(f'     {m}: imports {imps}; declarations {len(kinds)} (def {cnt[0]}, theorem {cnt[1]})')
    check(f'(m) {m}: imports and declaration counts as recorded', imps == exp_imports[m] and cnt == exp_counts[m] and len(kinds) == sum(cnt))
    check(f'(m) {m}: no #eval, #reduce, example or placeholder (docstrings included)',
          not re.search(r'#eval|#reduce|^example\b|\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', srcm[m], re.M))
    for _, n in decl[m]:
        if re.search(r'\bdecide\b', source_of(n)[1]): dec_in.add(n)
check(f'(m) `decide` occurs only in the proofs of the closed finite facts over Side, Rotor, Bool and Symbol ({sorted(dec_in)})',
      dec_in <= DEC_OK and {'adjacent_sides_iff_pairs', 'corner_forced_table', 'corner_forced_unique', 'corner_symbol_table'} <= dec_in)
br = (root/'docs/m6_permitted_data_bridge_report.md').read_bytes()
PREFIX_SHA = '1fbdb2fe5a5fcd3c5202f17bec9db9ac27e035f7f6b94ff5a808e58786b82406'
check('(m) the permitted-data-bridge report keeps its 24,500-byte prefix (sha256 1fbdb2fe…2406) and only grew',
      len(br) > 24500 and hashlib.sha256(br[:24500]).hexdigest() == PREFIX_SHA)
if is_repo:
    g = subprocess.run(['git', '-C', REPO, 'show', f'{BASE}:docs/m6_permitted_data_bridge_report.md'], capture_output=True)
    check(f'(m) that prefix is byte-identical to git show {BASE[:8]}:docs/m6_permitted_data_bridge_report.md (24,500 bytes)',
          g.returncode == 0 and len(g.stdout) == 24500 and br[:24500] == g.stdout)
else:
    print('INFO  (m) the git show comparison of the bridge report is skipped: the root is not the repository (scratch dry run)')
rv = (root/'docs/m6_corner_avoidance_instruction_verbatim.md').read_bytes()
check('(m) the verbatim record ends with the 117-line commission (sha256 77766fc5…fc20)',
      hashlib.sha256(b''.join(rv.splitlines(keepends=True)[-117:])).hexdigest() == '77766fc5a0161efb2bec2124ff8abc6c0301c583b823882e620b8312ec57fc20')
print(f'passed: {npass}; failed: {nfail}')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
