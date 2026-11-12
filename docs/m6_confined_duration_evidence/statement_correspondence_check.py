"""Statement correspondence check of the m6-confined-duration milestone. It SUPPLEMENTS, and does not replace, the
reading of the statements and proofs recorded in docs/m6_confined_duration_report.md. It reads files only and writes
nothing; when the root is the repository it also runs read-only `git -C <repository>` queries against the FIXED
baseline commit 25ce4bea (`ls-tree` and `show` of baseline blobs), whose answers do not depend on the working state.
Every printed line is state-independent: counts, fixed labels and PASS/FAIL, never a live `git status`/`git diff`
listing, so the output is identical before and after the milestone's commit.
Layers: (i) the conformance file and its Lean output (the twenty-nine statement texts [S1]-[S29] extracted by script
from section 9 of the brief, each elaborated with `#check` and closed by `example : <text> := <name>`, and the four
rfl-level conformance examples of [D1]-[D4]), and the Lean-level negative controls' output; (ii) the printed
statements of docs/m6_confined_duration_evidence/theorem_statements.txt and the module sources, checked against (i),
against the extracted texts (brief_statements.txt) and structurally, for the commission's seven audit points:
(a) printed = layer (i) = source; (b) arbitrary start fields in the general theorem; (c) outside-carrier stability
derived; (d) two headings from Arrival; (e) both endpoint states and the strict bound; (f) confinement derived in
both return applications; (g) the authentic visited set versus the reduced carrier; (h) no unnecessary oddness,
record or rotor hypotheses; (i) scope; (j) existing propositions unchanged; (k) nothing operational beyond the code;
(l) scope sentences; (m) hygiene, the verbatim record and the append-only prefix of the corner-avoidance report.
Every verdict is collected in one flag and the script ends with sys.exit(0 if ok else 1). Environment:
CORRESPONDENCE_ROOT (default: the repository); CORRESPONDENCE_STATEMENTS (default:
<root>/docs/m6_confined_duration_evidence/theorem_statements.txt) and CORRESPONDENCE_CARRIER_SOURCE (default:
<root>/TurmiteLean/Parity/CarrierCode.lean) - the negative controls point them at mutated scratch copies;
CORRESPONDENCE_DRYRUN=1 marks a missing report as pending and accepts a not yet regenerated
scripts/parity/TheoremStatements.lean (dry runs only)."""
import os, re, sys, hashlib, subprocess
from pathlib import Path
REPO = '/Users/liamwelsh/Claude/turmite-lean'
BASE = '25ce4bea5d46a158ced19175a0dba19eb558c99c'
BRIEF_SHA = '2bb6951ba9e4192f4aabb53cc62561bd22780c76c5d11bb13f662134b2f96926'
root = Path(os.environ.get('CORRESPONDENCE_ROOT', REPO))
ev = root/'docs/m6_confined_duration_evidence'
prior = root/'docs/m6_corner_avoidance_evidence'
stmts_path = Path(os.environ.get('CORRESPONDENCE_STATEMENTS', str(ev/'theorem_statements.txt')))
carrier_path = Path(os.environ.get('CORRESPONDENCE_CARRIER_SOURCE', str(root/'TurmiteLean/Parity/CarrierCode.lean')))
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
    """the binder groups and hypotheses of a printed statement, in order, and its conclusion: a depth-0 `∀`/`∃`/`¬`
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
            elif depth == 0 and (s.startswith('∀ ', i) or s.startswith('∃ ', i) or s.startswith('¬∀ ', i)): break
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
def flat(s): return re.sub(r'\s+', ' ', s.replace('`', '')).lower()
# ---------- inputs
bs = (ev/'brief_statements.txt').read_text(encoding='utf-8')
BT = {m.group(1): (m.group(2), m.group(3)) for m in re.finditer(r'^\[((?:D|S)\d+)\] (\S+)\n(.*?)\n\n', bs, flags=re.M | re.S)}
LABS = ['S%d' % k for k in range(1, 30)]
DLABS = ['D%d' % k for k in range(1, 5)]
check('brief_statements.txt holds [D1]-[D4], [S1]-[S29] and names the brief sha256',
      sorted(BT) == sorted(DLABS + LABS) and BRIEF_SHA in bs)
briefp = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/brief_duration.md')
if briefp.exists() and hashlib.sha256(briefp.read_bytes()).hexdigest() == BRIEF_SHA:
    sec9 = briefp.read_text(encoding='utf-8'); sec9 = sec9[sec9.index('## 9. The fixed statements'):]
    re_ex = {f[0]: (f[1], f[2]) for f in re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n```lean\n(.*?)\n```', sec9, flags=re.S)}
    check('brief_statements.txt equals a fresh extraction from the brief (present in scratch, sha256 checked)', re_ex == BT)
else:
    print('INFO  the brief is not readable at its scratch path; brief_statements.txt is taken as recorded')
NAME = {lab: BT[lab][0] for lab in LABS}
STX = {lab: BT[lab][1][1:-len(' : Prop)')] for lab in LABS}
N = blocks(stmts_path); P = blocks(prior/'theorem_statements.txt')
MODS = ['CarrierCode', 'ConfinedDuration', 'EqualVisitedDuration', 'CornerExcludedDuration']
srcm = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in MODS}
srcm['CarrierCode'] = carrier_path.read_text(encoding='utf-8')
codem = {m: strip_comments(t) for m, t in srcm.items()}
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
decl = {m: [(g.group(1), g.group(2)) for l in srcm[m].split('\n') for g in [gen.match(l)] if g] for m in MODS}
newn = [n for m in MODS for _, n in decl[m]]
check(f'every new declaration is printed ({len(newn)} declarations)', len(newn) == 33 and all(n in N for n in newn))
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
def uses(name, words):
    p = proof_of(name)
    return all(re.search(r'\b' + re.escape(w) + r'\b', p) for w in words)
# ---------- layer (i)
src_i = (ev/'statement_conformance.lean.txt').read_text(encoding='utf-8')
out_i = (ev/'statement_conformance_output.txt').read_text(encoding='utf-8')
lines_i = src_i.split('\n')
check('(i) the conformance source imports exactly TurmiteLean.Parity.All',
      [l for l in lines_i if l.startswith('import ')] == ['import TurmiteLean.Parity.All'])
opens = [l for l in lines_i if l.startswith('open ')]
check(f'(i) every open line is `open TurmiteLean TurmiteLean.Parity in` ({len(opens)} lines: 29 checks, 29 examples, 4 definitions)',
      len(opens) == 62 and all(l == 'open TurmiteLean TurmiteLean.Parity in' for l in opens))
stmt_part = src_i.split('\n-- [D1]')[0]
checks_i = re.findall(r'(?ms)^#check (\(.*?: Prop\))$', stmt_part)
examples_i = re.findall(r'(?ms)^example : (.*?) := (\w+)$', stmt_part)
check('(i) twenty-nine #check lines and twenty-nine examples closed by the bare theorem names, in the order [S1]-[S29]',
      len(checks_i) == 29 and [e[1] for e in examples_i] == [NAME[k] for k in LABS])
check('(i) the twenty-nine #check texts are the extracted blocks of section 9, byte for byte', checks_i == [BT[k][1] for k in LABS])
check('(i) the twenty-nine example statements are the blocks without the outer parentheses and ` : Prop`',
      [e[0] for e in examples_i] == [STX[k] for k in LABS])
DEFX = ['example : ∀ (w : WalkerState) (x : Cell), symbolBits w x = [(w.symbols x).val, (w.symbols x).val / 2].map (· % 2) := fun _ _ => rfl',
        'example : arrivalHeadingBit Side.north = 0 ∧ arrivalHeadingBit Side.east = 0 ∧ arrivalHeadingBit Side.south = 1 ∧ arrivalHeadingBit Side.west = 1 := ⟨rfl, rfl, rfl, rfl⟩',
        'example : ∀ (L : List Cell) (w : WalkerState), carrierCode L w = L.idxOf w.cell + L.length * (arrivalHeadingBit w.heading + 2 * bitValue (L.flatMap (symbolBits w))) := fun _ _ => rfl',
        'example : ∀ (D : Cell → Bool) (c : Cell), CornerExcludedCarrier D c ↔ (D c = true ∧ ¬ IsCornerCell D c) := fun _ _ => Iff.rfl']
check('(i) the four rfl-level conformance examples of [D1]-[D4] are present verbatim, each after an open line',
      all(f'open TurmiteLean TurmiteLean.Parity in\n{x}\n' in src_i for x in DEFX))
check('(i) the conformance output carries no error and no warning', not re.search(r'error|warning', out_i, re.I))
outs = []; cur = None
for line in out_i.split('\n'):
    if not line.strip(): continue
    if not line.startswith(' '):
        cur = [line]; outs.append(cur)
    else:
        cur.append(line)
outs = ['\n'.join(o) for o in outs]
check(f'(i) the conformance output has exactly twenty-nine printed types, each ending in `: Prop` ({len(outs)})',
      len(outs) == 29 and all(o.rstrip().endswith(': Prop') for o in outs))
printed_i = {k: short(re.sub(r'\s*: Prop\s*$', '', outs[i])) for i, k in enumerate(LABS)} if len(outs) == 29 else {}
neg_out = (ev/'statement_negative_control_output.txt').read_text(encoding='utf-8')
neg_src = (ev/'statement_negative_control.lean.txt').read_text(encoding='utf-8')
diag = [l for l in neg_out.split('\n') if re.search(r': (error|warning)', l)]
check(f'(i) the Lean-level negative controls: {len(re.findall(r"(?m)^example : ", neg_src))} examples, output exactly nine errors, each `Type mismatch`, no warning ({len(diag)})',
      len(re.findall(r'(?m)^example : ', neg_src)) == 9 and len(diag) == 9 and all(l.endswith('error: Type mismatch') for l in diag))
# ---------- (a) printed = layer (i) = source text
for k in LABS:
    n = NAME[k]
    check(f'(a) [{k}] {n}: printed statement = printed type of its #check in layer (i)', n in st and printed_i.get(k) == st[n])
def stmt_of(name):
    m = re.match(r'(?s)theorem ' + re.escape(name) + r' :(.*?) :=', source_of(name)[1])
    return m.group(1) if m else None
bad_src = [k for k in LABS if stmt_of(NAME[k]) is None or norm(stmt_of(NAME[k])) != norm(STX[k])]
check(f'(a) every theorem of the modules is stated with exactly the section-9 text (whitespace-normalised; mismatches {bad_src})', not bad_src)
for k in DLABS:
    n = BT[k][0]
    check(f'(a) [{k}] {n}: the module source of the definition = the section-9 text (whitespace-normalised)',
          norm(source_of(n)[1]) == norm(BT[k][1]))
DTY = {'symbolBits': 'WalkerState → Cell → List Nat', 'arrivalHeadingBit': 'Side → Nat',
       'carrierCode': 'List Cell → WalkerState → Nat', 'CornerExcludedCarrier': '(Cell → Bool) → Cell → Prop'}
check(f'(a) the four definitions are printed with the types {DTY}', all(st.get(n) == t for n, t in DTY.items()))
# ---------- (b) arbitrary start fields
GEN = ['S4'] + ['S%d' % k for k in range(9, 18)]
FORB_B = ['blank', 'BlockAligned', 'FiniteRotorSupport', 'returnTime', 'visitedIter', 'lapIter', 'rotorOf', 'AtOrigin']
bad_b = [k for k in GEN if not st.get(NAME[k], '').startswith('∀ (σ₀ : SymbolField)')
         or any(re.search(r'\b' + w + r'\b', st.get(NAME[k], '')) for w in FORB_B)]
check(f'(b) printed {", ".join(GEN)} begin `∀ (σ₀ : SymbolField)` and contain none of {", ".join(FORB_B)} (offenders {bad_b})', not bad_b)
CONF = '(∀ (n : Nat), a ≤ n → n ≤ b → (W σ₀ n).cell ∈ L)'
T1516 = [('∀', '(σ₀ : SymbolField) (a b : Nat) (L : List Cell)'), ('hyp', 'a ≤ b'), ('hyp', 'L.Nodup'), ('hyp', CONF)]
check('(b) printed [S15] and [S16] have exactly the hypotheses a ≤ b, L.Nodup and the confinement on the closed interval',
      all(telescope(st.get(NAME[k], ''))[0] == T1516 for k in ['S15', 'S16']))
bad_eq = [k for k in GEN if any(re.search(r'\.(cell|heading|symbols)\b.*=', h) or '.symbols' in h for h in hyps(st.get(NAME[k], '')))]
check(f'(b) no hypothesis of printed {", ".join(GEN)} equates or constrains cells, headings or symbols (offenders {bad_eq})', not bad_eq)
# ---------- (c) outside-carrier stability derived
T9 = [('∀', '(σ₀ : SymbolField) (a b : Nat) (L : List Cell)'), ('hyp', CONF), ('∀', '(x : Cell)'), ('hyp', '¬x ∈ L'),
      ('∀', '(k : Nat)'), ('hyp', 'a + k ≤ b')]
check('(c) printed [S9]: from the confinement and ¬x ∈ L only (and a + k ≤ b), concludes departureCount σ₀ a k x = 0',
      telescope(st.get(NAME['S9'], '')) == (T9, 'departureCount σ₀ a k x = 0'))
T10 = [('∀', '(σ₀ : SymbolField) (a b : Nat) (L : List Cell)'), ('hyp', CONF), ('∀', '(x : Cell)'), ('hyp', '¬x ∈ L'),
       ('∀', '(n : Nat)'), ('hyp', 'a ≤ n'), ('hyp', 'n ≤ b')]
check('(c) printed [S10]: from the confinement and ¬x ∈ L only (and a ≤ n ≤ b), concludes (W σ₀ n).symbols x = (W σ₀ a).symbols x',
      telescope(st.get(NAME['S10'], '')) == (T10, '(W σ₀ n).symbols x = (W σ₀ a).symbols x'))
check('(c) the proof of [S10] uses W_symbols_of_no_departure, or both W_symbols_interval and outside_carrier_no_departure',
      uses(NAME['S10'], ['W_symbols_of_no_departure']) or uses(NAME['S10'], ['W_symbols_interval', 'outside_carrier_no_departure']))
check('(c) the proof of [S11] uses outside_carrier_symbols_stable and carrierCode_decode',
      uses(NAME['S11'], ['outside_carrier_symbols_stable', 'carrierCode_decode']))
bad_sym = [k for k in ['S%d' % j for j in range(11, 18)] if any('.symbols' in h for h in hyps(st.get(NAME[k], '')))]
check(f'(c) no printed statement among [S11]-[S17] has a hypothesis about `.symbols` (offenders {bad_sym})', not bad_sym)
# ---------- (d) two headings from Arrival
t1, c1 = telescope(st.get(NAME['S1'], ''))
check('(d) printed [S1]: under entryB odd h.opposite = true, exactly two disjuncts, east/north and west/south under `if odd = true`',
      t1 == [('∀', '(odd : Bool) (h : Side)'), ('hyp', 'entryB odd h.opposite = true')]
      and [strip_outer(x) for x in top_split(c1, ' ∨ ')] == ['h = if odd = true then Side.east else Side.north',
                                                             'h = if odd = true then Side.west else Side.south'])
check('(d) printed [S2]: two Arrival-compatible headings with equal bits are equal; printed [S3]: the bit is below 2',
      telescope(st.get(NAME['S2'], '')) == ([('∀', "(odd : Bool) (h h' : Side)"), ('hyp', 'entryB odd h.opposite = true'),
                                             ('hyp', "entryB odd h'.opposite = true"), ('hyp', "arrivalHeadingBit h = arrivalHeadingBit h'")], "h = h'")
      and st.get(NAME['S3']) == '∀ (h : Side), arrivalHeadingBit h < 2')
c4 = concl(st.get(NAME['S4'], ''))
check('(d) printed [S4]: on the walk, exactly the two Arrival-compatible headings of the head cell\'s colour',
      [strip_outer(x) for x in top_split(c4, ' ∨ ')] == [
          '(W σ₀ n).heading = if oddColour (W σ₀ n).cell = true then Side.east else Side.north',
          '(W σ₀ n).heading = if oddColour (W σ₀ n).cell = true then Side.west else Side.south'])
check('(d) the proofs of [S4] and [S11] use arrival_W (Arrival derived from the walk)',
      uses(NAME['S4'], ['arrival_W']) and uses(NAME['S11'], ['arrival_W']))
d2 = source_of('arrivalHeadingBit')[1]
d2map = dict(re.findall(r'\| Side\.(\w+) => (\d+)', d2))
check(f'(d) the source of [D2] maps north and east to 0, south and west to 1 ({d2map})',
      d2map == {'north': '0', 'east': '0', 'south': '1', 'west': '1'})
BOUND = re.compile(r'2 \* ([LK])\.length \* 4 \^ \1\.length')
BLABS = ['S7', 'S15', 'S16', 'S17', 'S21', 'S22', 'S27', 'S28', 'S29']
bad_bd = [k for k in BLABS if not BOUND.search(st.get(NAME[k], ''))]
rest = {n: BOUND.sub('', s) for n, s in st.items()}
bare4 = [n for n, s in rest.items() if '4 ^' in s]
bad_old = [n for n, s in st.items() if any(w in s for w in ['2 ^ (7', '4 * L.length', '4 * K.length', '8 *', 'projectedStateBound'])]
check(f'(d) every printed state-count or duration bound ({", ".join(BLABS)}) is `2 * X.length * 4 ^ X.length` (X = L or K); '
      f'the only other `4 ^` is the symbol-pattern count of [S6]; no `2 ^ (7`, `4 * L.length`, `8 *` or projectedStateBound '
      f'(offenders {bad_bd}, {bare4}, {bad_old})',
      not bad_bd and bare4 == [NAME['S6']] and st.get(NAME['S6']) == '∀ (w : WalkerState) (L : List Cell), bitValue (List.flatMap (symbolBits w) L) < 4 ^ L.length'
      and not bad_old)
# ---------- (e) both endpoint states and the strict bound
check('(e) printed [S15] carries `a ≤ n → n ≤ b` and concludes b - a + 1 ≤ 2 * L.length * 4 ^ L.length',
      'a ≤ n → n ≤ b' in st.get(NAME['S15'], '') and concl(st.get(NAME['S15'], '')) == 'b - a + 1 ≤ 2 * L.length * 4 ^ L.length')
check('(e) printed [S16] concludes b - a < 2 * L.length * 4 ^ L.length; printed [S17] (a = b) concludes a - a + 1 ≤ 2 * L.length * 4 ^ L.length',
      concl(st.get(NAME['S16'], '')) == 'b - a < 2 * L.length * 4 ^ L.length'
      and concl(st.get(NAME['S17'], '')) == 'a - a + 1 ≤ 2 * L.length * 4 ^ L.length')
END = 'returnTime blank ⋯ i ≤ n → n ≤ returnTime blank ⋯ j'
check(f'(e) printed [S20] and [S24] carry `{END}` (the closed interval)', all(END in st.get(NAME[k], '') for k in ['S20', 'S24']))
DUR = re.compile(r'returnTime blank ⋯ j - returnTime blank ⋯ i < 2 \* ([LK])\.length \* 4 \^ \1\.length')
check('(e) printed [S21], [S22], [S27]-[S29] bound returnTime blank ⋯ j - returnTime blank ⋯ i with `<`',
      all(DUR.search(st.get(NAME[k], '')) for k in ['S21', 'S22', 'S27', 'S28', 'S29']))
check('(e) the proof of [S15] uses bounded_pigeonhole, confined_codes_distinct and carrierCode_lt; that of [S12] core_state_no_repeat',
      uses(NAME['S15'], ['bounded_pigeonhole', 'confined_codes_distinct', 'carrierCode_lt']) and uses(NAME['S12'], ['core_state_no_repeat']))
# ---------- (f) confinement derived in both return applications
bad_f = [k for k in ['S21', 'S22', 'S27', 'S28', 'S29'] if '(W blank n).cell ∈' in st.get(NAME[k], '')]
check(f'(f) printed [S21], [S22], [S27]-[S29] carry no confinement hypothesis `(W blank n).cell ∈` (offenders {bad_f})', not bad_f)
check('(f) proofs: [S21] uses equal_visited_returns_confined, [S20] blank_head_visited_upto_return, [S18] head_visited_upto_return, '
      '[S27] collision_head_mem_carrier, [S24] corner_avoidance and atOrigin_W_returnTime',
      uses(NAME['S21'], ['equal_visited_returns_confined']) and uses(NAME['S20'], ['blank_head_visited_upto_return'])
      and uses(NAME['S18'], ['head_visited_upto_return']) and uses(NAME['S27'], ['collision_head_mem_carrier'])
      and uses(NAME['S24'], ['corner_avoidance', 'atOrigin_W_returnTime']))
check('(f) the proof of [S24] does not shortcut through origin_not_corner_of_common_visited',
      not re.search(r'\borigin_not_corner_of_common_visited\b', proof_of(NAME['S24'])))
# ---------- (g) the authentic visited set versus the reduced carrier
args = []
for n, s in st.items():
    if n == 'CornerExcludedCarrier': continue
    for mm in re.finditer(r'CornerExcludedCarrier ', s):
        args.append((n, s[mm.end():mm.end() + 34]))
bad_arg = [(n, a) for n, a in args if not (a.startswith('(visitedIter i blank emptyVisited)')
                                          or (n == NAME['S23'] and a.startswith('D c')))]
check(f'(g) in the printed statements CornerExcludedCarrier is applied to (visitedIter i blank emptyVisited) only, '
      f'apart from [S23] (the variable D) ({len(args)} applications; offenders {bad_arg})', args and not bad_arg)
nest = [n for n, s in st.items() if 'CornerExcludedCarrier (CornerExcludedCarrier' in s or 'IsCornerCell (CornerExcludedCarrier' in s]
check(f'(g) no printed statement nests the carrier or applies IsCornerCell to it (offenders {nest})', not nest)
cs = [(m, w) for m in MODS for w in re.findall(r'blank_corner_|corner_visit_|corner_symbol_table|IsCornerCell \(CornerExcludedCarrier', codem[m])]
check(f'(g) the non-comment source names none of blank_corner_, corner_visit_, corner_symbol_table, IsCornerCell (CornerExcludedCarrier ({cs})', not cs)
check('(g) printed [S22] and [S25] are existence statements (∃ L / ∃ K) whose section-9 binders are `List Cell`',
      concl(st.get(NAME['S22'], '')).startswith('∃ L, ') and concl(st.get(NAME['S25'], '')).startswith('∃ K, ')
      and '∃ L : List Cell,' in STX['S22'] and '∃ K : List Cell,' in STX['S25'])
listdefs = [n for n in DTY if st.get(n, '').endswith('List Cell')]
check(f'(g) no new definition is list-valued in cells (a carrier generator); [D1] returns its two bits as List Nat ({listdefs})',
      not listdefs and st.get('symbolBits', '').endswith('List Nat'))
# ---------- (h) no unnecessary oddness, record or rotor hypotheses
bad_m2 = [n for n, s in st.items() if '% 2' in s]
check(f'(h) no new printed statement contains `% 2` (offenders {bad_m2})', not bad_m2)
m2 = []
for m in MODS:
    for k, (_, n) in enumerate(decl[m]):
        for l in source_of(n)[1].split('\n'):
            if '% 2' in l: m2.append((n, l.strip()))
m2_ok = (len(m2) == 3 and m2[0][0] == 'symbolBits' and m2[0][1] == '[(w.symbols x).val, (w.symbols x).val / 2].map (· % 2)'
         and all(n == 'carrierCode_decode' for n, _ in m2[1:]) and m2[1][1].startswith('have hx2 : [(w.symbols x).val % 2,')
         and m2[2][1].startswith("[(w'.symbols x).val % 2, (w'.symbols x).val / 2 % 2]"))
total_m2 = sum(codem[m].count('% 2') for m in MODS)
check(f'(h) the non-comment source contains `% 2` only in the [D1] definition and in the two proof lines of carrierCode_decode '
      f'that decode the two symbol bits ({[n for n, _ in m2]}, total occurrences {total_m2})', m2_ok and total_m2 == 5)
bad_rec = [k for k in LABS if re.search(r'stageRecord|StoredArcState|RealisesArcs|RotorOracleCorrect|VisOracleCorrect', st.get(NAME[k], ''))]
check(f'(h) none of the twenty-nine printed statements contains stageRecord, StoredArcState, RealisesArcs, RotorOracleCorrect or VisOracleCorrect (offenders {bad_rec})', not bad_rec)
bde = sorted(n for n, s in st.items() if 'BlankReturnDataEq' in s)
check(f'(h) BlankReturnDataEq occurs in printed [S29] only ({bde})', bde == [NAME['S29']])
rot = sorted(n for n, s in st.items() if 'rotorOf' in s)
check(f'(h) rotorOf occurs in printed [S24], [S26], [S27], [S28] only ({rot})', rot == sorted(NAME[k] for k in ['S24', 'S26', 'S27', 'S28']))
lap = [k for k in ['S18', 'S19', 'S20', 'S21', 'S22'] if 'lapIter' in st.get(NAME[k], '')]
check(f'(h) printed [S18]-[S22] contain no lapIter (no rotor hypothesis in the item-4 theorems; offenders {lap})', not lap)
HV = 'visitedIter i blank emptyVisited = visitedIter j blank emptyVisited'
HR = '(∀ (x : Cell), rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x))'
PL = '(∀ (x : Cell), visitedIter i blank emptyVisited x = true ↔ x ∈ L)'
PK = '(∀ (x : Cell), CornerExcludedCarrier (visitedIter i blank emptyVisited) x ↔ x ∈ K)'
check('(h) printed [S21] has exactly the hypotheses i < j, V_i = V_j, L.Nodup and the presentation of V_i',
      telescope(st.get(NAME['S21'], ''))[0] == [('∀', '(i j : Nat)'), ('hyp', 'i < j'), ('hyp', HV), ('∀', '(L : List Cell)'),
                                                ('hyp', 'L.Nodup'), ('hyp', PL)])
check('(h) printed [S27] has exactly the hypotheses i < j, V_i = V_j, the rotor equality, K.Nodup and the presentation of A',
      telescope(st.get(NAME['S27'], ''))[0] == [('∀', '(i j : Nat)'), ('hyp', 'i < j'), ('hyp', HV), ('hyp', HR),
                                                ('∀', '(K : List Cell)'), ('hyp', 'K.Nodup'), ('hyp', PK)])
check('(h) printed [S29] has exactly the hypotheses i < j, BlankReturnDataEq i j, K.Nodup and the presentation of A',
      telescope(st.get(NAME['S29'], ''))[0] == [('∀', '(i j : Nat)'), ('hyp', 'i < j'), ('hyp', 'BlankReturnDataEq i j'),
                                                ('∀', '(K : List Cell)'), ('hyp', 'K.Nodup'), ('hyp', PK)])
odd = [n for n, s in st.items() if re.search(r'% 2|Odd|odd i|odd j', s) and n not in (NAME['S1'], NAME['S2'])]
check(f'(h) no new printed statement other than the finite tables [S1], [S2] (whose `odd` is the cell colour) mentions oddness ({odd})', not odd)
# ---------- (i) scope
bad_i = [n for n, s in st.items() if re.search(r'OddBlankReturnDataInjective|DeterminedByData|DeterminedByFiniteObservations|C2EventualRecovery|historyParity', s)]
check(f'(i) no new printed statement mentions OddBlankReturnDataInjective, DeterminedByData, DeterminedByFiniteObservations, C2EventualRecovery or historyParity (offenders {bad_i})', not bad_i)
bad_c = [n for n, s in st.items() if concl(s) in ('i = j', 'False') or concl(s).startswith('¬BlankReturnDataEq')]
check(f'(i) no new printed statement concludes `i = j`, `False` or `¬BlankReturnDataEq` (offenders {bad_c})', not bad_c)
# ---------- (j) existing propositions unchanged
KP = (prior/'kernel_axiom_audit.txt').read_text(encoding='utf-8').splitlines()
KN = (ev/'kernel_axiom_audit.txt').read_text(encoding='utf-8').splitlines()
def recline(K, n):
    hits = [l for l in K if l.startswith(f"'TurmiteLean.Parity.{n}' ")]
    return hits[0] if len(hits) == 1 else None
def same(n):
    return n in P and P[n] == N.get(n) and recline(KP, n) is not None and recline(KP, n) == recline(KN, n)
KEEP = ['core_state_no_repeat', 'arrival_W', 'W_symbols_of_no_departure', 'W_symbols_interval', 'departureCount_succ_of_ne',
        'bitValue_lt', 'bitValue_injective', 'bounded_pigeonhole', 'exists_nodup_presentation', 'projCode_lt',
        'projCode_injective', 'running_projection_repeats', 'bounded_representative', 'bounded_representative_of',
        'head_visited_upto_return', 'returnTime_lt_of_lt', 'exists_nodup_visited_list', 'exists_exact_list_of_cover',
        'W_returnTime_visited', 'atOrigin_W_returnTime', 'IsCornerCell', 'corner_avoidance',
        'origin_not_corner_of_common_visited', 'BlankReturnDataEq', 'OddBlankReturnDataInjective',
        'c2EventualRecovery_iff_oddBlankReturnDataInjective']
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
# ---------- (k) nothing operational beyond the code
defs = [(m, n) for m in MODS for k, n in decl[m] if k != 'theorem']
check(f'(k) the new modules declare no def other than [D1]-[D4] ({defs})',
      defs == [('CarrierCode', 'symbolBits'), ('CarrierCode', 'arrivalHeadingBit'), ('CarrierCode', 'carrierCode'),
               ('CornerExcludedDuration', 'CornerExcludedCarrier')])
check('(k) no new module mentions Decidable, instance or structure',
      not any(re.search(r'Decidable|\binstance\b|\bstructure\b', t) for t in srcm.values()))
# ---------- (l) scope sentences
need = ['holds for an arbitrary start field and counts the states at both endpoints', 'is not used by the proof',
        "counts the head's position, two headings and four-valued symbols", 'no visited bit and no crossing-counter bit',
        'it does not bound t_i, t_j or the return indices', 'it is not the older bounded-representative theorem',
        'a is a finite confinement carrier, not an asserted authentic visited set', 'corners are deleted once',
        'corner deletion is not iterated', 'no blank-return corner-symbol theorem is applied to a',
        'not an executable carrier generator', 'oddblankreturndatainjective is neither proved nor refuted',
        'no collision is constructed or excluded', 'no return index is recovered', 'no residual input is eliminated',
        'nothing is evaluated', 'the c2 and replay budgets are unchanged', 'u1 is unresolved']
hdr = flat(' '.join(srcm.values()))
miss_hdr = [p for p in need if p not in hdr]
check(f'(l) the {len(need)} scope sentences are present in the module headers (missing: {miss_hdr})', not miss_hdr)
rep = root/'docs/m6_confined_duration_report.md'
if rep.exists():
    rt = flat(rep.read_text(encoding='utf-8'))
    miss_rep = [p for p in need if p not in rt]
    check(f'(l) the {len(need)} scope sentences are present in the report (missing: {miss_rep})', not miss_rep)
elif dryrun:
    print('PENDING  (l) the scope sentences in the report: the report is not written yet (dry run)')
else:
    check('(l) the report docs/m6_confined_duration_report.md exists', False)
# ---------- (m) hygiene, imports, counts, decide, the verbatim record, the append-only prefix
exp_imports = {'CarrierCode': ['import TurmiteLean.Parity.FiniteProjection', 'import TurmiteLean.Parity.NonRepetition'],
               'ConfinedDuration': ['import TurmiteLean.Parity.CarrierCode'],
               'EqualVisitedDuration': ['import TurmiteLean.Parity.ConfinedDuration', 'import TurmiteLean.Parity.BoundedReturns',
                                        'import TurmiteLean.Parity.CriterionFinite', 'import TurmiteLean.Parity.ContactIndex'],
               'CornerExcludedDuration': ['import TurmiteLean.Parity.EqualVisitedDuration', 'import TurmiteLean.Parity.CornerAvoidance']}
exp_counts = {'CarrierCode': (3, 8), 'ConfinedDuration': (0, 9), 'EqualVisitedDuration': (0, 5), 'CornerExcludedDuration': (1, 7)}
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
check(f'(m) `decide` occurs only in the proofs of the closed finite tables [S1]-[S3] over Bool and Side ({sorted(dec_in)})',
      dec_in == {NAME['S1'], NAME['S2'], NAME['S3']})
cr = (root/'docs/m6_corner_avoidance_report.md').read_bytes()
PREFIX_SHA = 'ff978adada3897ed1801969f924548f6c2d868015578e69ea1c197b0d9e0b8a0'
check('(m) the corner-avoidance report keeps its 34,317-byte prefix (sha256 ff978ada…b8a0) and only grew, by the labelled correction',
      len(cr) > 34317 and hashlib.sha256(cr[:34317]).hexdigest() == PREFIX_SHA
      and cr[34317:].startswith(b'\n## Correction (2026-11-12, appended by the m6-confined-duration milestone)'))
if is_repo:
    g = subprocess.run(['git', '-C', REPO, 'show', f'{BASE}:docs/m6_corner_avoidance_report.md'], capture_output=True)
    check(f'(m) that prefix is byte-identical to git show {BASE[:8]}:docs/m6_corner_avoidance_report.md (34,317 bytes)',
          g.returncode == 0 and len(g.stdout) == 34317 and cr[:34317] == g.stdout)
else:
    print('INFO  (m) the git show comparison of the corner report is skipped: the root is not the repository (scratch dry run)')
rv = (root/'docs/m6_confined_duration_instruction_verbatim.md').read_bytes()
check('(m) the verbatim record ends with the 122-line commission (sha256 c661a6d5…138b)',
      hashlib.sha256(b''.join(rv.splitlines(keepends=True)[-122:])).hexdigest() == 'c661a6d5a26008968f6936c5fe3c3c4d19a8ca0ae628fb7bbe017cb8f6a3138b')
print(f'passed: {npass}; failed: {nfail}')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
