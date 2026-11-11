"""Statement correspondence check of the m6-return-separation milestone (reads repository files only; writes nothing).
It SUPPLEMENTS, and does not replace, the reading of the statements and proofs recorded in
docs/m6_return_separation_report.md. Layers: (i) the Appendix B conformance file and its Lean output (the five block
texts extracted by script from Appendix B, each elaborated with `#check` and closed by `example : <text> := <name>`);
(ii) the printed statements of docs/m6_return_separation_evidence/theorem_statements.txt, checked against (i), against
the printed forms quoted in Appendix B (REC, A0) and structurally: no extra hypothesis in A0, A1, VISITS and REC,
VISITS counts departures only, A0 concludes about `.symbols`, Arrival is accounted for, the list lemma, deferred items
absent, the reviewed blocks read by the proofs unchanged, the scope sentences, the modules' hygiene and the
append-only prefix of the collisions report. Every verdict is collected in one flag and the script ends with
sys.exit(0 if ok else 1). Environment: CORRESPONDENCE_ROOT (default: the repository) and CORRESPONDENCE_STATEMENTS
(default: <root>/docs/m6_return_separation_evidence/theorem_statements.txt; the negative controls point it at a
mutated scratch copy); CORRESPONDENCE_DRYRUN=1 marks a missing report as pending instead of failing (dry runs only)."""
import os, re, sys, hashlib
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
ev = root/'docs/m6_return_separation_evidence'
prior = root/'docs/m6_c2_recovery_evidence'
stmts_path = Path(os.environ.get('CORRESPONDENCE_STATEMENTS', str(ev/'theorem_statements.txt')))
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
    s = s.replace('( ', '(').replace(' )', ')')
    return s
def short(s):
    return norm(s).replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
def body(block):
    """The statement of a printed block: the text after 'name :'."""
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
    """'∀ binders, rest' -> (binders, rest) at the first top-level comma; (None, s) if no leading ∀."""
    if not s.startswith('∀ '): return None, s
    depth = 0
    for i, c in enumerate(s):
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == ',' and depth == 0: return s[2:i].strip(), s[i + 1:].strip()
    return None, s
N = blocks(stmts_path); P = blocks(prior/'theorem_statements.txt')
fixed = {'VISITS': 'W_symbols_interval', 'list lemma': 'exists_topRight', 'A0': 'core_state_no_repeat',
         'A1': 'extremal_single_visit', 'REC': 'returns_label_separation', 'injectivity': 'stage_field_injective',
         'COR-FIELDS': 'blank_stage_field_injective'}
for lab, n in fixed.items():
    check(f'{lab}: the fixed theorem name {n} is printed in the regenerated statements', n in N)
st = {n: body(N[n]) for n in fixed.values() if n in N}
# ---------- layer (i): the conformance file and its output
src_i = (ev/'appendix_b_conformance.lean.txt').read_text(encoding='utf-8')
out_i = (ev/'appendix_b_conformance_output.txt').read_text(encoding='utf-8')
lines_i = src_i.split('\n')
check('(i) the conformance source imports exactly TurmiteLean.Parity.All',
      [l for l in lines_i if l.startswith('import ')] == ['import TurmiteLean.Parity.All'])
opens = [l for l in lines_i if l.startswith('open ')]
check(f'(i) every open line is `open TurmiteLean TurmiteLean.Parity in` ({len(opens)} lines)',
      opens and all(l == 'open TurmiteLean TurmiteLean.Parity in' for l in opens))
order = ['REC', 'A0', 'A1', 'VISITS', 'COR-FIELDS']
names_i = {'REC': 'returns_label_separation', 'A0': 'core_state_no_repeat', 'A1': 'extremal_single_visit',
           'VISITS': 'W_symbols_interval', 'COR-FIELDS': 'blank_stage_field_injective'}
checks_i = re.findall(r'(?ms)^#check (\(.*?: Prop\))$', src_i)
examples_i = re.findall(r'(?ms)^example : (.*?) := (\w+)$', src_i)
check('(i) five #check lines and five examples closed by the bare theorem names, in the order REC, A0, A1, VISITS, COR-FIELDS',
      len(checks_i) == 5 and [e[1] for e in examples_i] == [names_i[k] for k in order])
report_c = (root/'docs/m6_actual_return_collisions_report.md').read_bytes()
prefix = report_c[:40946]
check('(j) the collisions report keeps its 40,946-byte prefix (sha256 ba70ffec…59ad, the baseline blob)',
      hashlib.sha256(prefix).hexdigest() == 'ba70ffec0cd5f78ae5b100bb70102b6dbf3d95d47bbb696b0b7a16bb65ea59ad')
appB = prefix.decode('utf-8')[prefix.decode('utf-8').index('## Appendix B'):]
blocksB, printedB = {}, {}
for lab in order:
    m = re.search(r'^\*\*' + re.escape(lab) + r' \([^\n]*\n```lean\n(.*?)\n```', appB, re.M | re.S)
    blocksB[lab] = m.group(1)
    m2 = re.search(r'^\*\*' + re.escape(lab) + r' \([^\n]*\n```lean\n.*?\n```\nprinted:\n```\n(.*?)\n```', appB, re.M | re.S)
    if m2: printedB[lab] = m2.group(1)
check('(i) the five #check texts of the conformance file are the Appendix B blocks, byte for byte (re-extracted here)',
      checks_i == [blocksB[k] for k in order])
check('(i) the five example statements are the Appendix B blocks without the outer parentheses and ` : Prop`',
      [e[0] for e in examples_i] == [blocksB[k][1:-len(' : Prop)')] for k in order])
check('(i) Appendix B quotes printed forms for REC and A0', set(printedB) == {'REC', 'A0'})
check('(i) the conformance output carries no error and no warning', not re.search(r'error|warning', out_i, re.I))
outs = []; cur = None
for line in out_i.split('\n'):
    if not line.strip(): continue
    if not line.startswith(' '):
        cur = [line]; outs.append(cur)
    else:
        cur.append(line)
outs = ['\n'.join(o) for o in outs]
check('(i) the conformance output has exactly five printed types, each ending in `: Prop`',
      len(outs) == 5 and all(o.rstrip().endswith(': Prop') for o in outs))
printed_i = {k: short(re.sub(r'\s*: Prop\s*$', '', outs[i])) for i, k in enumerate(order)} if len(outs) == 5 else {}
# ---------- layer (ii)(a): printed statements = layer (i) types (and Appendix B's printed forms for REC, A0)
for k in order:
    n = names_i[k]
    check(f'(a) {k}: the printed statement of {n} equals the printed type of its Appendix B #check',
          n in st and printed_i.get(k) == st[n])
for k in ('REC', 'A0'):
    n = names_i[k]
    check(f"(a) {k}: the printed statement of {n} equals the printed form quoted in Appendix B",
          n in st and k in printedB and short(re.sub(r'\s*: Prop\s*$', '', printedB[k])) == st[n])
# ---------- (b) no extra hypothesis
def shape(s):
    """(binders, antecedents, conclusion); the conclusion starts at the first part opening a binder (∀/∃), whose body
    extends to the end of the statement."""
    binders, rest = forall_split(s)
    parts = top_split(rest, ' → ')
    for i, p in enumerate(parts):
        if p.startswith('∀ ') or p.startswith('∃ '):
            return binders, parts[:i], ' → '.join(parts[i:])
    return binders, parts[:-1], parts[-1]
FORB_A0 = r'BlockAligned|FiniteRotorSupport|visited|Certificate|rotorOf|lapIter|returnTime|counters|% 2|ReflInvariant'
if 'core_state_no_repeat' in st:
    b, ants, concl = shape(st['core_state_no_repeat'])
    check(f'(b) A0: binders are exactly (σ₀ : SymbolField) (a b : Nat) [{b}]', b == '(σ₀ : SymbolField) (a b : Nat)')
    check(f'(b) A0: exactly three antecedents: a < b, the cell equality, the heading equality [{len(ants)}: {ants}]',
          ants == ['a < b', '(W σ₀ a).cell = (W σ₀ b).cell', '(W σ₀ a).heading = (W σ₀ b).heading'])
    check('(b) A0: none of ' + FORB_A0 + ' occurs', not re.search(FORB_A0, st['core_state_no_repeat']))
    check(f'(d) A0: the conclusion is (W σ₀ a).symbols ≠ (W σ₀ b).symbols [{concl}]', concl == '(W σ₀ a).symbols ≠ (W σ₀ b).symbols')
if 'extremal_single_visit' in st:
    b, ants, concl = shape(st['extremal_single_visit'])
    check(f'(b) A1: binders are exactly (σ₀ : SymbolField) (a b : Nat) [{b}]', b == '(σ₀ : SymbolField) (a b : Nat)')
    check(f'(b) A1: exactly four antecedents (the three of A0 and the endpoint rotor equality) [{len(ants)}]',
          ants == ['a < b', '(W σ₀ a).cell = (W σ₀ b).cell', '(W σ₀ a).heading = (W σ₀ b).heading',
                   '(∀ (x : Cell), rotorOf ((W σ₀ b).symbols x) = rotorOf ((W σ₀ a).symbols x))'])
    m = re.fullmatch(r'∃ c, (.*)', concl)
    conj = top_split(m.group(1), ' ∧ ') if m else []
    check(f'(b) A1: the conclusion is ∃ c with exactly three conjuncts: + 1, parity … = 0, the count = 1 [{conj}]',
          conj == ['(W σ₀ b).symbols c = (W σ₀ a).symbols c + 1', 'parity ((W σ₀ a).symbols c) = 0',
                   'List.countP (fun k => decide ((W σ₀ (a + k)).cell = c)) (List.range (b - a)) = 1'])
    check('(b) A1: none of BlockAligned|FiniteRotorSupport|visited|Certificate|lapIter|returnTime|counters|% 2 occurs',
          not re.search(r'BlockAligned|FiniteRotorSupport|visited|Certificate|lapIter|returnTime|counters|% 2', st['extremal_single_visit']))
if 'W_symbols_interval' in st:
    b, ants, concl = shape(st['W_symbols_interval'])
    check(f'(b) VISITS: quantifies exactly (σ₀ : SymbolField) (a n : Nat) (c : Cell) [{b}]', b == '(σ₀ : SymbolField) (a n : Nat) (c : Cell)')
    check(f'(b) VISITS: no antecedent at all [{len(ants)}]', ants == [])
    check('(c) VISITS: the conclusion counts the departures at times a + k, k < n: '
          '(W σ₀ (a + n)).symbols c = (W σ₀ a).symbols c + increment (List.countP (fun k => decide ((W σ₀ (a + k)).cell = c)) (List.range n))',
          concl == '(W σ₀ (a + n)).symbols c = (W σ₀ a).symbols c + increment (List.countP (fun k => decide ((W σ₀ (a + k)).cell = c)) (List.range n))')
    check('(c) VISITS: neither `a + k + 1` nor `List.range (n + 1)` occurs',
          'a + k + 1' not in st['W_symbols_interval'] and 'List.range (n + 1)' not in st['W_symbols_interval'])
FORB_REC = r'% 2|ReflInvariant|visitedIter|stageRecord|RealisesArcs|OracleCorrect|traceDX'
if 'returns_label_separation' in st:
    b, ants, concl = shape(st['returns_label_separation'])
    check(f'(b) REC: binders are exactly (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i j : Nat) [{b}]',
          b == '(σ₀ : SymbolField) (hb : BlockAligned σ₀) (i j : Nat)')
    check(f'(b) REC: exactly two antecedents, i < j and the rotor equality [{len(ants)}: {ants}]',
          ants == ['i < j', '(∀ (x : Cell), rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x))'])
    check(f'(b) REC: the conclusion is ∃ e, historyParity σ₀ hb i e ≠ historyParity σ₀ hb j e [{concl}]',
          concl == '∃ e, historyParity σ₀ hb i e ≠ historyParity σ₀ hb j e')
    check('(b) REC: none of ' + FORB_REC + ' occurs', not re.search(FORB_REC, st['returns_label_separation']))
if 'blank_stage_field_injective' in st:
    check(f"(b) COR-FIELDS as printed: ∀ (i j : Nat), lapIter i blank = lapIter j blank → i = j [{st['blank_stage_field_injective']}]",
          st['blank_stage_field_injective'] == '∀ (i j : Nat), lapIter i blank = lapIter j blank → i = j')
if 'stage_field_injective' in st:
    b, ants, concl = shape(st['stage_field_injective'])
    check(f'(b) stage_field_injective: binder (σ₀ : SymbolField) and the single hypothesis BlockAligned σ₀, then ∀ (i j : Nat), '
          f'lapIter i σ₀ = lapIter j σ₀ → i = j [{st["stage_field_injective"]}]',
          b == '(σ₀ : SymbolField)' and ants == ['BlockAligned σ₀'] and concl == '∀ (i j : Nat), lapIter i σ₀ = lapIter j σ₀ → i = j')
# ---------- (d) no counters in NonRepetition outside comments
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
mods = ['IntervalVisits', 'ExtremalCell', 'NonRepetition', 'ReturnSeparation']
srcm = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in mods}
check('(d) NonRepetition.lean (and IntervalVisits.lean, ExtremalCell.lean) contain no `counters` outside comments',
      all(not re.search(r'\bcounters\b', strip_comments(srcm[m])) for m in ('IntervalVisits', 'ExtremalCell', 'NonRepetition')))
# ---------- new declarations, by the generator's rule
gen = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
decl = {m: [(g.group(1), g.group(2)) for l in srcm[m].split('\n') for g in [gen.match(l)] if g] for m in mods}
newn = [n for m in mods for _, n in decl[m]]
check(f'(j) every new declaration is printed ({len(newn)})', all(n in N for n in newn))
new_st = {n: body(N[n]) for n in newn if n in N}
# ---------- (e) Arrival accounted for
bad_e = [n for n, s in new_st.items() if (re.search(r'\brun ', s) or 'WalkerState' in s) and 'Arrival' not in s]
check(f'(e) no new statement mentions `run ` or `WalkerState` without `Arrival` (offenders: {bad_e})', not bad_e)
check(f"(e) arrival_W is printed as ∀ (σ₀ : SymbolField) (n : Nat), Arrival (W σ₀ n) [{new_st.get('arrival_W')}]",
      new_st.get('arrival_W') == '∀ (σ₀ : SymbolField) (n : Nat), Arrival (W σ₀ n)')
# ---------- (f) the list lemma
if 'exists_topRight' in st:
    b, ants, concl = shape(st['exists_topRight'])
    m = re.fullmatch(r'∃ c, (.*)', concl)
    conj = top_split(m.group(1), ' ∧ ') if m else []
    check(f'(f) exists_topRight: binder (L : List Cell) and the single hypothesis L ≠ [] [{b}; {ants}]',
          b == '(L : List Cell)' and ants == ['L ≠ []'])
    check(f'(f) exists_topRight: the five conjuncts: membership, the two maximality clauses, the two absences [{conj}]',
          conj == ['c ∈ L', '(∀ (d : Cell), d ∈ L → d.snd ≤ c.snd)', '(∀ (d : Cell), d ∈ L → d.snd = c.snd → d.fst ≤ c.fst)',
                   '¬neighbour c Side.north ∈ L', '¬neighbour c Side.east ∈ L'])
# ---------- (g) deferred items absent; DeterminedByData unchanged
bad_g = [n for n, s in new_st.items() if re.search(r'DeterminedByData|RealisesArcs|OracleCorrect|4 \^', s)]
check(f'(g) no new statement mentions DeterminedByData, RealisesArcs, OracleCorrect or `4 ^` (offenders: {bad_g})', not bad_g)
KP = (prior/'kernel_axiom_audit.txt').read_text(encoding='utf-8').splitlines()
KN = (ev/'kernel_axiom_audit.txt').read_text(encoding='utf-8').splitlines()
def recline(K, n):
    hits = [l for l in K if l.startswith(f"'TurmiteLean.Parity.{n}' ")]
    return hits[0] if len(hits) == 1 else None
check('(g) DeterminedByData: printed statement and kernel record identical to the prior evidence',
      'DeterminedByData' in P and P['DeterminedByData'] == N.get('DeterminedByData')
      and recline(KP, 'DeterminedByData') is not None and recline(KP, 'DeterminedByData') == recline(KN, 'DeterminedByData'))
# ---------- (h) the reviewed blocks read by the proofs
reviewed = ['W', 'step', 'exitSide', 'turn', 'Arrival', 'arrival_run', 'arrival_initial', 'increment_succ', 'symbol_add_assoc',
            'add_increment_zero', 'rotorOf_add_one', 'rotorOf_add_two', 'switchRotor_ne', 'returnTime_lt_of_lt',
            'atOrigin_W_returnTime', 'W_returnTime_symbols', 'returns_field', 'changedField_zero', 'parity_double',
            'historyParity', 'lapIter', 'blank', 'BlockAligned', 'blank_blockAligned', 'BlockAligned.finiteRotorSupport',
            'returnTime', 'rotorOf', 'parity', 'increment', 'entryB', 'run', 'initial', 'emptyVisited', 'zeroCounters',
            'changedField', 'AtOrigin']
bad_h = [n for n in reviewed if not (n in P and P[n] == N.get(n) and recline(KP, n) is not None and recline(KP, n) == recline(KN, n))]
check(f'(h) the {len(reviewed)} reviewed blocks read by the proofs keep their printed statements and kernel records (changed or missing: {bad_h})',
      not bad_h)
# ---------- (i) scope sentences
def flat(s): return re.sub(r'\s+', ' ', s).lower()
hdr = flat(' '.join(srcm.values()))
need_hdr = ['A0 has no block-alignment, finiteness, visited-set, certificate or endpoint rotor-equality hypothesis',
            'non-repetition of the core state (symbols, cell, heading), not of counters',
            '`Arrival` is derived, not assumed', 'No statement here is made for an arbitrary `WalkerState`',
            'Nothing here evaluates the walk', 'Kept unchanged and not used here: `DeterminedByData`',
            'Deferred by the commission and not formalised: COR-BRIDGE', 'COR-DET',
            'no duration bound and no convex-corner statement is formalised',
            'Determination on R is neither proved nor refuted', 'no collision is constructed']
miss_hdr = [p for p in need_hdr if flat(p) not in hdr]
check(f'(i) the scope sentences are present in the module headers (missing: {miss_hdr})', not miss_hdr)
rep = root/'docs/m6_return_separation_report.md'
need_rep = ['A0 has no block-alignment, finiteness, visited-set, certificate or endpoint rotor-equality hypothesis',
            'non-repetition of the core state (symbols, cell, heading), not of counters',
            'for the actual walk `W σ₀`', '`Arrival` is derived, not assumed', 'nothing is evaluated',
            '`DeterminedByData` is unchanged', 'COR-BRIDGE and COR-DET are deferred',
            'no duration bound and no convex-corner statement is formalised',
            'determination on R is neither proved nor refuted', 'no collision is constructed']
if rep.exists():
    rt = flat(rep.read_text(encoding='utf-8'))
    miss_rep = [p for p in need_rep if flat(p) not in rt]
    check(f'(i) the scope sentences are present in the report (missing: {miss_rep})', not miss_rep)
elif dryrun:
    print('PENDING  (i) the scope sentences in the report: the report is not written yet (dry run)')
else:
    check('(i) the report docs/m6_return_separation_report.md exists', False)
# ---------- (j) module hygiene, imports and declaration counts
exp_imports = {'IntervalVisits': ['import TurmiteLean.Parity.Returns'], 'ExtremalCell': ['import TurmiteLean.Lattice'],
               'NonRepetition': ['import TurmiteLean.Parity.IntervalVisits', 'import TurmiteLean.Parity.ExtremalCell'],
               'ReturnSeparation': ['import TurmiteLean.Parity.NonRepetition', 'import TurmiteLean.Parity.ReflectionReturns',
                                    'import TurmiteLean.Parity.BoundedReturns']}
exp_counts = {'IntervalVisits': (1, 8), 'ExtremalCell': (0, 4), 'NonRepetition': (1, 19), 'ReturnSeparation': (0, 4)}
for m in mods:
    imps = [l for l in srcm[m].split('\n') if l.startswith('import ')]
    kinds = [k for k, _ in decl[m]]
    cnt = (kinds.count('def'), kinds.count('theorem'))
    print(f'     {m}: imports {imps}; declarations {len(kinds)} (def {cnt[0]}, theorem {cnt[1]})')
    check(f'(j) {m}: imports and declaration counts as recorded', imps == exp_imports[m] and cnt == exp_counts[m] and len(kinds) == sum(cnt))
    check(f'(j) {m}: no #eval, #reduce, example or placeholder',
          not re.search(r'#eval|#reduce|^example\b|\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', srcm[m], re.M))
print(f'passed: {npass}; failed: {nfail}')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
