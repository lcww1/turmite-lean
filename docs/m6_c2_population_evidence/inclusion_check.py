"""Inclusion checks of the m6-c2-population evidence against the m6-c2-comparison evidence (reads repository files
only). Adapted from docs/m6_c2_comparison_evidence/inclusion_check.py: prior := m6_c2_comparison, new :=
m6_c2_population, the four new modules (C2ReadOrder, C2Population, C2PopulationFuel, C2Coverage). Equation lemmas
minted for existing definitions are listed separately (expected: none); equation/unfolding/simp records of the new
definitions, if any, are listed among the auxiliaries and counted (expected: none). Every new record is attributed to
the new declaration it belongs to and classified by the generator that produced it (the structure command for
C2Receipt, the inductive command for C2Population, pattern matching (matchers, structural recursion and sparse case
analyses) and abstracted proofs). Because the milestone edited the TEXT of two docstrings in C2Core.lean, every
declaration of C2Core.lean is checked separately: its printed statement and its kernel record are identical to the
prior evidence (c2ReadsPi_pi_guarded by name). The operational definitions of the population are checked against the
exact expected kernel-audit lines: the finite population layer (receipt and population types, constructors,
projections, the Boolean constructor tests, the position lists, the tagged account and the bounds) depends on no
axioms; exactly the three boundary users c2Receipts, c2Population and c2Survey depend on [propext, Classical.choice,
Quot.sound], through the reviewed c2Compare (hence c2ReadsOf) and, for c2Survey, the reviewed observation. The
statement-side provenance projections (C2Population.times, C2Population.tables) are reported with their audit lines;
they occur in theorem statements only. Every verdict is collected in one flag and the script ends with
sys.exit(0 if ok else 1), so a failed check returns a nonzero exit status (parsing errors still stop it with an
exception, also nonzero). The root is the repository unless the environment variable INCLUSION_ROOT names another
(used only for a scratch dry run and for the failure test)."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('INCLUSION_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
prior_dir = root/'docs/m6_c2_comparison_evidence'
new_dir = root/'docs/m6_c2_population_evidence'
modules = ('C2ReadOrder', 'C2Population', 'C2PopulationFuel', 'C2Coverage')
ok = True
def check(label, cond):
    global ok
    print(f'{"PASS" if cond else "FAIL"}  {label}')
    ok &= bool(cond)
def blocks(path):
    out = {}; cur = None
    for line in path.read_text(encoding='utf-8').splitlines():
        m = re.match(r'^@?TurmiteLean\.Parity\.(\S+) :', line)
        if m and not line.startswith(' '):
            cur = m.group(1)
            assert cur not in out, ('duplicate', cur)
            out[cur] = [line]
        else:
            assert cur is not None and line.startswith(' '), ('unparsed line', path, line[:80])
            out[cur].append(line)
    return {k: '\n'.join(v) for k, v in out.items()}
P = blocks(prior_dir/'theorem_statements.txt'); N = blocks(new_dir/'theorem_statements.txt')
missing = [k for k in P if k not in N]
changed = [k for k in P if k in N and P[k] != N[k]]
added = sorted(set(N) - set(P))
def module_names(paths):
    """The named declarations of the given modules, by the statement generator's own rule."""
    declaration = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
    names = []; kinds = {}
    for path in paths:
        scopes = []
        for line in path.read_text(encoding='utf-8').splitlines():
            ns = re.match(r"^namespace\s+([\w.]+)\s*$", line); sec = re.match(r"^section(?:\s+([\w.]+))?\s*$", line)
            end = re.match(r"^end(?:\s+[\w.]+)?\s*$", line)
            if ns: scopes.append(('namespace', ns.group(1)))
            elif sec: scopes.append(('section', sec.group(1)))
            elif end: scopes.pop()
            elif (d := declaration.match(line)):
                full = '.'.join([n for k, n in scopes if k == 'namespace'] + [d.group(1)])
                names.append(full)
                kinds[full[len('TurmiteLean.Parity.'):]] = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(\w+)", line).group(1)
        assert not scopes, path
    return [n[len('TurmiteLean.Parity.'):] for n in names], kinds
expected_list, kinds = module_names([root/f'TurmiteLean/Parity/{m}.lean' for m in modules])
expected = sorted(expected_list)
assert len(expected) == len(set(expected))
bad_words = [l for l in (new_dir/'theorem_statements.txt').read_text(encoding='utf-8').splitlines() if re.search(r'error|warning', l, re.I)]
print(f'prior named signatures: {len(P)}; regenerated: {len(N)}; prior missing: {len(missing)}; prior changed: {len(changed)}; added: {len(added)}')
check('every prior named signature is present and unchanged', not missing and not changed)
check(f"added == the new modules' declarations ({len(expected)} expected)", added == expected)
kc = {}
for n in expected: kc[kinds[n]] = kc.get(kinds[n], 0) + 1
print('declaration kinds of the added names:', dict(sorted(kc.items())))
per = {}
for m in modules:
    names_m, kinds_m = module_names([root/f'TurmiteLean/Parity/{m}.lean'])
    kk = {}
    for n in names_m: kk[kinds_m[n]] = kk.get(kinds_m[n], 0) + 1
    per[m] = (len(names_m), dict(sorted(kk.items())))
print('added declarations per module:', per)
check(f'statement lines containing error/warning: {len(bad_words)}', not bad_words)
def recs(path): return path.read_text(encoding='utf-8').splitlines()
KP = recs(prior_dir/'kernel_axiom_audit.txt'); KN = recs(new_dir/'kernel_axiom_audit.txt')
check('every regenerated record line is a quoted record', all(l.startswith("'") for l in KN))
sKN = set(KN)
kmissing = [l for l in KP if l not in sKN]
print(f'prior kernel records: {len(KP)}; regenerated: {len(KN)}; prior missing (record line, axiom list included): {len(kmissing)}; new records: {len(KN)-len(KP)}')
check('every prior kernel record is present with an identical axiom line', not kmissing)
std = {'propext', 'Classical.choice', 'Quot.sound'}
rec = re.compile(r"^'(TurmiteLean\.Parity\.\S+)' (does not depend on any axioms|depends on axioms: \[(.*)\])$")
nonstd = []
for l in KN:
    m = rec.match(l)
    assert m, l
    used = set(m.group(3).split(', ')) if m.group(3) else set()
    if not used <= std: nonstd.append(l)
check(f'every record uses only propext, Classical.choice and Quot.sound (exceptions: {len(nonstd)})', not nonstd)
sKP = set(KP)
newrecs = [l for l in KN if l not in sKP]
newnames = set(expected)
def owner(n):
    best = None
    for d in newnames:
        if n == d or n.startswith(d + '.'):
            if best is None or len(d) > len(best): best = d
    return best
attributed = []; other = []
for l in newrecs:
    n = rec.match(l).group(1)[len('TurmiteLean.Parity.'):]
    (attributed if owner(n) else other).append(n)
cnt = {}
for l in newrecs:
    m = rec.match(l)
    key = m.group(3) if m.group(3) else 'none'
    cnt[key] = cnt.get(key, 0) + 1
selfrecs = [n for n in attributed if n in newnames]
aux = [n for n in attributed if n not in newnames]
eqlemmas = [n for n in other if re.search(r'\.(eq_\d+|eq_def|eq_unfold)$|_simp_\d|\._unfold$|\.congr_simp$', n)]
print(f'new records attributable to the new declarations (themselves or their auxiliaries): {len(attributed)} '
      f'({len(selfrecs)} the declarations themselves, {len(aux)} generated auxiliaries); other new records: {len(other)}')
check('every new declaration has its own kernel record', set(selfrecs) == newnames)
structure_parts = {'mk', 'rec', 'recOn', 'casesOn', 'noConfusion', 'noConfusionType', 'ctorIdx', '_sizeOf_1', '_sizeOf_inst',
                   'mk._flat_ctor', 'mk.inj', 'mk.injEq', 'mk.noConfusion', 'mk.sizeOf_spec'}
inductive_type_parts = {'rec', 'recOn', 'casesOn', 'noConfusion', 'noConfusionType', 'ctorIdx', 'ctorElim',
                        'ctorElimType', '_sizeOf_1', '_sizeOf_inst', 'below', 'brecOn'}
src_all = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in modules}
constructors = {}
for t in src_all.values():
    for im in re.finditer(r'(?m)^inductive (\w+) where\n((?:  .*\n)+)', t):
        constructors[im.group(1)] = tuple(re.findall(r'(?m)^  \| (\w+)', im.group(2)))
print('inductive types and constructors read from the sources:', constructors)
constructor_parts = ('', '.elim', '.inj', '.injEq', '.noConfusion', '.sizeOf_spec')
def classify(n):
    d = owner(n); suf = n[len(d) + 1:]
    if kinds.get(d) == 'structure':
        return 'structure field' if '.' not in suf and not suf.startswith('_') and suf not in structure_parts else (
            'structure (generated by the structure command)' if suf in structure_parts else 'UNEXPECTED')
    if kinds.get(d) == 'inductive':
        if suf in inductive_type_parts or any(suf == c + p for c in constructors.get(d, ()) for p in constructor_parts):
            return 'inductive (generated by the inductive command: recursor, cases, no-confusion, constructor index and eliminator, size-of; the constructors with their eliminator, injectivity, no-confusion and size-of equation)'
        return 'UNEXPECTED'
    if suf in ('_f', '_sunfold', '_unsafe_rec') or re.fullmatch(r'match_\d+(_\d+)*', suf) or re.fullmatch(r'_sparseCasesOn_\d+', suf):
        return 'pattern matching (matcher, structural-recursion and sparse case-analysis auxiliaries of the equation compiler)'
    if re.fullmatch(r'_proof_\d+(_\d+)*', suf):
        return 'abstracted proof term (_proof_n)'
    if re.fullmatch(r'eq_\d+|eq_def|eq_unfold|_unfold', suf) or re.search(r'_simp_\d', suf) or suf == 'congr_simp':
        return 'EQUATION/SIMP RECORD'
    return 'UNEXPECTED'
classes = {}
for n in sorted(aux):
    c = classify(n); classes.setdefault(c, []).append(n)
for c in sorted(classes):
    print(f'  [{len(classes[c])}] {c}')
    for n in classes[c]: print('     auxiliary:', n, '<-', owner(n))
defeqs = classes.get('EQUATION/SIMP RECORD', [])
print('equation/unfolding/simp records of the new definitions:', len(defeqs), sorted(defeqs))
check('no auxiliary of an unexpected kind and no equation/simp record of a new definition',
      'UNEXPECTED' not in classes and not defeqs)
print('equation lemmas of existing definitions among the new records:', len(eqlemmas))
for n in sorted(eqlemmas): print('   equation lemma:', n)
for n in sorted(other): print('   other:', n)
check('no equation lemma of an existing definition, and no unattributed new record', not eqlemmas and not other)
print('axiom sets of the new records:', dict(sorted(cnt.items())))
FREE = 'does not depend on any axioms'; PROP = 'depends on axioms: [propext]'
CLASSICAL = 'depends on axioms: [propext, Classical.choice, Quot.sound]'
operational = {
    'C2Receipt': FREE, 'C2Receipt.mk': FREE, 'C2Receipt.candidate': FREE, 'C2Receipt.outcome': FREE,
    'C2Population': FREE, 'C2Population.observationIncomplete': FREE, 'C2Population.assembled': FREE,
    'C2Population.observation': FREE, 'C2Population.transcript': FREE, 'C2Population.outcomes': FREE,
    'C2Outcome.isDefinitive': FREE, 'C2Outcome.isAcceptedB': FREE, 'C2Outcome.isRejectedB': FREE,
    'C2Outcome.isIncompleteB': FREE, 'C2Outcome.readBound': FREE, 'C2Population.ready': FREE,
    'c2AcceptedPositions': FREE, 'C2Population.acceptedPositions': FREE, 'c2PositionsOf': FREE,
    'C2Population.rejectedPositions': FREE, 'C2Population.incompletePositions': FREE, 'c2TagReads': FREE,
    'C2Population.reads': FREE, 'C2Population.readBound': FREE,
    'c2Receipts': CLASSICAL, 'c2Population': CLASSICAL, 'c2Survey': CLASSICAL}
ctors = ['C2Receipt.mk', 'C2Receipt.candidate', 'C2Receipt.outcome', 'C2Population.observationIncomplete',
         'C2Population.assembled']
line_of = {rec.match(l).group(1)[len('TurmiteLean.Parity.'):]: l.split("' ", 1)[1] for l in KN}
print('operational definitions and data types (the purity list), with their kernel-audit lines:')
for n, exp in operational.items():
    print(f'   {n}: {line_of.get(n)}')
check(f'every operational definition and data type has exactly its expected kernel-audit line ({len(operational)} checked)',
      all(line_of.get(n) == exp for n, exp in operational.items()))
classical = sorted(n for n in operational if line_of.get(n) not in (FREE, PROP))
print('operational definitions depending on Classical.choice or Quot.sound:', classical)
check('exactly c2Receipts, c2Population and c2Survey (the three boundary users) depend on Classical.choice/Quot.sound',
      classical == ['c2Population', 'c2Receipts', 'c2Survey'])
free = [n for n, exp in operational.items() if exp == FREE]; prop = [n for n, exp in operational.items() if exp == PROP]
print(f'does not depend on any axioms: {len(free)} {free}')
print(f'depends on [propext] only: {len(prop)} {prop}')
reviewed = {'c2Compare': CLASSICAL, 'c2ReadsOf': CLASSICAL, 'observation': CLASSICAL, 'blankReplay': PROP,
            'tableOfSnapshot': FREE, 'traceCountOne': FREE, 'C2Outcome.reads': FREE, 'Observation.transcript': FREE}
print('reviewed constants read by the boundary users, with their kernel-audit lines (unchanged, prior evidence):')
for n, exp in reviewed.items(): print(f'   {n}: {line_of.get(n)}')
check('the reviewed constants read carry their reviewed lines: c2Compare, c2ReadsOf, observation classical (the M1 '
      'boundary and the reviewed observer), blankReplay [propext], tableOfSnapshot, traceCountOne, C2Outcome.reads and '
      'Observation.transcript none', all(line_of.get(n) == exp for n, exp in reviewed.items()))
op_aux = {n: line_of[n] for n in aux if owner(n) in operational}
print('auxiliaries of the operational definitions:', op_aux)
check('every auxiliary of a finite-layer (non-boundary) operational definition depends on no axioms or on propext only',
      all(v in (FREE, PROP) for n, v in op_aux.items() if owner(n) not in ('c2Receipts', 'c2Population', 'c2Survey')))
check('no abstracted proof (_proof_n) belongs to an operational definition',
      not [n for n in op_aux if '_proof_' in n])
check('the propext-carrying auxiliaries of the operational data types are exactly their generated injectivity theorems (.injEq)',
      sorted(n for n, v in op_aux.items() if v == PROP and kinds.get(owner(n)) in ('structure', 'inductive'))
      == sorted(n for n in op_aux if n.endswith('.injEq')))
statement_side = ['C2Population.times', 'C2Population.tables']
print('statement-side provenance projections (used in theorem statements only), with their kernel-audit lines:')
for n in statement_side: print(f'   {n}: {line_of.get(n)}')
check('the statement-side projections depend on no axioms', all(line_of.get(n) == FREE for n in statement_side))
check('the operational, statement-side and theorem declarations partition the new declarations',
      (set(operational) - set(ctors)) | set(statement_side) == {n for n in newnames if kinds[n] in ('def', 'structure', 'inductive')}
      and {n for n in newnames if kinds[n] not in ('def', 'structure', 'inductive')} == {n for n in newnames if kinds[n] == 'theorem'})
# the docstring-only edit of C2Core.lean changed no statement and no record
core_names, _ = module_names([root/'TurmiteLean/Parity/C2Core.lean'])
core_same_stmt = [n for n in core_names if n in P and N.get(n) == P[n]]
KPd = {rec.match(l).group(1): l for l in KP}; KNd = {rec.match(l).group(1): l for l in KN}
core_rec_keys = [k for k in KPd if any(k == 'TurmiteLean.Parity.' + n or k.startswith('TurmiteLean.Parity.' + n + '.') for n in core_names)]
core_rec_same = [k for k in core_rec_keys if KNd.get(k) == KPd[k]]
print(f'C2Core.lean (docstrings edited as text): {len(core_names)} declarations, printed statements identical to the prior '
      f'evidence: {len(core_same_stmt)}; kernel records of these declarations and their auxiliaries: {len(core_rec_keys)}, '
      f'identical: {len(core_rec_same)}')
check('every C2Core.lean declaration keeps its printed statement and every one of its kernel records (the docstring '
      'edit changed no statement)', len(core_same_stmt) == len(core_names) and len(core_rec_same) == len(core_rec_keys)
      and core_names)
g = 'c2ReadsPi_pi_guarded'
print(f'{g} (prior):', P.get(g, 'ABSENT').replace(chr(10), ' '))
print(f'{g} (new):  ', N.get(g, 'ABSENT').replace(chr(10), ' '))
print(f'{g} record (prior/new):', KPd.get('TurmiteLean.Parity.' + g), '/', KNd.get('TurmiteLean.Parity.' + g))
check(f'{g} is present with its OLD printed statement and its old kernel record (kept unchanged)',
      g in P and N.get(g) == P[g] and KNd.get('TurmiteLean.Parity.' + g) == KPd.get('TurmiteLean.Parity.' + g))
print('ALL INCLUSION CHECKS PASSED' if ok else 'SOME INCLUSION CHECK FAILED')
sys.exit(0 if ok else 1)
