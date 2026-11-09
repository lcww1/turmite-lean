"""Inclusion checks of the m6-c2-labels evidence against the m6-c2-population evidence (reads repository files only).
Adapted from docs/m6_c2_population_evidence/inclusion_check.py: prior := m6_c2_population, new := m6_c2_labels, the
four new modules (C2Labels, C2LabelHistory, C2LabelCorrespondence, C2LabelDetermination). Equation lemmas minted for
existing definitions are listed separately (expected: none); equation/unfolding/simp records of the new definitions,
if any, are listed among the auxiliaries and counted (expected: none). Every new record is attributed to the new
declaration it belongs to and classified by the generator that produced it (the inductive command for
C2LabelReadout, pattern matching (matchers, structural recursion) and abstracted proofs). The operational definitions
of the label readout are checked against the exact expected kernel-audit lines: the finite label layer (the bit
conversion, the receipt label, the tagged contributions, the canonical label set, the readout type with its
constructors and projections, the inner contributions and the gated inner readout) depends on no axioms; exactly the
one boundary user c2LabelSurvey depends on [propext, Classical.choice, Quot.sound], through the reviewed c2Survey.
The statement-side predicates (C2LabelReadout.IsComplete, C2LabelReadout.HasLabel) are reported with their audit
lines. Every verdict is collected in one flag and the script ends with sys.exit(0 if ok else 1), so a failed check
returns a nonzero exit status (parsing errors still stop it with an exception, also nonzero). The root is the
repository unless the environment variable INCLUSION_ROOT names another (used only for a scratch dry run and for the
failure test)."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('INCLUSION_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
prior_dir = root/'docs/m6_c2_population_evidence'
new_dir = root/'docs/m6_c2_labels_evidence'
modules = ('C2Labels', 'C2LabelHistory', 'C2LabelCorrespondence', 'C2LabelDetermination')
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
    if kinds.get(d) == 'inductive':
        if suf in inductive_type_parts or any(suf == c + p for c in constructors.get(d, ()) for p in constructor_parts):
            return 'inductive (generated by the inductive command: recursor, cases, no-confusion, constructor index and eliminator, size-of; the constructors with their eliminator, injectivity, no-confusion and size-of equation)'
        if re.fullmatch(r'[a-zA-Z]\w*\.match_\d+(_\d+)*', suf):
            return 'pattern matching (matcher, structural-recursion and sparse case-analysis auxiliaries of the equation compiler)'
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
    'parityOfBit': FREE, 'C2Receipt.label': FREE, 'c2AcceptedLabels': FREE, 'c2LabelSet': FREE,
    'C2LabelReadout': FREE, 'C2LabelReadout.incomplete': FREE, 'C2LabelReadout.complete': FREE,
    'C2LabelReadout.population': FREE, 'C2LabelReadout.transcript': FREE, 'C2LabelReadout.reads': FREE,
    'C2LabelReadout.readBound': FREE, 'C2LabelReadout.isComplete': FREE, 'C2LabelReadout.contributions': FREE,
    'C2LabelReadout.labels': FREE, 'c2Contributions': FREE, 'c2LabelReadout': FREE,
    'c2LabelSurvey': CLASSICAL}
ctors = ['C2LabelReadout.incomplete', 'C2LabelReadout.complete']
line_of = {rec.match(l).group(1)[len('TurmiteLean.Parity.'):]: l.split("' ", 1)[1] for l in KN}
print('operational definitions and data types (the purity list), with their kernel-audit lines:')
for n, exp in operational.items():
    print(f'   {n}: {line_of.get(n)}')
check(f'every operational definition and data type has exactly its expected kernel-audit line ({len(operational)} checked)',
      all(line_of.get(n) == exp for n, exp in operational.items()))
classical = sorted(n for n in operational if line_of.get(n) not in (FREE, PROP))
print('operational definitions depending on Classical.choice or Quot.sound:', classical)
check('exactly c2LabelSurvey (the one boundary user) depends on Classical.choice/Quot.sound', classical == ['c2LabelSurvey'])
free = [n for n, exp in operational.items() if line_of.get(n) == FREE]
prop = [n for n in operational if line_of.get(n) == PROP]
print(f'does not depend on any axioms: {len(free)} {free}')
print(f'depends on [propext] only: {len(prop)} {prop}')
check('no finite-layer operational definition depends on any axiom (propext included)', len(free) == len(operational) - 1 and not prop)
reviewed = {'c2Survey': CLASSICAL, 'c2Compare': CLASSICAL, 'c2ReadsOf': CLASSICAL, 'observation': CLASSICAL,
            'blankReplay': PROP, 'tableFossilPipeline': PROP, 'blankReplayParity': FREE, 'C2Population.ready': FREE,
            'C2Outcome.isAcceptedB': FREE, 'C2Receipt.candidate': FREE, 'C2Receipt.outcome': FREE,
            'C2Population.transcript': FREE, 'C2Population.reads': FREE, 'C2Population.readBound': FREE,
            'C2Population.acceptedPositions': FREE, 'c2AcceptedPositions': FREE}
print('reviewed constants read by the new definitions, with their kernel-audit lines (unchanged, prior evidence):')
for n, exp in reviewed.items(): print(f'   {n}: {line_of.get(n)}')
check('the reviewed constants read carry their reviewed lines: c2Survey, c2Compare, c2ReadsOf, observation classical (the '
      'reviewed boundary users), blankReplay and tableFossilPipeline [propext], the decoder blankReplayParity, readiness, '
      'the acceptance test, the receipt fields and the population projections none', all(line_of.get(n) == exp for n, exp in reviewed.items()))
op_aux = {n: line_of[n] for n in aux if owner(n) in operational}
print('auxiliaries of the operational definitions:', op_aux)
check('every auxiliary of a finite-layer operational definition depends on no axioms, except the generated injectivity '
      'theorems (.injEq) of the readout constructors, which depend on [propext] only',
      all((v == FREE) or (v == PROP and n.endswith('.injEq')) for n, v in op_aux.items() if owner(n) != 'c2LabelSurvey'))
op_proofs = sorted(n for n in op_aux if '_proof_' in n)
print('abstracted proofs (_proof_n) belonging to operational definitions:', op_proofs, [op_aux[n] for n in op_proofs])
check('the only abstracted proofs of operational definitions are the two Fin 2 bound proofs of parityOfBit (reused by '
      'c2LabelSet), axiom-free', op_proofs == ['parityOfBit._proof_1', 'parityOfBit._proof_2']
      and all(op_aux[n] == FREE for n in op_proofs))
statement_side = ['C2LabelReadout.IsComplete', 'C2LabelReadout.HasLabel']
print('statement-side predicates (Prop-valued, used in theorem statements), with their kernel-audit lines:')
for n in statement_side: print(f'   {n}: {line_of.get(n)}')
check('the statement-side predicates depend on no axioms', all(line_of.get(n) == FREE for n in statement_side))
check('the operational, statement-side and theorem declarations partition the new declarations',
      (set(operational) - set(ctors)) | set(statement_side) == {n for n in newnames if kinds[n] in ('def', 'structure', 'inductive')}
      and {n for n in newnames if kinds[n] not in ('def', 'structure', 'inductive')} == {n for n in newnames if kinds[n] == 'theorem'})
print('ALL INCLUSION CHECKS PASSED' if ok else 'SOME INCLUSION CHECK FAILED')
sys.exit(0 if ok else 1)
