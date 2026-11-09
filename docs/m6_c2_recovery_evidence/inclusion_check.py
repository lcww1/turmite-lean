"""Inclusion checks of the m6-c2-recovery evidence against the m6-c2-labels evidence (reads repository files only).
Adapted from docs/m6_c2_labels_evidence/inclusion_check.py: prior := m6_c2_labels, new := m6_c2_recovery, the five
new modules (C2Selector, C2Search, C2SearchAccount, C2SearchCorrectness, C2RecoveryEquivalence). Equation lemmas
minted for existing definitions are listed separately (expected: none); equation/unfolding/simp records of the new
definitions, if any, are listed among the auxiliaries and counted (expected: none). Every new record is attributed to
the new declaration it belongs to and classified by the generator that produced it (the structure command for
C2Recovery and C2SearchAttempt, the inductive command for C2SearchResult, pattern matching (matchers, structural
recursion) and abstracted proofs). The operational definitions are checked against the exact expected kernel-audit
lines: the finite layer (the singleton selector, the recovery record with its field and projections, the attempt
record with its fields, the search-result type with its constructors and projections, the whole-search transcript,
read account and read bound) depends on no axioms; exactly the two boundary users c2Recover and c2LabelSearch depend
on [propext, Classical.choice, Quot.sound], through the reviewed c2LabelSurvey. The statement-side declarations
(C2SearchResult.IsFound, axiom-free, and C2EventualRecovery, classical through c2Recover and historyParity) are
reported with their audit lines. Every verdict is collected in one flag and the script ends with
sys.exit(0 if ok else 1), so a failed check returns a nonzero exit status (parsing errors still stop it with an
exception, also nonzero). The root is the repository unless the environment variable INCLUSION_ROOT names another
(used only for a scratch dry run and for the failure test)."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('INCLUSION_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
prior_dir = root/'docs/m6_c2_labels_evidence'
new_dir = root/'docs/m6_c2_recovery_evidence'
modules = ('C2Selector', 'C2Search', 'C2SearchAccount', 'C2SearchCorrectness', 'C2RecoveryEquivalence')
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
check('the prior evidence has 5919 named signatures', len(P) == 5919)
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
check('the prior evidence has 10442 kernel records', len(KP) == 10442)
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
type_parts = {'rec', 'recOn', 'casesOn', 'noConfusion', 'noConfusionType', 'ctorIdx', 'ctorElim', 'ctorElimType',
              '_sizeOf_1', '_sizeOf_inst', 'below', 'brecOn'}
src_all = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in modules}
constructors = {}; fields = {}
for t in src_all.values():
    for im in re.finditer(r'(?m)^inductive (\w+) where\n((?:  .*\n)+)', t):
        constructors[im.group(1)] = tuple(re.findall(r'(?m)^  \| (\w+)', im.group(2)))
    for sm in re.finditer(r'(?m)^structure (\w+) where\n((?:  .*\n)+)', t):
        constructors[sm.group(1)] = ('mk',)
        fields[sm.group(1)] = tuple(re.findall(r'(?m)^  (\w+) :', sm.group(2)))
print('inductive and structure types read from the sources (constructors):', constructors, '; structure fields:', fields)
constructor_parts = ('', '.elim', '.inj', '.injEq', '.noConfusion', '.sizeOf_spec', '._flat_ctor')
MATCH = 'pattern matching (matcher, structural-recursion and sparse case-analysis auxiliaries of the equation compiler)'
def classify(n):
    d = owner(n); suf = n[len(d) + 1:]
    if kinds.get(d) in ('inductive', 'structure'):
        if suf in type_parts or any(suf == c + p for c in constructors.get(d, ()) for p in constructor_parts):
            return ('type (generated by the inductive/structure command: recursor, cases, no-confusion, constructor index '
                    'and eliminator, size-of; the constructors with their eliminator, injectivity, no-confusion, flat '
                    'constructor and size-of equation)')
        if suf in fields.get(d, ()):
            return 'structure field projection'
        return 'UNEXPECTED'
    if suf in ('_f', '_sunfold', '_unsafe_rec') or re.fullmatch(r'match_\d+(_\d+)*', suf) or re.fullmatch(r'_sparseCasesOn_\d+', suf):
        return MATCH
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
finite = ['C2LabelReadout.selectSingleton', 'C2Recovery', 'C2Recovery.mk', 'C2Recovery.readout', 'C2Recovery.answer',
          'C2Recovery.transcript', 'C2Recovery.reads', 'C2Recovery.readBound', 'C2SearchAttempt', 'C2SearchAttempt.mk',
          'C2SearchAttempt.fuel', 'C2SearchAttempt.readout', 'C2SearchResult', 'C2SearchResult.exhausted',
          'C2SearchResult.found', 'C2SearchResult.attempts', 'C2SearchResult.isFound', 'C2SearchResult.stopFuel',
          'C2SearchResult.result', 'C2SearchResult.transcript', 'C2SearchResult.reads', 'C2SearchResult.readBound']
boundary = ['c2Recover', 'c2LabelSearch']
operational = {**{n: FREE for n in finite}, **{n: CLASSICAL for n in boundary}}
generated_in_list = {'C2Recovery.mk', 'C2Recovery.readout', 'C2SearchAttempt.mk', 'C2SearchAttempt.fuel',
                     'C2SearchAttempt.readout', 'C2SearchResult.exhausted', 'C2SearchResult.found'}
line_of = {rec.match(l).group(1)[len('TurmiteLean.Parity.'):]: l.split("' ", 1)[1] for l in KN}
print('operational definitions and data types (the purity list), with their kernel-audit lines:')
for n, exp in operational.items():
    print(f'   {n}: {line_of.get(n)}')
check(f'every operational definition and data type has exactly its expected kernel-audit line ({len(operational)} checked)',
      all(line_of.get(n) == exp for n, exp in operational.items()))
classical = sorted(n for n in operational if line_of.get(n) not in (FREE, PROP))
print('operational definitions depending on Classical.choice or Quot.sound:', classical)
check('exactly c2Recover and c2LabelSearch (the two boundary users) depend on Classical.choice/Quot.sound',
      classical == sorted(boundary))
free = [n for n in finite if line_of.get(n) == FREE]
prop = [n for n in operational if line_of.get(n) == PROP]
print(f'does not depend on any axioms: {len(free)} {free}')
print(f'depends on [propext] only: {len(prop)} {prop}')
check('no finite-layer operational definition depends on any axiom (propext included)', len(free) == len(finite) and not prop)
reviewed = {'c2LabelSurvey': CLASSICAL, 'c2Survey': CLASSICAL, 'observation': CLASSICAL, 'C2LabelReadout': FREE,
            'C2LabelReadout.isComplete': FREE, 'C2LabelReadout.labels': FREE, 'C2LabelReadout.transcript': FREE,
            'C2LabelReadout.reads': FREE, 'C2LabelReadout.readBound': FREE, 'C2LabelReadout.IsComplete': FREE,
            'C2LabelReadout.HasLabel': FREE}
KPl = {rec.match(l).group(1)[len('TurmiteLean.Parity.'):]: l.split("' ", 1)[1] for l in KP}
print('reviewed constants read by the new definitions, with their kernel-audit lines:')
for n, exp in reviewed.items(): print(f'   {n}: {line_of.get(n)} (prior: {KPl.get(n)})')
check('the reviewed constants read carry their reviewed lines, identical to the prior evidence (c2LabelSurvey, c2Survey, '
      'observation classical; the readout type, its completion tests, labels, transcript, read account, read bound and '
      'HasLabel none)', all(line_of.get(n) == exp == KPl.get(n) for n, exp in reviewed.items()))
op_aux = {n: line_of[n] for n in aux if owner(n) in operational}
print('auxiliaries of the operational definitions:', op_aux)
check('every auxiliary of a finite-layer operational definition depends on no axioms, except the generated injectivity '
      'theorems (.injEq) of the constructors, which depend on [propext] only',
      all((v == FREE) or (v == PROP and n.endswith('.injEq')) for n, v in op_aux.items() if owner(n) not in boundary))
bnd_aux = {n: v for n, v in op_aux.items() if owner(n) in boundary}
print('auxiliaries of the boundary users:', bnd_aux)
check('the auxiliaries of the boundary users are pattern-matching auxiliaries only (matchers none; the structural-'
      'recursion functional and smart unfolding classical, through c2LabelSurvey)',
      all(classify(n) == MATCH for n in bnd_aux) and all((v == FREE) == bool(re.search(r'\.match_\d+$', n)) for n, v in bnd_aux.items())
      and all(v in (FREE, CLASSICAL) for v in bnd_aux.values()))
op_proofs = sorted(n for n in op_aux if '_proof_' in n)
check('no abstracted proof term belongs to an operational definition', not op_proofs)
statement_side = {'C2SearchResult.IsFound': FREE, 'C2EventualRecovery': CLASSICAL}
print('statement-side declarations, with their kernel-audit lines:')
for n, exp in statement_side.items(): print(f'   {n}: {line_of.get(n)}')
check('the statement-side declarations: C2SearchResult.IsFound depends on no axioms; C2EventualRecovery (a Prop) on '
      '[propext, Classical.choice, Quot.sound] through c2Recover and historyParity',
      all(line_of.get(n) == exp for n, exp in statement_side.items()))
check('the operational, statement-side and theorem declarations partition the new declarations',
      (set(operational) - generated_in_list) | set(statement_side) == {n for n in newnames if kinds[n] in ('def', 'structure', 'inductive')}
      and {n for n in newnames if kinds[n] not in ('def', 'structure', 'inductive')} == {n for n in newnames if kinds[n] == 'theorem'})
print('ALL INCLUSION CHECKS PASSED' if ok else 'SOME INCLUSION CHECK FAILED')
sys.exit(0 if ok else 1)
