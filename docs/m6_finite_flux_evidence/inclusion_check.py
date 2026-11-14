"""Inclusion checks of the m6-finite-flux evidence against the m6-confined-duration evidence (reads repository files
only). Adapted from docs/m6_confined_duration_evidence/inclusion_check.py: prior := m6_confined_duration,
new := m6_finite_flux, the five new modules (VisitFlux, VisitFluxSymbols, VisitFluxRuns, VisitFluxAxis,
VisitFluxHistory). Checked: every prior named signature is present and unchanged; the added signatures are exactly
the new modules' declarations (counted per module and kind); every prior kernel record is present with an identical
line; every new record is attributed to a new declaration or to one of its generated auxiliaries (all listed and
classified by kind); no new record carries an existing name (in particular no equation, unfolding or simp record of
an existing definition); every axiom set is within {propext, Classical.choice, Quot.sound}. Added for this
milestone: the number of abstracted proof terms (_proof_1_k) of each new declaration is compared with the number of
`omega` goals in its proof source (a `cases s <;> omega` over the four sides counts four goals), which traces every
auxiliary to the proof lines that minted it. The four new definitions (alternatingSum, blankVisitTotal,
MaximalColumnRun, MaximalRowRun) are listed with their kernel-audit lines. Every verdict is collected in one flag and
the script ends with sys.exit(0 if ok else 1). The root is the repository unless the environment variable
INCLUSION_ROOT names another (used only for a scratch dry run and for the failure test)."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('INCLUSION_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
prior_dir = root/'docs/m6_confined_duration_evidence'
new_dir = root/'docs/m6_finite_flux_evidence'
modules = ('VisitFlux', 'VisitFluxSymbols', 'VisitFluxRuns', 'VisitFluxAxis', 'VisitFluxHistory')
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
declaration = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
def strip_comments(s):
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)
def module_names(path):
    names, kinds, scopes, omegas = [], {}, [], {}
    src = path.read_text(encoding='utf-8')
    code = strip_comments(src).split('\n')
    cur = None
    for line, cline in zip(src.splitlines(), code):
        ns = re.match(r"^namespace\s+([\w.]+)\s*$", line); sec = re.match(r"^section(?:\s+([\w.]+))?\s*$", line)
        end = re.match(r"^end(?:\s+[\w.]+)?\s*$", line)
        if ns: scopes.append(('namespace', ns.group(1)))
        elif sec: scopes.append(('section', sec.group(1)))
        elif end: scopes.pop(); cur = None
        elif (d := declaration.match(line)):
            full = '.'.join([n for k, n in scopes if k == 'namespace'] + [d.group(2)])
            assert full.startswith('TurmiteLean.Parity.'), full
            short = full[len('TurmiteLean.Parity.'):]
            names.append(short); kinds[short] = d.group(1); cur = short; omegas[short] = 0
        if cur is not None and cline is not None:
            k = len(re.findall(r'\bomega\b', cline))
            if re.search(r'\bcases s <;> omega\b', cline):
                k += 3
            omegas[cur] += k
    assert not scopes, path
    return names, kinds, omegas
per = {}; kinds = {}; omegas = {}; expected_list = []
for m in modules:
    nm, kd, om = module_names(root/f'TurmiteLean/Parity/{m}.lean')
    expected_list += nm; kinds.update(kd); omegas.update(om)
    kk = {}
    for n in nm: kk[kd[n]] = kk.get(kd[n], 0) + 1
    per[m] = (len(nm), dict(sorted(kk.items())))
expected = sorted(expected_list)
assert len(expected) == len(set(expected))
print(f'prior named signatures: {len(P)}; regenerated: {len(N)}; prior missing: {len(missing)}; prior changed: {len(changed)}; added: {len(added)}')
check('the prior evidence has 6140 named signatures', len(P) == 6140)
check('every prior named signature is present and unchanged', not missing and not changed)
check(f"added == the new modules' declarations ({len(expected)} expected)", added == expected)
print('added declarations per module (count, kinds):', per)
bad_words = [l for l in (new_dir/'theorem_statements.txt').read_text(encoding='utf-8').splitlines() if re.search(r'error|warning', l, re.I)]
check(f'statement lines containing error/warning: {len(bad_words)}', not bad_words)
KP = (prior_dir/'kernel_axiom_audit.txt').read_text(encoding='utf-8').splitlines()
KN = (new_dir/'kernel_axiom_audit.txt').read_text(encoding='utf-8').splitlines()
check('the prior evidence has 10799 kernel records', len(KP) == 10799)
rec = re.compile(r"^'(TurmiteLean\.Parity\.\S+)' (does not depend on any axioms|depends on axioms: \[(.*)\])$")
check('every regenerated record line is a well-formed record', all(rec.match(l) for l in KN))
sKN = set(KN); sKP = set(KP)
kmissing = [l for l in KP if l not in sKN]
print(f'prior kernel records: {len(KP)}; regenerated: {len(KN)}; prior missing or changed (whole line compared): {len(kmissing)}; new records: {len(KN) - len(KP)}')
check('every prior kernel record is present with an identical line', not kmissing)
pnames = {rec.match(l).group(1) for l in KP}
nnames = [rec.match(l).group(1) for l in KN]
check('no record name occurs twice in the regenerated audit', len(nnames) == len(set(nnames)))
std = {'propext', 'Classical.choice', 'Quot.sound'}
nonstd = [l for l in KN if rec.match(l).group(3) and not set(rec.match(l).group(3).split(', ')) <= std]
check(f'every record uses only propext, Classical.choice and Quot.sound (exceptions: {len(nonstd)})', not nonstd)
newrecs = [l for l in KN if l not in sKP]
newnames = set(expected)
def owner(n):
    best = None
    for d in newnames:
        if n == d or n.startswith(d + '.') or n.startswith(d + '_'):
            if best is None or len(d) > len(best): best = d
    return best
existing_name_recs = [l for l in newrecs if rec.match(l).group(1) in pnames]
check('no new record carries the name of a prior record (an existing name)', not existing_name_recs)
attributed, other = [], []
for l in newrecs:
    n = rec.match(l).group(1)[len('TurmiteLean.Parity.'):]
    (attributed if owner(n) else other).append(n)
selfrecs = sorted(n for n in attributed if n in newnames)
aux = sorted(n for n in attributed if n not in newnames)
print(f'new records: {len(newrecs)} = {len(selfrecs)} new declarations + {len(aux)} generated auxiliaries; unattributed: {len(other)}')
check('every new declaration has its own kernel record', set(selfrecs) == newnames)
def classify(n):
    d = owner(n); suf = n[len(d) + 1:]
    if re.fullmatch(r'_proof_\d+(_\d+)*', suf): return 'abstracted proof term (_proof_n)'
    if suf in ('_f', '_sunfold', '_unsafe_rec') or re.fullmatch(r'match_\d+(_\d+)*', suf) or re.fullmatch(r'_sparseCasesOn_\d+', suf):
        return 'pattern matching auxiliary'
    if re.fullmatch(r'eq_\d+|eq_def|eq_unfold|_unfold', suf) or re.search(r'_simp_\d', suf) or suf == 'congr_simp':
        return 'EQUATION/SIMP RECORD'
    return 'UNEXPECTED'
classes = {}
for n in aux: classes.setdefault(classify(n), []).append(n)
for c in sorted(classes):
    print(f'  [{len(classes[c])}] {c}')
    for n in classes[c]: print('     auxiliary:', n, '<-', owner(n))
check('no auxiliary of an unexpected kind and no equation/simp record of a new definition',
      'UNEXPECTED' not in classes and 'EQUATION/SIMP RECORD' not in classes and 'pattern matching auxiliary' not in classes)
eqlemmas = [n for n in other if re.search(r'\.(eq_\d+|eq_def|eq_unfold)$|_simp_\d|\._unfold$|\.congr_simp$', n)]
print('equation/simp records of existing definitions among the new records:', len(eqlemmas), eqlemmas)
for n in other: print('   other (unattributed):', n)
check('no equation lemma of an existing definition and no unattributed new record', not eqlemmas and not other)
auxcount = {}
for n in aux: auxcount[owner(n)] = auxcount.get(owner(n), 0) + 1
mism = [(d, omegas.get(d, 0), auxcount.get(d, 0)) for d in sorted(newnames) if omegas.get(d, 0) != auxcount.get(d, 0)]
print('omega goals per declaration (source) vs abstracted proof terms (audit), declarations with any:',
      [(d, omegas.get(d, 0), auxcount.get(d, 0)) for d in sorted(newnames) if omegas.get(d, 0) or auxcount.get(d, 0)])
check(f'each new declaration has exactly one abstracted proof term per omega goal of its proof (mismatches: {mism})', not mism)
cnt = {}
for l in newrecs:
    k = rec.match(l).group(3) or 'none'; cnt[k] = cnt.get(k, 0) + 1
print('axiom sets of the new records:', dict(sorted(cnt.items())))
line_of = {rec.match(l).group(1)[len('TurmiteLean.Parity.'):]: l.split("' ", 1)[1] for l in KN}
print('kernel-audit lines of the new declarations:')
for n in sorted(newnames): print(f'   [{kinds[n]}] {n}: {line_of.get(n)}')
defs = sorted(n for n in newnames if kinds[n] == 'def')
check(f'the new definitions are exactly MaximalColumnRun, MaximalRowRun, alternatingSum, blankVisitTotal ({defs})',
      defs == ['MaximalColumnRun', 'MaximalRowRun', 'alternatingSum', 'blankVisitTotal'])
check('every new theorem record is within {propext, Classical.choice, Quot.sound}',
      all(kinds[n] != 'theorem' or (rec.match("'TurmiteLean.Parity." + n + "' " + line_of[n]).group(3) or '') == ''
          or set(rec.match("'TurmiteLean.Parity." + n + "' " + line_of[n]).group(3).split(', ')) <= std for n in newnames))
print('ALL INCLUSION CHECKS PASSED' if ok else 'SOME INCLUSION CHECK FAILED')
sys.exit(0 if ok else 1)
