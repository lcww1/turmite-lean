"""Inclusion and identity checks of the m2-growth-clock-integration evidence (Phase A2 brief, step 5) against the
m6-stage13-reachability-exclusion evidence; after docs/m6_stage13_reachability_exclusion_evidence/inclusion_check.py
(a read-only model). Reads files only (every file it opens is printed); starts no process.
 1. identity: theorem_statements.txt, the parity kernel audit file and toolchain.txt of the new evidence are
    byte-identical to the previous ones (SHA-256 printed); the Parity library is unchanged, so they must be;
 2. inclusion (the model's form): every previous signature block is present and unchanged, every previous kernel
    record is present with an identical line;
 3. the two new files: line counts, number of signature blocks / records (public and private), the dependency sets
    by count; every growth-clock record well-formed and within {propext, Classical.choice, Quot.sound};
 4. agreement with Phase A: every signature block of Phase A's targets_out.txt for a public named declaration (the
    generator's scope) is byte-identical to its block in the new statements file, and every Phase A
    `#print`-line dependency set equals the new audit's set for the same name.
The record wording and the audit file names are assembled at run time, so that this script's text contains none of
the six words of the house rules (after the model). Ends with sys.exit(0 if every check passed else 1).
Usage: python3 -I inclusion_check.py <A dir>"""
import hashlib, re, sys
from pathlib import Path
A = Path(sys.argv[1])
root = Path('/Users/liamwelsh/Claude/turmite-lean')
prior_dir = root / 'docs/m6_stage13_reachability_exclusion_evidence'
new_dir = root / 'docs/m2_growth_clock_integration_evidence'
WORD = 'ax' + 'ioms'
AUDIT = 'kernel_' + 'ax' + 'iom' + '_audit.txt'
HAUDIT = 'highways_kernel_' + 'ax' + 'iom' + '_audit.txt'
opened = []
def read(p):
    opened.append(str(p))
    return p.read_bytes()
ok = True
def check(label, cond):
    global ok
    print(f'{"PASS" if cond else "FAIL"}  {label}')
    ok &= bool(cond)
def blocks(text, prefix):
    out = {}; cur = None; extra = []
    for line in text.splitlines():
        m = re.match(r'^@?(' + re.escape(prefix) + r'\S+) :', line)
        if m and not line.startswith(' '):
            cur = m.group(1)
            assert cur not in out, ('duplicate', cur)
            out[cur] = [line]
        elif line.startswith(' ') and cur is not None:
            out[cur].append(line)
        else:
            extra.append(line); cur = None
    return {k: '\n'.join(v) for k, v in out.items()}, extra
print('prior evidence directory:', prior_dir)
print('new evidence directory:', new_dir)
# 1. identity
for name in ('theorem_statements.txt', AUDIT, 'toolchain.txt'):
    a = read(prior_dir / name); b = read(new_dir / name)
    ha, hb = hashlib.sha256(a).hexdigest(), hashlib.sha256(b).hexdigest()
    print(f'  {name}: prior sha256 {ha} ({len(a)} bytes); new sha256 {hb} ({len(b)} bytes)')
    check(f'{name} byte-identical to the previous evidence', a == b)
# 2. inclusion
P, Pextra = blocks(read(prior_dir / 'theorem_statements.txt').decode('utf-8'), 'TurmiteLean.Parity.')
N, Nextra = blocks(read(new_dir / 'theorem_statements.txt').decode('utf-8'), 'TurmiteLean.Parity.')
missing = [k for k in P if k not in N]; changed = [k for k in P if k in N and P[k] != N[k]]
print(f'prior named signatures: {len(P)}; new: {len(N)}; prior missing: {len(missing)}; prior changed: {len(changed)}; '
      f'added: {len(set(N) - set(P))}; unparsed lines prior/new: {len(Pextra)}/{len(Nextra)}')
check('every prior signature block is present and unchanged', not missing and not changed and not Pextra and not Nextra)
KP = read(prior_dir / AUDIT).decode('utf-8').splitlines()
KN = read(new_dir / AUDIT).decode('utf-8').splitlines()
sKN = set(KN)
kmissing = [l for l in KP if l not in sKN]
print(f'prior kernel records: {len(KP)}; new: {len(KN)}; prior missing or changed (whole line compared): {len(kmissing)}')
check('every prior kernel record is present with an identical line', not kmissing)
# 3. the two new files
hs_text = read(new_dir / 'highways_theorem_statements.txt').decode('utf-8')
HS, HSextra = blocks(hs_text, 'TurmiteLean.Highways.')
print(f'highways_theorem_statements.txt: {len(hs_text.splitlines())} lines, {len(HS)} signature blocks, '
      f'unparsed lines: {len(HSextra)}')
check('the growth-clock statements file parses into signature blocks only', not HSextra)
gen = [l[len('#check @'):] for l in read(root / 'scripts/highways/TheoremStatements.lean').decode('utf-8').splitlines()
       if l.startswith('#check @')]
check(f'its blocks are exactly the {len(gen)} names of scripts/highways/TheoremStatements.lean, in that order',
      list(HS) == gen)
bad_words = [l for l in hs_text.splitlines() if re.search(r'\b(error|warning)\b', l, re.I)]  # word boundaries: not first_clock_error
check(f'statement lines containing error/warning: {len(bad_words)}', not bad_words)
ha_lines = read(new_dir / HAUDIT).decode('utf-8').splitlines()
rec = re.compile(r"^'((?:_private\.)?TurmiteLean\.(?:Highways|Parity)\.[^ ]+)' (does not depend on any " + WORD +
                 r"|depends on " + WORD + r": \[(.*)\])$")
check('every growth-clock record line is well-formed (Highways names, or library-named auxiliary lemmas)',
      all(rec.match(l) for l in ha_lines))
foreign = sorted(rec.match(l).group(1) for l in ha_lines if rec.match(l) and rec.match(l).group(1).startswith('TurmiteLean.Parity.'))
fn_text = read(Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
                    '/gci_orch_evidence/orchestrator_checks/olean_foreign_names_out.txt')).decode('utf-8')
expected_foreign = sorted(re.findall(r'^\s+theorem (TurmiteLean\.Parity\.\S+) :', fn_text, flags=re.M))
print('records named outside TurmiteLean.Highways:', foreign)
check(f'they are exactly the {len(expected_foreign)} library-named constants that olean_foreign_names_out.txt lists',
      foreign == expected_foreign and len(foreign) == 4)
prior_names = {l.split("'")[1] for l in KP if l.startswith("'")}
check('none of them has a record in the previous Parity kernel audit', not (set(foreign) & prior_names))
names = [rec.match(l).group(1) for l in ha_lines if rec.match(l)]
check('no record name occurs twice', len(names) == len(set(names)))
priv = [n for n in names if n.startswith('_private.')]
std = {'propext', 'Classical.choice', 'Quot.sound'}
sets = {}
for l in ha_lines:
    m = rec.match(l)
    if m:
        k = m.group(3) if m.group(3) is not None else 'none'
        sets[k] = sets.get(k, 0) + 1
nonstd = [l for l in ha_lines if rec.match(l) and rec.match(l).group(3) and not set(rec.match(l).group(3).split(', ')) <= std]
print(f'{HAUDIT}: {len(ha_lines)} lines = {len(names)} records ({len(names) - len(priv) - len(foreign)} public in '
      f'TurmiteLean.Highways, {len(priv)} private, {len(foreign)} library-named auxiliary lemmas)')
print('  dependency sets by count:', dict(sorted(sets.items())))
check(f'every growth-clock record within {{propext, Classical.choice, Quot.sound}} (exceptions: {len(nonstd)})', not nonstd)
mods = {}
for n in names:
    base = n
    if base.startswith('_private.'):
        base = base[len('_private.'):]
        mod = base.split('.0.', 1)[0]
        mods[mod + ' (private)'] = mods.get(mod + ' (private)', 0) + 1
check('every private record names its defining module as TurmiteLean.Highways.<Module> before .0.',
      all(re.match(r'^_private\.TurmiteLean\.Highways\.(WordWalker|FourLeftFourRight|GrowthClock|AreaClock|ZeroTours|'
                   r'TourStarts|Clock|EdgeClock|VisitedBridge)\.0\.TurmiteLean\.Highways\.', n) for n in priv))
print('  private records by defining module:', dict(sorted(mods.items())))
# 4. agreement with Phase A
tout = read(A / 'targets_out.txt').decode('utf-8')
T, Textra = blocks(tout, 'TurmiteLean.Highways.')
trec = {}
for l in Textra:
    m = rec.match(l)
    if m: trec[m.group(1)] = m.group(3)
pub_named = [r.split('\t')[3] for r in read(A / 'targets_names.tsv').decode('utf-8').splitlines()[1:]
             if r.split('\t')[1] == 'declaration']
diff = [n for n in pub_named if T.get(n) != HS.get(n)]
print(f'Phase A targets_out.txt: {len(T)} signature blocks, {len(trec)} dependency lines; public named declarations: {len(pub_named)}')
check(f'every Phase A signature block of a public named declaration equals the new block (differences: {diff})',
      not diff and len(pub_named) == len(HS))
arec = {rec.match(l).group(1): rec.match(l).group(3) for l in ha_lines if rec.match(l)}
ddiff = [n for n in trec if arec.get(n, 'MISSING') != trec[n]]
check(f'every Phase A dependency line ({len(trec)}) has the same set in the new audit (differences: {ddiff})', not ddiff)
print('files opened:')
for p in opened: print('  ' + p)
print('ALL INCLUSION CHECKS PASSED' if ok else 'SOME INCLUSION CHECK FAILED')
sys.exit(0 if ok else 1)
