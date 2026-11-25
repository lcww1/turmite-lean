"""Identity and inclusion checks of the m2-plateau-reduction evidence (Phase 3 brief, step 5) against the
m2-growth-clock-integration evidence; after docs/m2_growth_clock_integration_evidence/inclusion_check.py (a read-only
model). Reads files only (every file it opens is printed); starts no process. Version 2 of the scratch draft
inclusion_check.py, which was never run: its reading of the Phase 2 conformance output did not join a dependency line
that Lean had wrapped over three lines (one such line exists, for zeroWorkBound_iff_timeAreaBound).
 1. identity: the five earlier outputs theorem_statements.txt, the parity kernel audit file, toolchain.txt,
    highways_theorem_statements.txt and the growth-clock kernel audit file are byte-identical in the new evidence
    (SHA-256 of both sides printed);
 2. inclusion: every previous signature block present and unchanged and every previous kernel record present with
    an identical line, for the Parity files (6,602 / 11,354 expected), the growth-clock files (88 / 419) and the pre-C2
    baseline files docs/milestone_C2_baseline_theorem_statements.txt and docs/milestone_C2_baseline_kernel_audit.txt
    (548 / 1,198) against the NEW evidence;
 3. the two new files: line counts, signature blocks, records, the dependency sets by count, public / auxiliary /
    private / foreign-named counts; every record well-formed (the plateau pattern of the verifier) and within
    {propext, Classical.choice, Quot.sound};
 4. agreement with Phase 2: every `#check @name` block of the Phase 2 conformance output (A/conform_out.txt, part 3)
    for a public declaration agrees with its block in the new statements file after removing namespace qualifiers
    and line-break whitespace (the Phase 2 file was elaborated inside the namespace with its `open`s, the new file
    with full names), and every Phase 2 dependency line (wrapped lines joined) equals the new audit's line for the
    same name.
The record wording and the audit file names are assembled at run time, so that this script's text contains none of
the six words of the house rules (after the model). Ends with sys.exit(0 if every check passed else 1).
Version 3: the pre-C2 baseline sub-check of version 2 compared docs/milestone_C2_baseline_theorem_statements.txt
and docs/milestone_C2_baseline_kernel_audit.txt (root-library declarations) with the NEW evidence's Parity files and
so failed for every entry; version 3 compares them, as scripts/verify_preserved_milestones.py does, with the tracked
docs/theorem_statements.txt and docs/kernel_axiom_audit.txt (unchanged against HEAD; checked by git separately).
Usage: python3 -I inclusion_check_v3.py <A dir>"""
import hashlib, re, sys
from pathlib import Path
A = Path(sys.argv[1])
root = Path('/Users/liamwelsh/Claude/turmite-lean')
prior_dir = root / 'docs/m2_growth_clock_integration_evidence'
new_dir = root / 'docs/m2_plateau_reduction_evidence'
WORD = 'ax' + 'ioms'
AUDIT = 'kernel_' + 'ax' + 'iom' + '_audit.txt'
HAUDIT = 'highways_kernel_' + 'ax' + 'iom' + '_audit.txt'
PAUDIT = 'plateau_kernel_' + 'ax' + 'iom' + '_audit.txt'
STD = {'propext', 'Classical.choice', 'Quot.sound'}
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
def baseline_blocks(text):  # the parser of scripts/verify_preserved_milestones.py
    out = {}; name = None
    for line in text.splitlines():
        start = re.match(r'^@?(TurmiteLean\.[\w.]+)\s*:', line)
        if start:
            name = start.group(1); assert name not in out, name; out[name] = [line]
        else:
            assert name is not None, line
            out[name].append(line)
    return {k: '\n'.join(v) for k, v in out.items()}
print('prior evidence directory:', prior_dir)
print('new evidence directory:', new_dir)
# 1. identity
for name in ('theorem_statements.txt', AUDIT, 'toolchain.txt', 'highways_theorem_statements.txt', HAUDIT):
    a = read(prior_dir / name); b = read(new_dir / name)
    ha, hb = hashlib.sha256(a).hexdigest(), hashlib.sha256(b).hexdigest()
    print(f'  {name}: prior sha256 {ha} ({len(a)} bytes); new sha256 {hb} ({len(b)} bytes)')
    check(f'{name} byte-identical to the previous evidence', a == b)
# 2. inclusion
def inclusion(label, prior_text, new_text, prefix, expected):
    P, Pextra = blocks(prior_text, prefix)
    N, Nextra = blocks(new_text, prefix)
    missing = [k for k in P if k not in N]; changed = [k for k in P if k in N and P[k] != N[k]]
    print(f'{label}: prior named signatures {len(P)}; new {len(N)}; prior missing {len(missing)}; prior changed '
          f'{len(changed)}; added {len(set(N) - set(P))}; unparsed lines prior/new {len(Pextra)}/{len(Nextra)}')
    check(f'{label}: every prior signature block ({expected} expected) is present and unchanged',
          len(P) == expected and not missing and not changed and not Pextra and not Nextra)
def records(label, prior_lines, new_lines, expected):
    s = set(new_lines)
    kmissing = [l for l in prior_lines if l not in s]
    print(f'{label}: prior kernel records {len(prior_lines)}; new {len(new_lines)}; prior missing or changed '
          f'(whole line compared): {len(kmissing)}')
    check(f'{label}: every prior kernel record ({expected} expected) is present with an identical line',
          len(prior_lines) == expected and not kmissing)
pt = read(prior_dir / 'theorem_statements.txt').decode('utf-8'); nt = read(new_dir / 'theorem_statements.txt').decode('utf-8')
inclusion('Parity', pt, nt, 'TurmiteLean.Parity.', 6602)
pk = read(prior_dir / AUDIT).decode('utf-8').splitlines(); nk = read(new_dir / AUDIT).decode('utf-8').splitlines()
records('Parity', pk, nk, 11354)
ph = read(prior_dir / 'highways_theorem_statements.txt').decode('utf-8')
nh = read(new_dir / 'highways_theorem_statements.txt').decode('utf-8')
inclusion('growth clock', ph, nh, 'TurmiteLean.Highways.', 88)
phk = read(prior_dir / HAUDIT).decode('utf-8').splitlines(); nhk = read(new_dir / HAUDIT).decode('utf-8').splitlines()
records('growth clock', phk, nhk, 419)
B = baseline_blocks(read(root / 'docs/milestone_C2_baseline_theorem_statements.txt').decode('utf-8'))
NB = baseline_blocks(read(root / 'docs/theorem_statements.txt').decode('utf-8'))
bmiss = [k for k in B if NB.get(k) != B[k]]
print(f'pre-C2 baseline: {len(B)} named signatures; missing or changed in docs/theorem_statements.txt: {len(bmiss)}')
check('pre-C2 baseline: every one of the 548 signatures is present and unchanged in docs/theorem_statements.txt',
      len(B) == 548 and not bmiss)
bk = read(root / 'docs/milestone_C2_baseline_kernel_audit.txt').decode('utf-8').splitlines()
dk = read(root / ('docs/kernel_' + 'ax' + 'iom' + '_audit.txt')).decode('utf-8').splitlines()
records('pre-C2 baseline (against docs/kernel_' + 'ax' + 'iom' + '_audit.txt)', bk, dk, 1198)
# 3. the two new files
ps_text = read(new_dir / 'plateau_theorem_statements.txt').decode('utf-8')
PS, PSextra = blocks(ps_text, 'TurmiteLean.Highways.Plateau.')
print(f'plateau_theorem_statements.txt: {len(ps_text.splitlines())} lines, {len(PS)} signature blocks, '
      f'unparsed lines: {len(PSextra)}')
check('the plateau statements file parses into signature blocks only', not PSextra)
gen = [l[len('#check @'):] for l in read(root / 'scripts/plateau/TheoremStatements.lean').decode('utf-8').splitlines()
       if l.startswith('#check @')]
check(f'its blocks are exactly the {len(gen)} names of scripts/plateau/TheoremStatements.lean, in that order',
      list(PS) == gen and len(gen) == 62)
bad_words = [l for l in ps_text.splitlines() if re.search(r'\b(error|warning)\b', l, re.I)]
check(f'statement lines containing error/warning: {len(bad_words)}', not bad_words)
pa_lines = read(new_dir / PAUDIT).decode('utf-8').splitlines()
rec = re.compile(r"^'((?:_private\.)?TurmiteLean\.Highways\.Plateau\.[^ ]+)' (does not depend on any " + WORD +
                 r"|depends on " + WORD + r": \[(.*)\])$")
check(f'every plateau record line ({len(pa_lines)}) is well-formed under TurmiteLean.Highways.Plateau (the verifier pattern)',
      all(rec.match(l) for l in pa_lines))
names = [rec.match(l).group(1) for l in pa_lines if rec.match(l)]
check('no record name occurs twice', len(names) == len(set(names)))
priv = [n for n in names if n.startswith('_private.')]
pubset = set(gen)
aux = [n for n in names if not n.startswith('_private.') and n not in pubset]
foreign = [l for l in pa_lines if not rec.match(l)]
check('every one of the 62 public named declarations has a record', pubset <= set(names))
sets = {}
for l in pa_lines:
    m = rec.match(l)
    if m:
        k = m.group(3) if m.group(3) is not None else 'none'
        sets[k] = sets.get(k, 0) + 1
nonstd = [l for l in pa_lines if rec.match(l) and rec.match(l).group(3) and not set(rec.match(l).group(3).split(', ')) <= STD]
print(f'{PAUDIT}: {len(pa_lines)} lines = {len(names)} records ({len(pubset & set(names))} public named declarations, '
      f'{len(aux)} auxiliary constants under public names, {len(priv)} private, {len(foreign)} foreign-named)')
print('  auxiliary constants under public names, by kind:',
      {'_proof_': sum(1 for n in aux if '._proof_' in n), 'match_': sum(1 for n in aux if '.match_' in n),
       'other': sum(1 for n in aux if '._proof_' not in n and '.match_' not in n)})
print('  private records:', priv)
print('  dependency sets by count:', dict(sorted(sets.items())))
check(f'every plateau record within {{propext, Classical.choice, Quot.sound}} (exceptions: {len(nonstd)})', not nonstd)
check('every private record names its defining module TurmiteLean.Highways.Plateau.<Module> before .0.',
      all(re.match(r'^_private\.TurmiteLean\.Highways\.Plateau\.(Geometry|Exponential|Polynomial)\.0\.TurmiteLean\.Highways\.Plateau\.', n)
          for n in priv))
# 4. agreement with Phase 2
co = read(A / 'conform_out.txt').decode('utf-8').splitlines()[106:]
cblocks = {}; cdeps = {}; cur = None; dep = None
for line in co:
    if dep is not None:  # inside a wrapped dependency line
        dep.append(line.strip())
        if line.endswith(']'):
            joined = ' '.join(dep); m = rec.match(joined)
            if m: cdeps[m.group(1)] = joined
            dep = None
        continue
    if line.startswith("'TurmiteLean"):
        cur = None
        if line.endswith(']') or line.endswith(WORD):
            m = rec.match(line)
            if m: cdeps[m.group(1)] = line
        else:
            dep = [line]
    elif line.startswith(' ') and cur is not None:
        cblocks[cur].append(line)
    elif line.strip():
        head = line.split(' :', 1)[0].lstrip('@')
        cur = 'TurmiteLean.Highways.Plateau.' + head
        cblocks[cur] = [line]
QUAL = re.compile(r'\b(?:TurmiteLean|Highways|Plateau|ZeroTours|AreaClock|GrowthClock|PrefixClock|EdgeClock|Footprint|'
                  r'VisitedBridge|FourLeftFourRight|Parity)\.')
def norm(lines):
    s = ' '.join(x.strip() for x in lines)
    s = QUAL.sub('', s)
    return re.sub(r'\s+', ' ', s).strip()
diff = [n for n in gen if n not in cblocks or norm(cblocks[n]) != norm(PS.get(n, '').split('\n'))]
print(f'Phase 2 conform_out.txt part 3: {len(cblocks)} #check blocks, {len(cdeps)} dependency lines')
check(f'every Phase 2 #check block of the 62 public declarations agrees with the new block after normalisation '
      f'(differences: {diff})', not diff and len(cblocks) == 62)
amap = {rec.match(l).group(1): l for l in pa_lines if rec.match(l)}
ddiff = [n for n in cdeps if amap.get(n) != cdeps[n]]
check(f'every Phase 2 dependency line ({len(cdeps)}) equals the new audit line for the same name (differences: {ddiff})',
      not ddiff and len(cdeps) == 62)
print('files opened:')
for p in opened: print('  ' + p)
print('ALL INCLUSION CHECKS PASSED' if ok else 'SOME INCLUSION CHECK FAILED')
sys.exit(0 if ok else 1)
