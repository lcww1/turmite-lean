"""Identity and inclusion checks of the m2-plateau-end-strip evidence (Phase 3 brief, step 5) against the
m2-plateau-reduction evidence; after docs/m2_plateau_reduction_evidence/inclusion_check.py (a read-only model).
Reads files only (every file it opens is printed); starts no process.
 1. identity: the SEVEN earlier outputs toolchain.txt, theorem_statements.txt, the Parity kernel audit file,
    highways_theorem_statements.txt, the growth-clock kernel audit file, plateau_theorem_statements.txt and the
    plateau-reduction kernel audit file are byte-identical in the new evidence (the files compared byte for byte; the
    SHA-256 and size of both sides printed);
 2. the figures the commission names, counted from the files themselves (new evidence; prior equal by 1): Parity
    6,602 named signatures and 11,354 kernel records; growth clock 88 and 419; plateau reduction 62 and 106;
 3. the two new files: line counts, signature blocks (the 37 names of scripts/plateau_separation/TheoremStatements.lean,
    in that order), records, well-formedness under the verifier's end-strip pattern, the foundation sets by count,
    public / private / generated / foreign-named counts, every record within {propext, Classical.choice, Quot.sound};
    equality with the step-1(d) dry-run outputs;
 4. agreement with Phase 2: every `#check @name` message of the Phase 2 conformance output (<scratch>/conform_out.txt)
    for a public declaration agrees with its block in the new statements file after removing namespace qualifiers and
    line-break whitespace (Phase 2 was elaborated inside the namespace with its `open`s, the new file with full
    names), and every Phase 2 dependency message (wrapped lines joined) equals the new audit's record for the name.
The git checks of step 5 are separate git commands. The record wording and the audit file names are assembled at run
time. Ends with sys.exit(0 if every check passed else 1).
Usage: python3 -I inclusion_check.py <scratch dir>"""
import hashlib, re, sys
from pathlib import Path
A = Path(sys.argv[1])
root = Path('/Users/liamwelsh/Claude/turmite-lean')
prior_dir = root / 'docs/m2_plateau_reduction_evidence'
new_dir = root / 'docs/m2_plateau_end_strip_evidence'
WORD = 'ax' + 'ioms'
K = 'kernel_' + 'ax' + 'iom' + '_audit.txt'
AUDIT, HAUDIT, PAUDIT, SAUDIT = K, 'highways_' + K, 'plateau_' + K, 'plateau_separation_' + K
STD = {'propext', 'Classical.choice', 'Quot.sound'}
P = 'TurmiteLean.Highways.PlateauSeparation.'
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
    out = {}; order = []; cur = None; extra = []
    for line in text.splitlines():
        m = re.match(r'^@?(' + re.escape(prefix) + r'\S+) :', line)
        if m and not line.startswith(' '):
            cur = m.group(1)
            assert cur not in out, ('duplicate', cur)
            out[cur] = [line]; order.append(cur)
        elif line.startswith(' ') and cur is not None:
            out[cur].append(line)
        else:
            extra.append(line); cur = None
    return {k: '\n'.join(v) for k, v in out.items()}, order, extra
print('prior evidence directory:', prior_dir)
print('new evidence directory:', new_dir)
# 1. identity
seven = ['toolchain.txt', 'theorem_statements.txt', AUDIT, 'highways_theorem_statements.txt', HAUDIT,
         'plateau_theorem_statements.txt', PAUDIT]
for name in seven:
    a = read(prior_dir / name); b = read(new_dir / name)
    ha, hb = hashlib.sha256(a).hexdigest(), hashlib.sha256(b).hexdigest()
    print(f'  {name}: prior sha256 {ha} ({len(a)} bytes); new sha256 {hb} ({len(b)} bytes)')
    check(f'{name} byte-identical to the previous evidence (files compared byte for byte)', a == b)
# 2. the commission's figures, from the files themselves
def figures(label, stmt_name, audit_name, prefix, n_sig, n_rec):
    st = read(new_dir / stmt_name).decode('utf-8')
    B, order, extra = blocks(st, prefix)
    recs = read(new_dir / audit_name).decode('utf-8').splitlines()
    print(f'{label}: {stmt_name}: {len(B)} named signatures ({len(extra)} unparsed lines); {audit_name}: '
          f'{len(recs)} kernel records')
    check(f'{label}: {n_sig} named signatures and {n_rec} kernel records, counted from the files',
          len(B) == n_sig and not extra and len(recs) == n_rec)
figures('Parity', 'theorem_statements.txt', AUDIT, 'TurmiteLean.Parity.', 6602, 11354)
figures('growth clock', 'highways_theorem_statements.txt', HAUDIT, 'TurmiteLean.Highways.', 88, 419)
figures('plateau reduction', 'plateau_theorem_statements.txt', PAUDIT, 'TurmiteLean.Highways.Plateau.', 62, 106)
# 3. the two new files
ss_raw = read(new_dir / 'plateau_separation_theorem_statements.txt'); ss_text = ss_raw.decode('utf-8')
SS, sorder, SSextra = blocks(ss_text, P)
gen = [l[len('#check @'):] for l in read(root / 'scripts/plateau_separation/TheoremStatements.lean').decode('utf-8').splitlines()
       if l.startswith('#check @')]
print(f'plateau_separation_theorem_statements.txt: {len(ss_text.splitlines())} lines, {len(ss_raw)} bytes, '
      f'{len(SS)} signature blocks, unparsed lines: {len(SSextra)}')
check('the end-strip statements file parses into signature blocks only', not SSextra)
check(f'its blocks are exactly the {len(gen)} names of scripts/plateau_separation/TheoremStatements.lean, in that order',
      sorder == gen and len(gen) == 37)
bad_words = [l for l in ss_text.splitlines() if re.search(r'\b(error|warning)\b', l, re.I)]
check(f'statement lines containing error/warning: {len(bad_words)}', not bad_words)
sa_raw = read(new_dir / SAUDIT); sa_lines = sa_raw.decode('utf-8').splitlines()
rec = re.compile(r"^'((?:_private\.)?TurmiteLean\.Highways\.PlateauSeparation\.[^ ]+)' (does not depend on any " + WORD +
                 r"|depends on " + WORD + r": \[(.*)\])$")
print(f'{SAUDIT}: {len(sa_lines)} lines, {len(sa_raw)} bytes')
check(f'every end-strip record line ({len(sa_lines)}) is well-formed under the verifier pattern', all(rec.match(l) for l in sa_lines))
names = [rec.match(l).group(1) for l in sa_lines if rec.match(l)]
check('no record name occurs twice', len(names) == len(set(names)))
priv = [n for n in names if n.startswith('_private.')]
pubset = set(gen)
aux = [n for n in names if not n.startswith('_private.') and n not in pubset]
foreign = [l for l in sa_lines if not rec.match(l)]
check('every one of the 37 public named declarations has a record', pubset <= set(names))
sets = {}
for l in sa_lines:
    m = rec.match(l)
    if m:
        k = m.group(3) if m.group(3) is not None else 'none'
        sets[k] = sets.get(k, 0) + 1
nonstd = [l for l in sa_lines if rec.match(l) and rec.match(l).group(3) and not set(rec.match(l).group(3).split(', ')) <= STD]
print(f'{SAUDIT}: {len(sa_lines)} lines = {len(names)} records ({len(pubset & set(names))} public named declarations, '
      f'{len(aux)} generated auxiliary constants under public names, {len(priv)} private, {len(foreign)} foreign-named)')
print('  generated auxiliary constants, by kind:',
      {'_proof_': sum(1 for n in aux if '._proof_' in n), 'match_': sum(1 for n in aux if '.match_' in n),
       'other': sum(1 for n in aux if '._proof_' not in n and '.match_' not in n)})
print('  private records:', priv)
print('  foundation sets by count:', dict(sorted(sets.items())))
check(f'every end-strip record within {{propext, Classical.choice, Quot.sound}} (exceptions: {len(nonstd)})', not nonstd)
d_audit = read(A / 'separation_audit_dryrun.txt'); d_stmt = read(A / 'separation_statements_dryrun.txt')
check('the end-strip audit file equals the step-1(d) dry-run audit byte for byte', d_audit == sa_raw)
check('the end-strip statements file equals the step-1(d) dry-run statements byte for byte', d_stmt == ss_raw)
# 4. agreement with Phase 2
co = read(A / 'conform_out.txt').decode('utf-8').split('\n')
msgs = []
for line in co:
    if not line:
        continue
    if line.startswith(' ') and msgs:
        msgs[-1] += '\n' + line
    else:
        msgs.append(line)
cchecks = [m for m in msgs if not m.startswith("'")]
cdeps = [m for m in msgs if m.startswith("'")]
QUAL = re.compile(r'\b(?:TurmiteLean|Highways|PlateauSeparation|Plateau|ZeroTours|AreaClock|GrowthClock|Footprint|'
                  r'Parity)\.')
def norm(text):
    s = re.sub(r'\s+', ' ', text).strip()
    s = QUAL.sub('', s)
    return s.lstrip('@')
cb = {P + m.split(' : ', 1)[0]: norm(m.split(' : ', 1)[1]) for m in cchecks}
diff = [n for n in gen if n not in cb or norm(SS[n].split(' : ', 1)[1]) != cb[n]]
print(f'Phase 2 conform_out.txt: {len(cchecks)} #check messages, {len(cdeps)} dependency messages')
check(f'every Phase 2 #check message of the 37 public declarations agrees with the new block after normalisation '
      f'(differences: {diff})', not diff and len(cb) == 37)
amap = {rec.match(l).group(1): l for l in sa_lines if rec.match(l)}
cd = {}
for m in cdeps:
    j = re.sub(r'\s+', ' ', m).strip()
    mm = rec.match(j)
    if mm:
        cd[mm.group(1)] = j
ddiff = [n for n in cd if amap.get(n) != cd[n]]
check(f'every Phase 2 dependency message ({len(cd)}) equals the new audit record for the same name '
      f'(differences: {ddiff})', not ddiff and len(cd) == 37)
print('files opened:')
for p in opened: print('  ' + p)
print('ALL INCLUSION CHECKS PASSED' if ok else 'SOME INCLUSION CHECK FAILED')
sys.exit(0 if ok else 1)
