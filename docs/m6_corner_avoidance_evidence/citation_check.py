"""Citation check of the m6-corner-avoidance report (reads files only, writes nothing).
Adapted from the m6-permitted-data-bridge agent's citation_check.py. (1) Every backticked span outside fenced code is
classified: a repository path (tracked or new), an evidence or scratch file name, a quoted output line found in the
evidence outputs, a command, or a Lean expression whose every identifier token occurs in the printed statements,
kernel audits or the cited Lean sources (or is an allowed word). (2) Every citation `name` (File.lean:N) - matched on
the whitespace-normalised text, so a citation wrapped over two lines is checked too - must point at the line that
declares `name`. Any unresolved span or wrong line fails the check (exit 1). Usage: python3 -I citation_check.py <report>"""
import re, sys, subprocess
from pathlib import Path
R = Path('/Users/liamwelsh/Claude/turmite-lean')
rep = Path(sys.argv[1]).read_text(encoding='utf-8')
body = re.sub(r'```.*?```', '', rep, flags=re.S)
spans = re.findall(r'`([^`\n]+)`', body)
ev = R/'docs/m6_corner_avoidance_evidence'
P = R/'TurmiteLean/Parity'
mods = ['CornerCells', 'CornerVisits', 'BlankReturnCorners', 'CornerAvoidance', 'NonRepetition', 'IntervalVisits',
        'ExtremalCell', 'Returns', 'History', 'BoundedReturns', 'ContactIndex', 'ReturnDataBridge', 'ReturnDataInjectivity',
        'ReturnDataRecovery', 'DeterminationEquivalence', 'C2RecoveryEquivalence', 'Transport', 'Symbols', 'Walker']
texts = [(ev/'theorem_statements.txt').read_text(encoding='utf-8'), (ev/'kernel_axiom_audit.txt').read_text(encoding='utf-8'),
         (R/'docs/m6_permitted_data_bridge_evidence/theorem_statements.txt').read_text(encoding='utf-8'),
         (R/'docs/theorem_statements.txt').read_text(encoding='utf-8'),
         *[(P/f'{m}.lean').read_text(encoding='utf-8') for m in mods],
         (R/'TurmiteLean/Lattice.lean').read_text(encoding='utf-8'), (R/'TurmiteLean/TruchetTiles.lean').read_text(encoding='utf-8')]
texts.append((R/'scripts/verify_parity.sh').read_text(encoding='utf-8'))
vocab = set()
for t in texts:
    for tok in re.findall(r"[A-Za-z_Ͱ-Ͽ][\w.'₀-₉Ͱ-Ͽ]*", t):
        vocab.add(tok)
        for part in tok.split('.'): vocab.add(part)
        for pre in ('TurmiteLean.Parity.', 'TurmiteLean.'):
            if tok.startswith(pre): vocab.add(tok[len(pre):])
outnames = ['verify_parity_output.txt', 'existing_verify_sh_output.txt', 'inclusion_check_output.txt',
            'inclusion_check_failure_test.txt', 'refusal_rehearsal_log.txt', 'kernel_footprint.txt',
            'statement_conformance_output.txt', 'statement_negative_control_output.txt',
            'statement_correspondence_check_output.txt', 'statement_conformance_status.txt']
outputs = '\n'.join((ev/f).read_text(encoding='utf-8') for f in outnames if (ev/f).exists())
outputs += '\n' + (R/'docs/m6_corner_avoidance_instruction_verbatim.md').read_text(encoding='utf-8')
outputs += '\n' + (R/'docs/m6_permitted_data_bridge_report.md').read_text(encoding='utf-8')

tracked = subprocess.run(['git', '-C', str(R), 'ls-files'], capture_output=True, text=True).stdout.split()
new = [f'TurmiteLean/Parity/{m}.lean' for m in mods[:4]] + ['docs/m6_corner_avoidance_instruction_verbatim.md',
       'docs/m6_corner_avoidance_report.md', 'docs/m6_corner_avoidance_evidence'] + \
      [f'docs/m6_corner_avoidance_evidence/{p.name}' for p in ev.iterdir()]
paths = set(tracked) | set(new)
dirs = {'/'.join(p.split('/')[:i]) for p in paths for i in range(1, len(p.split('/')))}
SCRS = [Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/corner'),
        Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/corner/templates'),
        Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/bridge'),
        Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/bridge/templates')]
scratch = {f.name for d in SCRS if d.exists() for f in d.iterdir()}
evid = {f.name for f in ev.iterdir()} | {'citation_check_output.txt'}  # this script's own output
branches = subprocess.run(['git', '-C', str(R), 'branch', '--list'], capture_output=True, text=True).stdout.replace('*', ' ').split()
vp = (R/'scripts/verify_parity.sh').read_text(encoding='utf-8')
allowed = {'cd', 'git', 'C', 'show', 'cat', 'head', 'tail', 'c', 'cmp', 'cp', 'sh', 'n', 'lake', 'lean', 'elan', 'd', 'env',
           'build', 'version', 'decide', 'example', 'open', 'in', 'omega', 'rfl', 'Prop', 'true', 'false', 'if', 'then', 'else',
           'fun', 'k', 'x', 'e', 'i', 'j', 'a', 'b', 's', 'm', 'L', 'D', 'R', 'warning', 'error', 'sed', 'python3', 'I',
           'SubagentHandback', 'Init', 'propext', 'Quot', 'sound', 'Classical', 'choice', 'byContradiction', 'eval', 'reduce',
           'if_pos', 'if_neg', 'diff', 'stat', 'HEAD', 'porcelain', 'status', 'untracked-files', 'all', 'lean-toolchain', 'Lean',
           'ok', 'exit', 'existing', 'symlink', 'dangling', 'Compiled', 'mismatch', 'Type', 'Nat', 'Cell', 'TurmiteLean',
           'Parity', 'Lattice', 'All', 'import', 'check', 'Iff', 'congrArg', 'funext', 'Decidable', 'Query', 'observation',
           'fuel', 'erase', 'CORRESPONDENCE_REPORT', 'LatticeHalfEdge', 'Bool', 'Rotor', 'NDom', 'Material', 'sorry', 'axiom',
           'SemanticState', 'StageRecord', 'ReturnSeparation', 'DeterminationEquivalence', 'C2RecoveryEquivalence',
           'ReturnDataBridge', 'ReturnDataInjectivity', 'ReturnDataRecovery', 'verify_parity', 'PASS', 'Created', 'from',
           'branch', 'backups', 'postrelease_', 'lt_trichotomy', 'False', 'instance', 'lean'}
problems, kinds = [], {}
def kind(k): kinds[k] = kinds.get(k, 0) + 1
for s in spans:
    st = s.strip(); q = st.strip("'")
    if st in outputs: kind('quoted output or document text'); continue
    if q in vp: kind('text of the edited scripts/verify_parity.sh'); continue
    if q in branches: kind('branch name'); continue
    if q in scratch: kind('scratch file name'); continue
    if re.fullmatch(r'@@[DS]\d+@@', q): kind('template placeholder name'); continue
    if '/' in q and any((d/q).exists() for d in SCRS): kind('scratch path'); continue
    if q in evid: kind('evidence file'); continue
    if q.startswith(('git -C /Users/liamwelsh/Claude/turmite-lean', 'git -C …', 'cat … >>', 'head -c', 'tail -c', 'lake ',
                     'lean --version', 'sh -n', 'date -u', 'python3 -I', 'sed -n', '#check', 'example :', 'cd ')):
        kind('command'); continue
    cand = q.rstrip('/').replace('/Users/liamwelsh/Claude/turmite-lean/', '')
    if cand in paths or cand in dirs: kind('repository path'); continue
    if re.match(r'^/Users/liamwelsh/Claude/(vant-hunts|Turmites|turmite-lean)$', st): kind('tree path (named, not opened)'); continue
    if re.match(r'^(docs/postrelease_\*|backups/|~/\.elan|\.lake/build|\.lake|\.git|[0-9a-f]{7,40}…?)$', st):
        kind('path pattern or hash'); continue
    toks = re.findall(r"[A-Za-z_Ͱ-Ͽ][\w.'₀-₉Ͱ-Ͽ-]*", st)
    bad = []
    for tok in toks:
        t2 = tok.rstrip('.').rstrip("'")
        if tok in vocab or tok in allowed or t2 in vocab or t2 in allowed: continue
        if all(part in vocab or part in allowed or part == '' or part.isdigit() for part in re.split(r'[.\-]', tok)): continue
        bad.append(tok)
    if bad: problems.append((s, bad))
    else: kind('Lean expression, name or command')
print(f'backticked spans outside fenced code: {len(spans)}')
for k, v in sorted(kinds.items()): print(f'  {k}: {v}')
for s, bad in problems: print('UNRESOLVED SPAN:', repr(s), 'tokens', bad)
decl = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)")
flatrep = re.sub(r'\s+', ' ', body)
cites = re.findall(r"`([\w.']+)` \(([A-Za-z0-9]+\.lean):(\d+)[),;]", flatrep)
badcite = []
for name, f, ln in cites:
    path = P/f if (P/f).exists() else R/'TurmiteLean'/f
    lines = path.read_text(encoding='utf-8').split('\n')
    m = decl.match(lines[int(ln) - 1]) if int(ln) <= len(lines) else None
    if not (m and m.group(1) == name): badcite.append((name, f, ln))
print(f'file:line citations of the form `name` (File.lean:N): {len(cites)}; pointing at the declaring line: {len(cites) - len(badcite)}')
for b in badcite: print('WRONG CITATION:', b)
ok = not problems and not badcite
print('CITATION CHECK', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
