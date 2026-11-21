"""Rejected-proof controls (brief step 12) of the m6-stage13-reachability-exclusion milestone: exactly the FIVE of
controls_s13rx.md, with the companions of [K1]-[K3]. After the layout of the previous Lean milestone's run_controls.py
(a read-only model; its control list is not reused). Modes; each prints the files it opened and wrote.

  gen <controls_s13rx.md> <statements_s13rx.md> <out dir>
      Writes <out dir>/Kn.lean for each control: `import TurmiteLean.Parity.Stage13ReachabilityExclusion`, `namespace
      TurmiteLean.Parity.RXControl`, `open Classical`, `set_option diagnostics true in`, `set_option
      diagnostics.threshold 0 in`, `example : <mutated statement> := <offered name>`, `end …`; the mutated text is
      EXTRACTED from the block, the offered name from the table row. Asserts that each mutated text differs from its
      base fixed text in exactly one token (the one the table names). Writes <out dir>/companions.lean: for [K1], [K2],
      [K3] a kernel-checked `example : <mutated statement> := …` (the mutated text inserted by script); the proofs apply
      the new theorems only and contain no `decide`, `rfl`, `simp`, `unfold`, `show` or `omega`.
  run <out dir> <label> …
      Compiles each listed control ALONE (`lake env lean <out dir>/Kn.lean`, its own process, with the repository as the
      working directory), keeping <out dir>/Kn_output.txt and the exit status and wall-clock seconds in
      <out dir>/Kn_seconds.txt.
  classify <controls_s13rx.md> <out dir> <companions exit code> <summary file>
      Classifies every output by script: TYPE MISMATCH (exactly one error, a type mismatch), TIMEOUT (any "maximum
      number of heartbeats" / "maximum recursion depth" / "deterministic timeout" message), OTHER ERROR, NOT RUN (no
      output file), or NO ERROR (a defect: a control must fail). Lists, from the diagnostics, every WATCHED name (brief
      step 5(b)) shown in each section, and separately those in an UNFOLDED section (reduction or kernel unfolded
      declarations). Records the status of each mutated proposition: proved true by its companion (the companions file
      compiled with no output) or not settled (as the controls file says)."""
import os, re, subprocess, sys, time
OPENED, WROTE = [], []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
def wr(p, t):
    WROTE.append(p)
    open(p, 'w', encoding='utf-8').write(t)
REPO = '/Users/liamwelsh/Claude/turmite-lean'
WATCHED = ['lapIter', 'visitedIter', 'lapVisited', 'lapSymbols', 'itinerary', 'visitCount', 'W', 'step', 'returnTime',
           'countersIter', 'historyParity', 'stageRecord', 'blank', 'stage13Alternative', 'stage13Change',
           'changedField', 'blankStage13', 'blankStage12', 'blankCore', 'blankRing', 'blankLap10Trace',
           'blankReturnChange', 'BlankReturnDataEq', 'AdmissibleChange', 'GammaCell', 'GammaCells', 'AttachedCells',
           'UntouchedDuring', 'alternatingSum', 'columnChangeParity']
COMPANION = {
    'K1': 'fun s hs heq hv => absurd heq (stage13Alternative_not_return_pointwise s hs hv)',
    'K2': 'fun s hs heq hv => absurd heq (stage13Alternative_not_return_pointwise s hs hv)',
    'K3': ('by\n  intro s hs\n  rcases Nat.eq_or_lt_of_le hs with h | h\n  · subst h\n'
           '    exact stage13Alternative_not_at_thirteen\n  · exact stage13Alternative_not_later s h'),
}
def parse(ctl, st):
    t = rd(ctl)
    table = re.findall(r'^\| \[(K\d)\] \| \[(S\d+)\] \| (.*?) \| `([^`]+)` \| (.*?) \|$', t, flags=re.M)
    assert [r[0] for r in table] == ['K1', 'K2', 'K3', 'K4', 'K5'], table
    bl = dict(re.findall(r'\*\*\[(K\d)\]\*\*\n\n```lean\n(.*?)\n```', t, flags=re.S))
    s = rd(st)
    fixed = {lab: body for lab, name, body in re.findall(r'\*\*\[(S\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', s, flags=re.S)}
    out = []
    for k, base, mdesc, offer, prop in table:
        mut = bl[k]
        assert '\n' not in mut
        bt, mt = fixed[base].split(' '), mut.split(' ')
        assert len(bt) == len(mt), k
        diffs = [(a, b) for a, b in zip(bt, mt) if a != b]
        assert len(diffs) == 1, (k, diffs)
        out.append((k, base, mdesc, offer, prop, mut, diffs[0]))
    return out
def gen(ctl, st, od):
    os.makedirs(od, exist_ok=False)
    cs = parse(ctl, st)
    for k, base, mdesc, offer, prop, mut, diff in cs:
        txt = '\n'.join(['import TurmiteLean.Parity.Stage13ReachabilityExclusion', '', 'namespace TurmiteLean.Parity.RXControl',
                         'open Classical', '', 'set_option diagnostics true in', 'set_option diagnostics.threshold 0 in',
                         'example : %s := %s' % (mut, offer), '', 'end TurmiteLean.Parity.RXControl', ''])
        wr(os.path.join(od, k + '.lean'), txt)
        print('[%s] base [%s], offered %s, the one token changed: %r -> %r' % (k, base, offer, diff[0], diff[1]))
    C = ['import TurmiteLean.Parity.Stage13ReachabilityExclusion', '',
         '/-! Companions of the rejected-proof controls [K1], [K2], [K3]: a kernel-checked proof that each mutated',
         'proposition is TRUE ([K1], [K2] vacuously, by stage13Alternative_not_return_pointwise; [K3] by',
         'stage13Alternative_not_at_thirteen at s = 13 and stage13Alternative_not_later above it). The mutated texts are',
         'inserted by run_controls.py from controls_s13rx.md. [K4] and [K5]: not settled, no companion. -/', '',
         'namespace TurmiteLean.Parity.RXCompanion', 'open Classical', '']
    for k, base, mdesc, offer, prop, mut, diff in cs:
        if k in COMPANION:
            C.append('-- [%s] the mutated proposition of the control, proved' % k)
            C.append('example : %s :=\n  %s' % (mut, COMPANION[k]))
            C.append('')
        else:
            C.append('-- [%s] not settled; no companion' % k)
            C.append('')
    C.append('end TurmiteLean.Parity.RXCompanion')
    wr(os.path.join(od, 'companions.lean'), '\n'.join(C) + '\n')
    print('controls written: 5; companions for:', sorted(COMPANION))
def run(od, labels):
    for k in labels:
        p = os.path.join(od, k + '.lean')
        OPENED.append(p)
        t0 = time.time()
        r = subprocess.run(['lake', 'env', 'lean', p], cwd=REPO, capture_output=True)
        dt = time.time() - t0
        wr(os.path.join(od, k + '_output.txt'), r.stdout.decode('utf-8') + r.stderr.decode('utf-8'))
        wr(os.path.join(od, k + '_seconds.txt'), '%.1f\nexit %d\n' % (dt, r.returncode))
        print('cwd=%s; lake env lean %s: exit %d, %.1f s' % (REPO, p, r.returncode, dt))
def sections(out):
    msgs, cur = [], None
    for line in out.split('\n'):
        if line.strip().endswith('[diag] Diagnostics'):
            msgs.append({}); cur = None; continue
        h = re.match(r'^\s*\[(\w+)\]\s+(.*?)\s*\(max: \d+, num: (\d+)\):?\s*$', line)
        if h and msgs:
            cur = h.group(1) + ' ' + h.group(2).strip(); msgs[-1].setdefault(cur, []); continue
        e = re.match(r'^\s*\[(\w+)\]\s+(\S+)\s*↦\s*(\d+)\s*$', line)
        if e and cur is not None:
            msgs[-1][cur].append((e.group(2), int(e.group(3))))
    return msgs
def short(n):
    for pre in ('TurmiteLean.Parity.', 'TurmiteLean.'):
        if n.startswith(pre):
            return n[len(pre):]
    return n
def hit(n, w):
    s = short(n)
    return s == w or s.startswith(w + '.')
def classify(ctl, od, comp_code, summ):
    st = os.path.join(os.path.dirname(ctl), 'statements_s13rx.md')
    cs = parse(ctl, st)
    L = ['Classification of the five rejected-proof controls (run_controls.py classify, python3 -I). Each control was',
         'compiled ALONE (`lake env lean`, from the repository) with `set_option diagnostics true` and threshold 0.',
         'Rejection of the offered proof says nothing about the mutated proposition; a timeout or other elaborator',
         'failure would be classified apart and is neither a rejection nor a refutation.', '']
    bad = 0
    for k, base, mdesc, offer, prop, mut, diff in cs:
        po = os.path.join(od, k + '_output.txt')
        if not os.path.exists(po):
            L.append('[%s] NOT RUN' % k); bad += 1; continue
        out = rd(po)
        sec = rd(os.path.join(od, k + '_seconds.txt')).split('\n')
        errs = [l for l in out.split('\n') if re.search(r':\d+:\d+: error', l)]
        warns = [l for l in out.split('\n') if re.search(r':\d+:\d+: warning', l)]
        tmo = re.search(r'maximum number of heartbeats|maximum recursion depth|deterministic timeout', out)
        if tmo:
            cls = 'TIMEOUT'
        elif not errs:
            cls = 'NO ERROR (DEFECT)'
        elif len(errs) == 1 and re.search(r'[Tt]ype mismatch', out):
            cls = 'TYPE MISMATCH'
        else:
            cls = 'OTHER ERROR'
        ok = cls == 'TYPE MISMATCH' and sec[1].strip() == 'exit 1'
        bad += not ok
        msgs = sections(out)
        L.append('[%s] base [%s], offered %s, changed token %r -> %r: %s; %s; %d error line(s), %d warning line(s); %s s'
                 % (k, base, offer, diff[0], diff[1], cls, sec[1].strip(), len(errs), len(warns), sec[0].strip()))
        L.append('     error: %s' % (errs[0].split(': error: ', 1)[-1][:160] if errs else 'none'))
        for mi, m in enumerate(msgs, 1):
            for c, ents in m.items():
                w = sorted({short(x) for x, _ in ents if any(hit(x, ww) for ww in WATCHED)})
                L.append('     message %d [%s]: watched names %s' % (mi, c, w or 'none'))
        unf = sorted({short(x) for m in msgs for c, ents in m.items() if 'unfolded' in c for x, _ in ents
                      if any(hit(x, ww) for ww in WATCHED)})
        L.append('     WATCHED names in an UNFOLDED section: %s' % (unf or 'none'))
        if unf:
            bad += 1
        status = ('proved TRUE by its companion (companions.lean, exit %s)' % comp_code) if k in COMPANION else 'not settled (as the controls file says); no companion'
        L.append('     mutated proposition: %s' % status)
    L.append('')
    L.append('controls classified TYPE MISMATCH with no watched name unfolded: %d of %d' % (len(cs) - bad, len(cs)))
    wr(summ, '\n'.join(L) + '\n')
    print('\n'.join(L))
    return bad
if __name__ == '__main__':
    mode = sys.argv[1]
    bad = 0
    if mode == 'gen':
        gen(sys.argv[2], sys.argv[3], sys.argv[4])
    elif mode == 'run':
        run(sys.argv[2], sys.argv[3:])
    else:
        bad = classify(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5])
    print('files opened (%d):' % len(OPENED))
    for p in OPENED:
        print('  ' + p)
    print('files written (%d):' % len(WROTE))
    for p in WROTE:
        print('  ' + p)
    sys.exit(0 if bad == 0 else 1)
