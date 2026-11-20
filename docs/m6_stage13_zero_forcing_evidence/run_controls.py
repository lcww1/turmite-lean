"""Negative controls (brief step 12 (i)-(ii)) of the m6-stage13-zero-forcing milestone: exactly the fourteen of
controls_s13zf.md. Written by this milestone's agent (the previous milestone's run_controls.py was a read-only model; its
control list is not reused). Modes; each prints the files it opened and wrote.

  gen <controls_s13zf.md> <statements_s13zf.md> <out dir>
      Writes <out dir>/Knn.lean for each control: `import TurmiteLean.Parity.Stage13ZeroForcing`, `namespace
      TurmiteLean.Parity.ZFControl`, `open Classical`, `set_option diagnostics true in`, `set_option
      diagnostics.threshold 0 in`, `example : <mutated statement> := <offered theorem>`, `end …`; the mutated text is
      EXTRACTED from the block (outer parentheses and " : Prop" removed), the offered theorem from the block header.
      Writes <out dir>/negative_controls_companions.lean: for each REFUTE control a kernel-checked
      `example : ¬ (<mutated statement>) := …`, for each PROVE control `example : <mutated statement> := …`, nothing for
      the OPEN ones; the mutated texts are inserted by script; the proofs (COMPANION below) apply the fixed theorems
      and reviewed lemmas only, and their only `decide` is `(by decide : (1 : Parity) ≠ 0)`.
  run <out dir> <label> …
      Compiles each listed control ALONE (`lake env lean <out dir>/Knn.lean`, its own process, from the repository),
      keeping <out dir>/Knn_output.txt and the wall-clock seconds in <out dir>/Knn_seconds.txt.
  classify <controls_s13zf.md> <out dir> <companions exit code> <summary file>
      Classifies every output by script: TYPE MISMATCH (an error whose text is a type mismatch), TIMEOUT (any "maximum
      number of heartbeats" or "maximum recursion depth" message), OTHER ERROR (an error of another kind), NOT RUN (no
      output: the control was not compiled), or NO ERROR (a defect: a control must fail). Lists, from the diagnostics,
      the GROUP 1 names (brief step 5 (c)) shown in each section, and separately those in an UNFOLDED section
      (reduction or kernel unfolded declarations). Records the status of each mutated statement: refuted / proved true
      by the companion of that label (the companions file compiled with no output) or not settled (the reason given
      in the controls file)."""
import os, re, subprocess, sys, time
OPENED, WROTE = [], []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
def wr(p, t):
    WROTE.append(p)
    open(p, 'w', encoding='utf-8').write(t)
REPO = '/Users/liamwelsh/Claude/turmite-lean'
GROUP1 = ['lapIter', 'visitedIter', 'lapSymbols', 'lapVisited', 'visitCount', 'increment', 'itinerary', 'Exchanged',
          'AttachedAt', 'OnGamma', 'OnCompanion', 'GammaCell', 'CompanionCell', 'stageRecord', 'stageCertificate',
          'historyParity', 'countersIter', 'returnTime', 'blank', 'emptyVisited', 'stage13Candidate', 'originIter']
COMPANION = {
    'K01': ('REFUTE', 'fun h => (by decide : (1 : Parity) ≠ 0) (stage13Change_candidate.symm.trans h)'),
    'K02': ('REFUTE', 'stage13Change_ne_zero'),
    'K03': ('REFUTE', 'fun h => stage13_candidate_not_connected_reflect\n    ((Configuration.curve_equivalence _).symm ((h stage13Candidate).mp stage13Change_candidate).2)'),
    'K04': ('REFUTE', 'fun h => stage13Change_not_bothArcs stage13Candidate.cell (h stage13Candidate.cell)'),
    'K08': ('PROVE', 'stage13Change_half_column'),
    'K09': ('PROVE', 'stage13Change_Cor13'),
    'K10': ('REFUTE', 'fun h => stage13Change_ne_zero h.2.2.2.2'),
    'K11': ('REFUTE', 'stage13_not_zero_forcing_runs'),
    'K12': ('REFUTE', 'stage13_not_zero_forcing_all'),
    'K13': ('REFUTE', 'stage13Alternative_ne'),
    'K14': ('REFUTE', 'fun h => (by decide : (1 : Parity) ≠ 0) (stage13_origin_label.symm.trans h)'),
}
WITHHELD = {
    'K08': ('the rejected-proof check was not compiled: its expected type has `visitedIter 13 blank emptyVisited (u, ↑L) '
            '= false` where the offered theorem has `u % 2 = 0`, so rejecting it makes the unifier compare these binder '
            'domains position by position; the agent\'s toy probe (probe_unifier_order.lean: no project object) shows the '
            'unifier then UNFOLDS the recursive function in that position (toyIter ↦ 28, Nat.rec ↦ 28, Bool.rec ↦ 26), '
            'which here would be visitedIter of the blank history — a stage computation the commission forbids for '
            'negative controls'),
}
def parse(ctl):
    t = rd(ctl)
    bl = re.findall(r'\*\*\[(K\d+)\] base \[(S\d+)\], offers (\S+) — (\w+) — ([^\n]*)\*\*\n\n```lean\n(.*?)\n```', t, flags=re.S)
    assert len(bl) == 14 and [b[0] for b in bl] == ['K%02d' % k for k in range(1, 15)]
    out = []
    for k, base, offer, kind, why, body in bl:
        assert body.startswith('(') and body.endswith(' : Prop)') and '\n' not in body, k
        out.append((k, base, offer, kind, why.rstrip('*'), body[1:-len(' : Prop)')]))
    return out
def gen(ctl, st, od):
    os.makedirs(od, exist_ok=False)
    rd(st)
    cs = parse(ctl)
    for k, base, offer, kind, why, mut in cs:
        txt = '\n'.join(['import TurmiteLean.Parity.Stage13ZeroForcing', '', 'namespace TurmiteLean.Parity.ZFControl',
                         'open Classical', '', 'set_option diagnostics true in', 'set_option diagnostics.threshold 0 in',
                         'example : %s := %s' % (mut, offer), '', 'end TurmiteLean.Parity.ZFControl', ''])
        wr(os.path.join(od, k + '.lean'), txt)
    C = ['import TurmiteLean.Parity.Stage13ZeroForcing', '',
         '/-! Companions of the negative controls: a kernel-checked refutation of each mutated statement marked REFUTE, a',
         'kernel-checked proof of each marked PROVE, nothing for the three marked OPEN. The mutated texts are inserted by',
         'run_controls.py from controls_s13zf.md. -/', '', 'namespace TurmiteLean.Parity.ZFCompanion', 'open Classical', '']
    kinds = {}
    for k, base, offer, kind, why, mut in cs:
        kinds[k] = kind
        if kind == 'OPEN':
            assert k not in COMPANION
            C.append('-- [%s] OPEN: no companion (%s)' % (k, why.split(' — ', 1)[-1][:60] + '…'))
            C.append('')
            continue
        ck, proof = COMPANION[k]
        assert ck == kind, (k, ck, kind)
        stmt = ('¬ (%s)' % mut) if kind == 'REFUTE' else mut
        C.append('-- [%s] %s' % (k, kind))
        C.append('example : %s :=\n  %s' % (stmt, proof))
        C.append('')
    C.append('end TurmiteLean.Parity.ZFCompanion')
    wr(os.path.join(od, 'negative_controls_companions.lean'), '\n'.join(C) + '\n')
    print('controls written: 14; companions:', sorted(COMPANION), '; OPEN:', [k for k in kinds if kinds[k] == 'OPEN'])
def run(od, labels):
    for k in labels:
        p = os.path.join(od, k + '.lean')
        OPENED.append(p)
        t0 = time.time()
        r = subprocess.run(['lake', 'env', 'lean', p], cwd=REPO, capture_output=True)
        dt = time.time() - t0
        wr(os.path.join(od, k + '_output.txt'), r.stdout.decode('utf-8') + r.stderr.decode('utf-8'))
        wr(os.path.join(od, k + '_seconds.txt'), '%.1f\nexit %d\n' % (dt, r.returncode))
        print('%s: exit %d, %.1f s' % (k, r.returncode, dt))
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
            msgs[-1][cur].append(e.group(2))
    return msgs
def short(n):
    for pre in ('TurmiteLean.Parity.', 'TurmiteLean.'):
        if n.startswith(pre): return n[len(pre):]
    return n
def hit(n, w):
    s = short(n); return s == w or s.startswith(w + '.')
def classify(ctl, od, comp_code, summ):
    cs = parse(ctl)
    comp_out_p = os.path.join(od, 'negative_controls_companions_output.txt')
    comp_out = rd(comp_out_p) if os.path.exists(comp_out_p) else None
    comp_ok = comp_code == '0' and comp_out is not None and comp_out.strip() == ''
    L = ['Negative controls (run_controls.py classify, python3 -I): one line per control — result class of the rejected',
         'proof, the GROUP 1 names its diagnostics list (in an unfolded section / in any section), seconds, and the status',
         'of its mutated statement. Companions file: negative_controls_companions.lean, lean exit %s, output %s.' %
         (comp_code, 'empty' if comp_out is not None and comp_out.strip() == '' else repr((comp_out or '')[:200])), '']
    counts = {}
    for k, base, offer, kind, why, mut in cs:
        op = os.path.join(od, k + '_output.txt')
        if k in WITHHELD:
            assert not os.path.exists(op), k
            cls = 'NOT RUN — withheld: ' + WITHHELD[k]
            counts['NOT RUN (withheld)'] = counts.get('NOT RUN (withheld)', 0) + 1
            st = (('PROVED TRUE by the companion [%s] (kernel-checked)' if kind == 'PROVE' else
                   'REFUTED by the companion [%s] (kernel-checked)') % k) if comp_ok else 'companion NOT verified'
            L.append('[%s] base [%s], offers %s: %s; GROUP 1 names: n/a (not compiled); seconds: -; mutated statement: %s'
                     % (k, base, offer, cls, st))
            continue
        if not os.path.exists(op):
            cls, g1u, g1a, secs = 'NOT RUN', [], [], '-'
        else:
            out = rd(op)
            sp = os.path.join(od, k + '_seconds.txt')
            secs = rd(sp).split('\n')[0] if os.path.exists(sp) else '?'
            errs = [l for l in out.split('\n') if re.search(r':\d+:\d+: error', l)]
            if re.search(r'maximum number of heartbeats|maximum recursion depth', out):
                cls = 'TIMEOUT'
            elif errs and re.search(r'[Tt]ype mismatch', out):
                cls = 'TYPE MISMATCH'
            elif errs:
                cls = 'OTHER ERROR'
            else:
                cls = 'NO ERROR (DEFECT)'
            msgs = sections(out)
            g1a = sorted({(short(x), c) for m in msgs for c, xs in m.items() for x in xs if any(hit(x, w) for w in GROUP1)})
            g1u = sorted({short(x) for m in msgs for c, xs in m.items() if 'unfolded' in c for x in xs if any(hit(x, w) for w in GROUP1)})
        counts[cls] = counts.get(cls, 0) + 1
        if kind == 'OPEN':
            st = 'not settled within the boundary — %s' % why.split(' — ', 1)[-1]
        elif kind == 'REFUTE':
            st = ('REFUTED by the companion [%s] (kernel-checked)' % k) if comp_ok else 'refutation companion NOT verified'
        else:
            st = ('PROVED TRUE by the companion [%s] (kernel-checked)' % k) if comp_ok else 'proof companion NOT verified'
        L.append('[%s] base [%s], offers %s: %s; GROUP 1 names in an unfolded section: %s; GROUP 1 names in any section: '
                 '%s; seconds: %s; mutated statement: %s' % (k, base, offer, cls, ', '.join(g1u) or 'none',
                                                             ', '.join('%s (%s)' % x for x in g1a) or 'none', secs, st))
    L += ['', 'result classes: %s' % dict(sorted(counts.items()))]
    wr(summ, '\n'.join(L) + '\n')
    print('\n'.join(L))
if sys.argv[1] == 'gen':
    gen(*sys.argv[2:5])
elif sys.argv[1] == 'run':
    run(sys.argv[2], sys.argv[3:])
else:
    classify(*sys.argv[2:6])
print('files opened (%d):' % len(OPENED))
for p in OPENED: print('  ' + p)
print('files written (%d):' % len(WROTE))
for p in WROTE: print('  ' + p)
