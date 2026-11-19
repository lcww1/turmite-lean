"""Runs the 32 Lean-level rejected-proof controls K01-K32 of the m6-stage13-residual-components milestone, EACH ALONE
(one `lake env lean <file>` per control, with the repository as the directory in effect; the TEXT of every control file
is scanned by scope_scan.py rule (f) before this script is run), keeps every output, and classifies each by script:
  TYPE MISMATCH   an error whose message contains "Type mismatch" / "type mismatch";
  TIMEOUT         any "maximum number of heartbeats" or "maximum recursion depth" message;
  OTHER ERROR     any other error;
  NO ERROR        the control elaborated (a failure of the control: each must be rejected).
From the elaborator diagnostics (`set_option diagnostics true in` and `set_option diagnostics.threshold 0 in` stand
before each control) it lists, per diagnostic category, every declaration of the list WATCH that occurs, and the number of
declarations listed in each category, and every unfolded declaration. A rejected proof shows only that the offered theorem
is not a proof of the mutated statement; it is not evidence that the mutated statement is false (the companion file
settles that where it can), and a timeout is evidence of nothing. Opens the 32 control files (passed to lean) and the
status file; writes <out dir>/K<nn>_output.txt for each control and <out dir>/negative_controls_classification.txt; exit 0
iff every control is rejected with exactly one error. Adapted from the m6-stage11 agent's run_controls.py.
Usage: python3 -I run_controls.py <control dir> <out dir> <status of each mutated statement, as a JSON file>"""
import json, os, re, subprocess, sys, time
REPO = '/Users/liamwelsh/Claude/turmite-lean'
cdir, odir, status_p = sys.argv[1], sys.argv[2], sys.argv[3]
print('opened:', status_p)
status = json.load(open(status_p, encoding='utf-8'))
WATCH = ['StageAnchorFree', 'GammaCell', 'CompanionCell', 'AttachedAt', 'Exchanged', 'lapSymbols', 'lapIter', 'visitedIter',
         'lapVisited', 'visitCount', 'AllOddCornerFreeResidual', 'BlankResidualOccurrence', 'OnCompanion']
os.makedirs(odir, exist_ok=True)
rows = []
ok = True
for k in range(1, 33):
    name = 'K%02d' % k
    src = os.path.join(cdir, name + '.lean')
    outp = os.path.join(odir, name + '_output.txt')
    assert not os.path.lexists(outp), outp
    t0 = time.time()
    r = subprocess.run(['lake', 'env', 'lean', src], cwd=REPO, capture_output=True, text=True)
    dt = time.time() - t0
    out = r.stdout + r.stderr
    open(outp, 'w', encoding='utf-8').write(out)
    errs = [l for l in out.split('\n') if re.search(r':\d+:\d+: error', l)]
    if re.search(r'maximum number of heartbeats|maximum recursion depth', out):
        cls = 'TIMEOUT'
    elif re.search(r'[Tt]ype mismatch', out):
        cls = 'TYPE MISMATCH'
    elif errs:
        cls = 'OTHER ERROR'
    else:
        cls = 'NO ERROR'
    cats = {}
    cur = None
    for line in out.split('\n'):
        mm = re.match(r'^\s*\[(\w+)\]\s+(.*?)\s*\(max: \d+, num: \d+\)', line)
        if mm:
            cur = mm.group(1) + ' ' + mm.group(2).strip()
            cats.setdefault(cur, [])
            continue
        mm = re.match(r'^\s*\[(\w+)\]\s+(\S+)\s*↦\s*(\d+)', line)
        if mm and cur is not None:
            cats[cur].append((mm.group(2), int(mm.group(3))))
    hits = {}
    for cat, entries in cats.items():
        for n, _ in entries:
            short = n[len('TurmiteLean.Parity.'):] if n.startswith('TurmiteLean.Parity.') else n
            if short in WATCH:
                hits.setdefault(short, []).append(cat)
    unfolded = ['%s ↦ %d' % (n, c) for cat, entries in cats.items() if 'unfolded declarations' in cat
                for n, c in entries]
    good = cls != 'NO ERROR' and len(errs) == 1 and r.returncode != 0
    ok &= good
    rows.append((name, cls, len(errs), r.returncode, dt, hits, {c: len(v) for c, v in cats.items()}, errs[0] if errs else '',
                 unfolded))
lines = ['Classification of the 32 Lean-level rejected-proof controls K01-K32 (run_controls.py, python3 -I), each run ALONE',
         'with `lake env lean` (the repository as the directory in effect) and the two diagnostics options before it.',
         'Columns: control; result class; errors; exit; seconds; the watched declarations (StageAnchorFree, GammaCell,',
         'CompanionCell, AttachedAt, Exchanged, lapSymbols, lapIter, visitedIter, lapVisited, visitCount, and also',
         'AllOddCornerFreeResidual, BlankResidualOccurrence, OnCompanion) listed in the diagnostics, with their categories',
         '("none" if none is listed); the status of the mutated statement (from the companion file).', '']
for name, cls, ne, rc, dt, hits, cats, err, unfolded in rows:
    h = '; '.join('%s [%s]' % (n, ', '.join(sorted(set(c)))) for n, c in sorted(hits.items())) or 'none'
    lines.append('%-4s %-13s errors %d exit %d %5.1f s | watched: %s | mutated statement: %s'
                 % (name, cls, ne, rc, dt, h, status[name]))
    lines.append('      diagnostic categories (number of declarations listed): %s' % (
        '; '.join('%s: %d' % (c, n) for c, n in cats.items()) or 'none'))
    lines.append('      unfolded declarations (reduction / kernel), all listed: %s' % (', '.join(unfolded) or 'none'))
    lines.append('      error: %s' % re.sub(r'^.*?/(K\d+\.lean)', r'\1', err)[:160])
by = {}
for r_ in rows:
    by[r_[1]] = by.get(r_[1], 0) + 1
lines += ['', 'by class: %s' % dict(sorted(by.items())),
          'every control rejected with exactly one error: %s' % ok]
open(os.path.join(odir, 'negative_controls_classification.txt'), 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
sys.exit(0 if ok else 1)
