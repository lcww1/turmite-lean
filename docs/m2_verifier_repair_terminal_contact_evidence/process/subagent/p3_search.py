"""p3_search.py -- Phase 3 helper: search the Lean files named in OPEN/lean_files_no_replay.txt (one by one, by name;
the six closed Replay modules are not in that list and are never opened) for regular expressions, printing
`path:line: text` (text cut to --width characters). Reads only.
Usage: python3 -I p3_search.py --repo REPO --list LIST [--under PREFIX] [--width N] [--context N] PATTERN [PATTERN ...]
"""
import argparse, os, re, sys

ap = argparse.ArgumentParser()
ap.add_argument('--repo', required=True)
ap.add_argument('--list', required=True)
ap.add_argument('--under', default='TurmiteLean/')
ap.add_argument('--width', type=int, default=220)
ap.add_argument('--context', type=int, default=0)
ap.add_argument('patterns', nargs='+')
a = ap.parse_args()
CLOSED = {'BlankReplayCandidates', 'BlankReplayCorrespondence', 'BlankReplayCoverage', 'BlankReplayObservation',
          'BlankReplayState', 'ReplayTraversal'}
names = [l.strip() for l in open(a.list) if l.strip()]
assert len(names) == 328, len(names)
assert not any(os.path.basename(n)[:-5] in CLOSED for n in names if n.startswith('TurmiteLean/Parity/'))
regs = [re.compile(p) for p in a.patterns]
hits = 0
for rel in names:
    if not rel.startswith(a.under):
        continue
    lines = open(os.path.join(a.repo, rel), encoding='utf-8').read().split('\n')
    for i, l in enumerate(lines):
        if any(r.search(l) for r in regs):
            hits += 1
            lo, hi = max(0, i - a.context), min(len(lines), i + a.context + 1)
            for k in range(lo, hi):
                mark = ':' if k == i else '-'
                print(f'{rel}:{k + 1}{mark} {lines[k][:a.width]}')
            if a.context:
                print('--')
print(f'[{hits} matching lines]', file=sys.stderr)
