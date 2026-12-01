# search_named.py -- search the Lean files NAMED in OPEN/lean_files_no_replay.txt, one by one, for given regexes.
# Usage: python3 -I search_named.py OUTFILE REGEX [REGEX ...]
# It never walks a directory: every file it opens is a name read from the list (absolute path under REPO).
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean/'
LIST = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
        'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf_inputs_open/lean_files_no_replay.txt')
CLOSED = ['BlankReplayCandidates.lean', 'BlankReplayCorrespondence.lean', 'BlankReplayCoverage.lean',
          'BlankReplayObservation.lean', 'BlankReplayState.lean', 'ReplayTraversal.lean']

out_path = sys.argv[1]
pats = [re.compile(p) for p in sys.argv[2:]]
names = [ln.strip() for ln in open(LIST, encoding='utf-8') if ln.strip()]
for n in names:
    for c in CLOSED:
        if n.endswith('/' + c):
            raise SystemExit('closed module in list: ' + n)
hits = 0
with open(out_path, 'w', encoding='utf-8') as out:
    out.write('files searched: %d\n' % len(names))
    for n in names:
        with open(REPO + n, encoding='utf-8') as f:
            for i, line in enumerate(f, 1):
                for k, p in enumerate(pats):
                    if p.search(line):
                        out.write('%s:%d: [p%d] %s\n' % (n, i, k, line.rstrip('\n')))
                        hits += 1
                        break
    out.write('hits: %d\n' % hits)
print('files searched: %d, hits: %d' % (len(names), hits))
