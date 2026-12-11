#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): check the paths that a text of the session names in backticks against what will be placed.
A backticked token counts as a path if it holds a slash or ends in a file suffix. It is resolved, in this order, as
(1) a repository-relative path that exists now; (2) a path under the evidence folder that is a planned destination:
the session's staging map (stage_neh.py listall), the nanoda plan (stage_nanoda_neh.py, run in check mode inside
this process), the subagent's staging map, or one of the names that the placement itself creates (README.md,
MANIFEST.sha256, the generated files of the final inputs, process/subagent_staging/, subagent/report/); a token with
`*` must match at least one planned destination; a token ending in `/` must be a prefix of one. With a second
argument <prefix>, tokens are also tried under that folder of the evidence folder (for nanoda/README.md: nanoda/).
A bare file name that is the name of a file in one of the milestone's two source folders counts as resolved.
Prints every token it cannot resolve. Reads only; the two staging scripts are run in their listing modes.
usage: python3 -I readme_paths_check_neh.py <text file> <subagent stage map .tsv> [<prefix>]"""
import contextlib, fnmatch, io, os, re, runpy, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
R = SP + 'review_neh/'
EV = 'docs/m2_north_edge_history_shortest_gap_evidence/'
text = open(sys.argv[1], encoding='utf-8').read()
prefix = sys.argv[3] if len(sys.argv) > 3 else ''
dests = set()
out = subprocess.run([sys.executable, '-I', R + 'stage_neh.py', 'listall'], capture_output=True, text=True).stdout
for l in out.splitlines():
    if '\t' in l:
        dests.add(l.split('\t')[0])
n_map = len(dests)
argv = sys.argv
sys.argv = [R + 'stage_nanoda_neh.py', 'check', R + 'nanoda_README_v1_DRAFT.md']
buf = io.StringIO()
g = {}
real_exit = sys.exit
def catching_exit(*a):
    # the staging script ends its check mode with sys.exit: keep its globals (the plan) before it leaves
    g.update(sys._getframe(1).f_globals)
    raise SystemExit(*a)
sys.exit = catching_exit
try:
    with contextlib.redirect_stdout(buf):
        g.update(runpy.run_path(R + 'stage_nanoda_neh.py', run_name='__main__'))
except SystemExit:
    pass
sys.exit = real_exit
sys.argv = argv
assert 'plan' in g, 'the nanoda plan was not obtained'
nan = set('nanoda/' + d for _, d in g['plan']) | {'nanoda/logs/module-build-logs.txt', 'nanoda/manifests/exports_and_fixtures.sha256'}
dests |= nan
sub = set()
for l in open(sys.argv[2], encoding='utf-8'):
    d = l.split('\t')[0].strip()
    if d.startswith(EV):
        sub.add(d[len(EV):])
dests |= sub
FUTURE = {'README.md', 'MANIFEST.sha256'}
SOURCE_DIRS = ('TurmiteLean/Highways/PlateauNorthEdgeHistory/', 'scripts/plateau_north_edge_history/')
FUTURE_PREFIX = ('process/subagent_staging/', 'subagent/report/', 'process/briefs/')
GENERATED = ('orchestrator_checks/check_after_phase', 'orchestrator_checks/extra_', 'orchestrator_checks/check_subagent_stage_',
             'orchestrator_checks/main_text_check_output_v', 'process/subagent_handback_phase')
dirs = set()
for d in dests:
    parts = d.split('/')
    for i in range(1, len(parts)):
        dirs.add('/'.join(parts[:i]) + '/')
tokens = sorted(set(re.findall(r'`([^`\n]+)`', text)))
SUFFIX = re.compile(r'\.(txt|md|py|sh|lean|json|tsv|sha256|toml|jsonl)$')
cand = [t for t in tokens if ('/' in t or SUFFIX.search(t)) and ' ' not in t and not t.startswith('lake ')]
res = {'repository': 0, 'planned': 0, 'future': 0, 'generated': 0}
bad = []
for t in cand:
    tries = [t] + ([os.path.normpath(prefix + t) + ('/' if t.endswith('/') else '')] if prefix else [])
    ok = None
    for u in tries:
        v = u[len(EV):] if u.startswith(EV) else u
        if '*' not in u and os.path.exists(REPO + u.rstrip('/')):
            ok = 'repository'; break
        if '*' in v:
            if any(fnmatch.fnmatch(d, v) for d in dests):
                ok = 'planned'; break
            if v.startswith(GENERATED):
                ok = 'generated'; break
        elif v in dests or (v.endswith('/') and v in dirs):
            ok = 'planned'; break
        elif v in FUTURE or v.startswith(FUTURE_PREFIX):
            ok = 'future'; break
        elif v.startswith(GENERATED):
            ok = 'generated'; break
    if not ok:
        # a bare name or folder, written relative to the folder that the surrounding sentence names
        import glob
        base = set(d.rsplit('/', 1)[-1] for d in dests)
        if '/' not in t.rstrip('/') and (any(fnmatch.fnmatch(b, t) for b in base) or
                                         (t.endswith('/') and any(d.endswith('/' + t) or d == t for d in dirs))):
            ok = 'bare name of a planned destination'
        elif '/' not in t and any(fnmatch.fnmatch(g_, t) for g_ in
                                  ('check_after_phase1_output.txt', 'subagent_handback_phase1.txt', 'main_text_check_output_v1.txt')):
            ok = 'generated'
        elif t in ('subagent_staging/', 'report/', 'briefs/'):
            ok = 'future'
        elif os.path.exists(REPO + EV + t) or ('*' in t and glob.glob(REPO + t)):
            ok = 'repository'
        elif t == 'docs/m2_north_edge_history_shortest_gap_report.md':
            ok = 'future'
        elif (t.startswith('.') and '/' not in t) or t.startswith('lean/') or t.startswith('leanprover/'):
            ok = 'not a path (a suffix, a branch name or the toolchain name)'
    if not ok and '/' not in t and any(os.path.isfile(REPO + d + t) for d in SOURCE_DIRS):
        ok = 'bare name of a source file of the milestone'
    if ok:
        res[ok] = res.get(ok, 0) + 1
    else:
        bad.append(t)
print('planned destinations: %d (session map %d, nanoda plan %d, subagent map %d)' % (len(dests), n_map, len(nan), len(sub)))
print('backticked tokens: %d | of them path-like: %d | resolved: %s | NOT resolved: %d' % (len(tokens), len(cand), res, len(bad)))
for b in bad:
    print('   NOT RESOLVED: ' + b)
