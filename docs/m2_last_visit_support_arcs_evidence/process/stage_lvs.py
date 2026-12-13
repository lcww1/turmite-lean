#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): build the staging tree of the milestone's files that are not
yet in the worktree, in scratch, and the evidence manifest. The mechanics are those of the previous Lean round's
staging script (stage_neh.py); the session's map is read from a file.

usage: python3 -I stage_lvs.py list <session map .tsv>
       python3 -I stage_lvs.py write <N> <session map .tsv> <report source file> <the subagent's stage folder name: stage_<k>> [over_first_placement]

Added 2026-12-13 after the stopped first commit attempt: with the last word `over_first_placement` the script accepts
destinations under the evidence folder (and the report) that exist in the worktree from the first placement; it still
writes only into scratch. Without that word it behaves as before.

The session map has one line per file: destination relative to the evidence folder, TAB, absolute source, TAB,
`required` or `optional` (an optional entry is taken only if its source exists when the script runs). `list` prints
the missing sources, the empty sources and the naming faults, and writes nothing. `write` creates
SP/lvs_stage_<N>/place/ (which must not exist) and copies into it, at repository-relative paths: (1) the session's
files of the map; (2) the session's staged nanoda evidence (SP/lvs_orch_evidence/nanoda); (3) the subagent's staging
tree (SP/lvs/stage_<k>/place), file by file, each checked against the subagent's own MANIFEST.txt (sha256 and size);
(3b) the subagent's staging records (left-out list, notes if any, manifest and map) under process/subagent_staging/;
(4) the report. It refuses a destination that exists in the worktree or is claimed twice, a name outside
[A-Za-z0-9_.-], a forbidden suffix (.lean, .olean, .ilean, .ndjson) under docs/, and a link. Then it writes the
evidence manifest MANIFEST.sha256 (one line per file: sha256, two spaces, size in bytes, two spaces,
repository-relative path) for EVERY file of the milestone except the manifest itself: the staged files and the files
already placed in the worktree (the verbatim record, the two modules, the five driver files). Copies are byte copies
with mode 644. No file content is displayed. The printed breakdown sums to the printed total (asserted)."""
import hashlib, os, pathlib, re, shutil, sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
REPO = pathlib.Path('/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean')
EV = 'docs/m2_last_visit_support_arcs_evidence/'
REPORT = 'docs/m2_last_visit_support_arcs_report.md'
PLACED = ['docs/m2_last_visit_support_arcs_instruction_verbatim.md',
          'TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean',
          'TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean',
          'scripts/plateau_last_visit_support_arcs/KernelAudit.lean', 'scripts/plateau_last_visit_support_arcs/TheoremStatements.lean',
          'scripts/plateau_last_visit_support_arcs/check_outputs.py', 'scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt',
          'scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh']
BAD = ('.lean', '.olean', '.ilean', '.ndjson')
PR = EV + 'process/'
NAME = re.compile(r'^[A-Za-z0-9_.-]+$')
REPLACE = sys.argv[-1] == 'over_first_placement'


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def faults(dst):
    out = []
    if any(not NAME.match(part) for part in dst.split('/')):
        out.append('name')
    if dst.startswith('docs/') and dst.endswith(BAD):
        out.append('suffix')
    if (REPO / dst).is_symlink():
        out.append('a link in the worktree')
    elif (REPO / dst).exists() and not (REPLACE and (dst.startswith(EV) or dst == REPORT)):
        out.append('exists in the worktree')
    return out


def read_map(path):
    M, absent = [], []
    for i, l in enumerate(open(path, encoding='utf-8').read().split('\n'), 1):
        if not l.strip() or l.startswith('#'):
            continue
        f = l.split('\t')
        assert len(f) == 3 and f[2] in ('required', 'optional') and f[1].startswith('/'), 'map line %d' % i
        assert not f[0].startswith('/') and '..' not in f[0].split('/'), 'map line %d' % i
        if f[2] == 'optional' and not pathlib.Path(f[1]).is_file():
            absent.append(f[0]); continue
        M.append((EV + f[0], pathlib.Path(f[1])))
    return M, absent


mode = sys.argv[1]
if mode == 'list':
    M, absent = read_map(sys.argv[2])
    dsts = [d for d, s in M]
    dup = sorted(d for d in set(dsts) if dsts.count(d) > 1)
    missing = [d for d, s in M if not s.is_file()]
    empty = [d for d, s in M if s.is_file() and s.stat().st_size == 0]
    bad = [(d, faults(d)) for d, s in M if faults(d)]
    print('session map: %d destinations | claimed twice: %d | sources missing: %d | empty sources: %d | naming or existence faults: %d | optional entries absent: %d' % (
        len(M), len(dup), len(missing), len(empty), len(bad), len(absent)))
    for d in dup: print('   TWICE', d[len(EV):])
    for d in missing: print('   MISSING SOURCE for', d[len(EV):])
    for d in empty: print('   EMPTY SOURCE for', d[len(EV):])
    for d, f in bad: print('   FAULT', f, d)
    for d in absent: print('   optional, absent:', d)
    tops = {}
    for d in dsts:
        k = d[len(EV):].split('/')[0] if '/' in d[len(EV):] else '(top level)'
        tops[k] = tops.get(k, 0) + 1
    print('by folder:', dict(sorted(tops.items())))
    sys.exit(0)

assert mode == 'write'
N, mapfile, report_src, SUBSTAGE = sys.argv[2], sys.argv[3], pathlib.Path(sys.argv[4]), sys.argv[5]
assert re.match(r'^stage_[0-9]+$', SUBSTAGE) and report_src.is_absolute()
M, absent = read_map(mapfile)
root = SP / ('lvs_stage_%s' % N) / 'place'
assert not root.parent.exists(), 'staging root exists'
plan = list(M)
n_map = len(plan)
nan = SP / 'lvs_orch_evidence/nanoda'
n_nan = 0
for p in sorted(nan.rglob('*')):
    assert not p.is_symlink()
    if p.is_file():
        plan.append((EV + 'nanoda/' + p.relative_to(nan).as_posix(), p)); n_nan += 1
assert n_nan > 0, 'the staged nanoda evidence is missing'
sub = SP / 'lvs' / SUBSTAGE / 'place'
subman = {}
for l in open(SP / 'lvs' / SUBSTAGE / 'MANIFEST.txt', encoding='utf-8'):
    f = re.split(r'\s{2,}|\t', l.rstrip('\n'))
    if len(f) >= 3:
        subman[f[2].strip()] = (f[0], int(f[1]))
nsub = 0
for p in sorted(sub.rglob('*')):
    assert not p.is_symlink(), 'link in the subagent tree'
    if p.is_file():
        d = p.relative_to(sub).as_posix()
        assert d in subman and subman[d] == (sha(p), p.stat().st_size), 'not as in the subagent manifest: %s' % d
        plan.append((d, p)); nsub += 1
assert nsub == len(subman), 'the subagent manifest lists %d files, its tree holds %d' % (len(subman), nsub)
n_rec = 0
for name, src in (('left_out.txt', SP / 'lvs' / SUBSTAGE / 'left_out.txt'), ('NOTES.txt', SP / 'lvs' / SUBSTAGE / 'NOTES.txt'),
                  ('MANIFEST.txt', SP / 'lvs' / SUBSTAGE / 'MANIFEST.txt'),
                  ('stage_map.tsv', SP / 'lvs' / ('stage_map_%s.tsv' % SUBSTAGE.split('_')[1]))):
    if name == 'NOTES.txt' and not src.is_file():
        continue
    plan.append((PR + 'subagent_staging/' + name, src)); n_rec += 1
plan.append((REPORT, report_src))
dsts = [d for d, s in plan]
assert len(dsts) == len(set(dsts)), 'a destination is claimed twice: %s' % sorted(d for d in set(dsts) if dsts.count(d) > 1)[:5]
missing = [d for d, s in plan if not s.is_file()]
assert not missing, 'missing sources: %s' % missing[:8]
bad = [(d, faults(d)) for d, s in plan if faults(d)]
assert not bad, 'faults: %s' % bad[:8]
outside = [d for d in dsts if not (d.startswith(EV) or d == REPORT)]
assert not outside, 'destination outside the evidence folder: %s' % outside[:5]
for d, s in plan:
    out = root / d
    out.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(s, out)
    os.chmod(out, 0o644)
    assert sha(out) == sha(s)
rows = []
for d in sorted(dsts):
    rows.append((sha(root / d), (root / d).stat().st_size, d))
assert REPLACE or not (REPO / EV).exists(), 'the evidence folder exists in the worktree'
for d in sorted(PLACED):
    assert d not in dsts
    rows.append((sha(REPO / d), (REPO / d).stat().st_size, d))
rows.sort(key=lambda r: r[2])
man = root / (EV + 'MANIFEST.sha256')
assert not man.exists()
with open(man, 'w', encoding='utf-8') as f:
    for h, n, d in rows:
        f.write('%s  %d  %s\n' % (h, n, d))
os.chmod(man, 0o644)
with open(root.parent / 'stage_map.tsv', 'w', encoding='utf-8') as f:
    for d, s in sorted(plan):
        f.write('%s\t%s\n' % (d, s))
with open(root.parent / 'staged_paths.txt', 'w', encoding='utf-8') as f:
    for d in sorted(dsts + [EV + 'MANIFEST.sha256']):
        f.write(d + '\n')
assert len(plan) == n_map + n_nan + nsub + n_rec + 1
empty = [d for d in dsts if (root / d).stat().st_size == 0]
print('staged files: %d (session map %d, nanoda %d, subagent tree %d, the subagent\'s staging records %d, report 1) + the manifest' % (
    len(plan), n_map, n_nan, nsub, n_rec))
print('manifest lines: %d (staged %d + already placed %d source and record files)' % (len(rows), len(plan), len(PLACED)))
print('empty staged files: %d %s' % (len(empty), empty[:12]))
print('optional entries of the session map that were absent: %d %s' % (len(absent), absent))
print('bytes staged: %d | manifest sha256 %s' % (sum((root / d).stat().st_size for d in dsts), sha(man)))
print('staging root:', root)
