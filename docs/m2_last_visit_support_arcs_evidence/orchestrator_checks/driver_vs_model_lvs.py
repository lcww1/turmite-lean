#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): the five files of the new focused driver against the five of the model driver
(scripts/plateau_north_edge_history/), after the INVERSE of the permitted name replacements (three names, then the two
module names) applied to the new files. Prints, per file: sizes, digests, the counts of the new names, and every
remaining diff hunk in full.
Reads the ten files; writes nothing; starts no process.
usage: python3 -I driver_vs_model_lvs.py [max diff lines per file]"""
import difflib, hashlib, os, stat, sys
REPO = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
OLD, NEW = REPO + 'scripts/plateau_north_edge_history/', REPO + 'scripts/plateau_last_visit_support_arcs/'
PAIRS = [('KernelAudit.lean',) * 2, ('TheoremStatements.lean',) * 2, ('check_outputs.py',) * 2,
         ('expected_theorem_statements.txt',) * 2, ('verify_plateau_north_edge_history.sh', 'verify_plateau_last_visit_support_arcs.sh')]
INV = [('PlateauLastVisitSupportArcs', 'PlateauNorthEdgeHistory'), ('plateau_last_visit_support_arcs', 'plateau_north_edge_history'), ('last-visit-support-arcs', 'north-edge-history'),
       ('LastVisit', 'ColumnHistory'), ('SupportArcs', 'GapThreeCriterion')]   # the module names after the namespace
cap = int(sys.argv[1]) if len(sys.argv) > 1 else 400
listing = sorted(os.listdir(NEW))
print('entries of the new driver directory: %s' % listing)
print('exactly the five expected names: %s' % (listing == sorted(n for _, n in PAIRS)))
for o, n in PAIRS:
    a = open(OLD + o, encoding='utf-8').read()
    raw = open(NEW + n, 'rb').read()
    b = raw.decode('utf-8')
    st = os.lstat(NEW + n)
    print('\n===== %s (model %s)' % (n, o))
    print('new: %d bytes, %d lines, mode %o, regular file %s, sha256 %s' % (len(raw), b.count('\n'), stat.S_IMODE(st.st_mode), stat.S_ISREG(st.st_mode), hashlib.sha256(raw).hexdigest()))
    print('model: %d bytes, %d lines, mode %o' % (len(a.encode('utf-8')), a.count('\n'), stat.S_IMODE(os.lstat(OLD + o).st_mode)))
    print('counts in the new file: %s | old names left in the new file: %s | CR bytes %d | non-ASCII characters %d (model %d)' % (
        {x: b.count(x) for x, _ in INV}, {y: b.count(y) for _, y in INV}, raw.count(b'\r'),
        sum(1 for ch in b if ord(ch) > 126), sum(1 for ch in a if ord(ch) > 126)))
    for x, y in INV:
        b = b.replace(x, y)
    d = list(difflib.unified_diff(a.split('\n'), b.split('\n'), lineterm='', n=0))
    body = d[2:]    # the two file-header lines only (a removed Lean comment line also begins with ---)
    print('after the inverse replacements: identical %s | hunks %d | removed lines %d | added lines %d' % (
        a == b, sum(1 for l in body if l.startswith('@@')), sum(1 for l in body if l.startswith('-')), sum(1 for l in body if l.startswith('+'))))
    for l in body[:cap]:
        print('   ' + l[:330])
    if len(body) > cap:
        print('   ... %d further diff lines not shown' % (len(body) - cap))
