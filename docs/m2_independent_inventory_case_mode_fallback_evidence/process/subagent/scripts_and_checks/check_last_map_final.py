"""check_last_map_final.py -- Phase 5 step 3: check_last_map_p4b.py (Phase 3's checker with the report-file check)
with exactly these changes (applied by make_check_final.py): it checks A/last_map.tsv and
A/last_map_pending_final.txt (made by make_last_map_final.py), and adds two checks against
IN5/session_tree_list.txt: no destination of the map, and no file named in the pending list, is a path of the
session's staging list. Writes A/last_map_final_check_output.txt (mode 'x') and prints a summary. Reads the map,
the pending list
and the sources (sizes, regular-file test); places nothing. Checks: every line holds exactly two TAB-separated fields;
every source exists below SP as a regular file (no symlink) and lies outside the repository; no destination occurs
twice; no destination ends in a forbidden suffix (.lean .olean .ilean .ndjson); every destination lies in the evidence
folder EV or is the report file; no source is a disk image, a shim, a replica or part of the isolated copy, except the
fixture run's two outputs (the plan: "the fixture run's stream and transcript as labelled .txt files"); no source lies
in a derived working folder except its results.json; the sizes, by destination folder. ASCII.
Usage: python3 -I check_last_map_final.py"""
import os, sys

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
A = os.path.join(SP, 'iif')
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EV = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
REPORT = 'docs/m2_independent_inventory_case_mode_fallback_report.md'
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
OUT = open(os.path.join(A, 'last_map_final_check_output.txt'), 'x', encoding='utf-8')
RES = []


def say(s=''):
    OUT.write(s + chr(10))
    print(s)


def check(ok, what):
    RES.append(ok)
    say(('ok   ' if ok else 'FAIL ') + what)


rows = []
bad_lines = []
for n, line in enumerate(open(os.path.join(A, 'last_map.tsv'), encoding='utf-8').read().split(chr(10)), 1):
    if line == '':
        continue
    f = line.split(chr(9))
    if len(f) != 2:
        bad_lines.append(n)
        continue
    rows.append((f[0], f[1]))
say(f'check_last_map_final.py -- {len(rows)} rows in A/last_map.tsv')
check(not bad_lines, f'every line holds exactly two TAB-separated fields (bad lines: {bad_lines})')
missing, links, inside_repo = [], [], []
for d, s in rows:
    p = os.path.join(SP, s)
    rp = os.path.realpath(p)
    if not os.path.lexists(p):
        missing.append(s)
    elif os.path.islink(p) or not os.path.isfile(p):
        links.append(s)
    if rp == REPO or rp.startswith(REPO + os.sep):
        inside_repo.append(s)
check(not missing, f'every source exists below SP ({len(missing)} missing: {missing[:5]})')
check(not links, f'every source is a regular file, no symlink ({links[:5]})')
check(not inside_repo, f'no source lies inside the repository ({inside_repo[:5]})')
dests = [d for d, s in rows]
twice = sorted({d for d in dests if dests.count(d) > 1})
check(not twice, f'no destination occurs twice ({twice[:5]})')
forb = [d for d in dests if d.endswith(FORBIDDEN)]
check(not forb, f'no destination ends in a forbidden suffix {FORBIDDEN} ({forb[:5]})')
outside = [d for d in dests if not (d.startswith(EV + '/') or d == REPORT)]
check(not outside, f'every destination lies in {EV}/ or is the report file ({outside[:5]})')
check(dests.count(REPORT) == 1, f'the report file is mapped exactly once ({[s for d, s in rows if d == REPORT]})')
iso = [s for d, s in rows if '/iso/' in s or s.startswith('iif/w3/iso') or s.startswith('iif/w2/iso')]
iso_ok = all(d.startswith(EV + '/regression/audit/fixture_run/LABELLED_fixture_run_') for d, s in rows if s in iso)
check(len(iso) == 2 and iso_ok, f'the isolated copy is a source only for the fixture run\'s two labelled outputs ({iso})')
excluded = [s for d, s in rows if s.endswith('.dmg') or '/mnt/' in s or '/shims/' in s or '/replica/' in s
            or '/iso_pristine/' in s]
check(not excluded, f'no disk image, mount, shim, replica or pristine copy is a source ({excluded[:5]})')
derived = [s for d, s in rows if '/derived/' in s and not s.endswith('/results.json')]
check(not derived, f'from the derived working folders only results.json files are sources ({derived[:5]})')
named = [d for d in dests if 'report' in os.path.basename(d).lower()]
say(f'  destinations whose name holds "report": {named}')
total = 0
by = {}
for d, s in rows:
    size = os.path.getsize(os.path.join(SP, s)) if os.path.isfile(os.path.join(SP, s)) else 0
    total += size
    folder = os.path.dirname(d)
    n, b = by.get(folder, (0, 0))
    by[folder] = (n + 1, b + size)
say(f'  total: {len(rows)} files, {total} bytes')
for folder in sorted(by):
    n, b = by[folder]
    say(f'  {folder}/: {n} files, {b} bytes')
errs = [os.path.join(A, 'w3', 'runs', x) for x in sorted(os.listdir(os.path.join(A, 'w3', 'runs')))
        if 'driver' in x and x.endswith('.err')]
say(f'  w3 driver runs: {len(errs)} standard-error files, {sum(1 for e in errs if os.path.getsize(e) == 0)} of them '
    'empty (an empty one is not mapped)')
theirs = [l.split('  <-  ')[0] for l in open(os.path.join(SP, 'iif_inputs_phase5', 'session_tree_list.txt'),
                                              encoding='utf-8').read().split(chr(10)) if l and not l.startswith('#')]
shared = sorted(set(dests) & set(theirs))
check(not shared, f'no destination of this map is a path of the session\'s staging list ({len(theirs)} paths; shared: {shared[:5]})')
pending = [l for l in open(os.path.join(A, 'last_map_pending_final.txt'), encoding='utf-8').read().split(chr(10))[1:] if l]
named = []
for l in pending:
    head = l.split('  -- ')[0]
    toks = __import__('re').findall(r'[\w./-]+\.(?:txt|py|tsv)', head)
    base = os.path.dirname(toks[0]) if toks and '/' in toks[0] else ''
    named += [t if '/' in t else base + '/' + t for t in toks]
clash = sorted(set(named) & set(theirs))
check(not clash, f'no file named in the pending list is a path of the session\'s staging list ({len(named)} named: {clash[:5]})')
say(f'  pending items: {len(pending)}')
for p in pending:
    say(f'    {p}')
say(f'RESULT: {sum(RES)} checks met, {len(RES) - sum(RES)} not met')
OUT.close()
sys.exit(0 if all(RES) else 1)
