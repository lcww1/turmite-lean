#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): fill the Phase 3 brief (the runs
of record) from files, so that no figure is retyped.
usage: python3 -I make_brief_phase3_neh.py <stands file> <output of make_checkout_neh.sh>
  <stands file>: my text for section 1 ("What stands after Phase 2"), written after my review of hand-back 2; it is
                 taken as it is (its lines are the bullets before the FROZEN list).
  <output of make_checkout_neh.sh>: the facts on the disposable checkout are cut from its lines.
The seven frozen files are read from the repository now: lines, bytes, sha256; they must equal the digest file
review_neh/frozen_eight.sha256 (written by me after Phase 2) and the copies in the checkout. The time of my check of
the 44 commission-named baseline paths is the modification time of its output file. Requires an existing, empty
SP/neh_inputs_phase3; writes brief_neh_phase3.md there through fill_quotes_neh.py. Text and digests only."""
import hashlib, os, re, subprocess, sys, time

SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
R = SP + 'review_neh/'
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
CK = SP + 'neh_checkout/'
OUT_DIR = SP + 'neh_inputs_phase3/'
SEVEN = ['TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean',
         'TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean',
         'scripts/plateau_north_edge_history/KernelAudit.lean',
         'scripts/plateau_north_edge_history/TheoremStatements.lean',
         'scripts/plateau_north_edge_history/check_outputs.py',
         'scripts/plateau_north_edge_history/expected_theorem_statements.txt',
         'scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh']
stands_file, ck_out = sys.argv[1:3]
assert os.path.isdir(OUT_DIR) and not os.listdir(OUT_DIR), 'neh_inputs_phase3 must exist and be empty'
sha = lambda b: hashlib.sha256(b).hexdigest()

frozen = dict((l.rstrip('\n').split('  ', 1)[1], l.split('  ', 1)[0]) for l in open(R + 'frozen_eight.sha256', encoding='utf-8'))
rows = []
for f in SEVEN:
    b = open(REPO + f, 'rb').read()
    assert sha(b) == frozen[f], ('differs from frozen_eight.sha256', f)
    assert open(CK + f, 'rb').read() == b, ('the checkout copy differs', f)
    rows.append('  - `%s`: %s lines, %s bytes, sha256 `%s`' % (f, format(b.count(b'\n'), ','), format(len(b), ','), sha(b)))
print('seven frozen files read; each equals frozen_eight.sha256 and its copy in the checkout')

ck = open(ck_out, encoding='utf-8').read()
def one(pattern):
    m = re.search(pattern, ck, flags=re.M)
    assert m, pattern
    return m
start = one(r'^start (\d{4}-\d\d-\d\d) (\d\d:\d\d:\d\d) GMT$')
end = one(r'^end (\d{4}-\d\d-\d\d) (\d\d:\d\d:\d\d) GMT$')
head = one(r'^clone made; its HEAD: ([0-9a-f]{40}) \| branch: (\S*)$')
counts = one(r'^clone: tracked files (\d+) \| status entries (\d+)$')
trees = one(r'^trees equal \(clone HEAD\^\{tree\} = repository HEAD\^\{tree\}\): ([0-9a-f]{40}) ([0-9a-f]{40})$')
new = one(r'^new files compared by sha256: (\d+) \| differing: (\d+)$')
build = one(r"^build directory copied: files in the repository's (\d+) \| in the clone's (\d+)$")
after = one(r'^status of the clone after the copy \(expect the same 3 lines; \.lake is ignored\): (\d+)$')
dest = one(r'^the verifier\'s destination in the clone does not exist: (yes)$')
names = one(r"^names in the clone's docs/ that hold north_edge: (\d+)$")
rec = one(r'^REC made: entries (\d+)$')
chain = one(r'^no directory on the chain from REC up to / directly holds a toolchain\.txt$')
assert trees.group(1) == trees.group(2) and new.group(1) == '8' and new.group(2) == '0' and after.group(1) == '3' and rec.group(1) == '0'
assert build.group(1) == build.group(2)
day = lambda m: ('' if m.group(1) == '2026-12-10' else m.group(1) + ' ') + m.group(2)
facts = '\n'.join([
    '  - a local clone of the repository (`git clone --no-hardlinks` of the local path: objects copied, no network), HEAD',
    '    `%s`, %s tracked files, %s status entries when made, its tree equal to the' % (head.group(1), format(int(counts.group(1)), ','), counts.group(2)),
    '    repository\'s HEAD tree;',
    '  - plus byte copies of the %s new files (the two modules, the five driver files, the verbatim record), each' % new.group(1),
    '    compared by sha256 with the repository\'s file (%s differing); its status then shows exactly %s lines, the' % (new.group(2), after.group(1)),
    '    three that step 0 names;',
    '  - plus a copy of the repository\'s `.lake/build` directory (%s files in each), so that the verifier does not' % format(int(build.group(1)), ','),
    '    compile the library afresh there: its Lake jobs find built objects. `.lake` is ignored by git;',
    '  - none of the author\'s untracked files; the verifier\'s destination does not exist in it, and %s name in its' % names.group(1),
    '    `docs/` holds `north_edge` (the record).'])
paths_time = time.strftime('%H:%M:%S', time.gmtime(os.path.getmtime(R + 'inherited_44_lstree.txt')))
build_note = ('(By your Phase 1 account the repository build, 35 jobs, does not reach the new directory, so this build\n'
              '   does not compile the two new modules; their explicit builds of record are the new driver\'s own in run 8: say\n'
              '   which lines of `A/record_neh_run.txt` show them.)')
stands = open(stands_file, encoding='utf-8').read().rstrip('\n')
assert '@@' not in stands and '{{' not in stands
keys = {'STANDS': stands, 'FROZEN': '\n'.join(rows), 'CK_TIME': day(start) + ' GMT', 'CK_FACTS': facts,
        'REC_TIME': day(end) + ' GMT', 'PATHS_TIME': paths_time, 'BUILD_NOTE': build_note}
for k, v in keys.items():
    print('   %s = %s' % (k, v.split('\n')[0][:150] + (' ...' if '\n' in v else '')))
out = OUT_DIR + 'brief_neh_phase3.md'
r = subprocess.run(['python3', '-I', R + 'fill_quotes_neh.py', R + 'brief_neh_phase3_TEMPLATE.md', out] + ['%s=%s' % kv for kv in keys.items()],
                   capture_output=True, text=True)
print(r.stdout.strip(), r.stderr.strip()[-600:])
assert r.returncode == 0
b = open(out, 'rb').read()
print('written %s: %d lines, %d bytes, sha256 %s' % (out, b.count(b'\n'), len(b), sha(b)))
