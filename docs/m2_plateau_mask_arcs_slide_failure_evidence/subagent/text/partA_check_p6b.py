# partA_check_p6b.py -- Phase 6b, Part A. (1) Applies the session's two normal-format diff files to the texts of
# SP/psf_stage_1 (checking every removed line) and compares the result with the texts of SP/psf_stage_2 byte for
# byte; an independent difflib comparison lists the changed line ranges. (2) Compares the two MANIFESTs. (3) Prints
# what the changed passages rely on: the files they name in psf_stage_2 and the relevant lines of those files.
# Reads only; writes A/final_work/partA_p6b_out.txt. Starts no process.
import difflib
import hashlib
import re

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
SP = A.rsplit('/', 1)[0]
S1, S2 = SP + '/psf_stage_1', SP + '/psf_stage_2'
EVR = 'docs/m2_plateau_mask_arcs_slide_failure_evidence/'
OUT = A + '/final_work/partA_p6b_out.txt'
out = []
emit = out.append
PAIRS = [('README', EVR + 'README.md', SP + '/psf_final/earlier_versions/changes_second_to_third_README.diff.txt'),
         ('commit message', EVR + 'process/commit_message.txt',
          SP + '/psf_final/earlier_versions/changes_second_to_third_commit_message.diff.txt')]
HUNK = re.compile(r'^(\d+)(?:,(\d+))?([acd])(\d+)(?:,(\d+))?$')


def apply_normal_diff(old_lines, diff_text):
    """Apply a normal (ed-free) diff; every '<' line must equal the old line it removes."""
    hunks, lines, i = [], diff_text.split('\n'), 0
    while i < len(lines):
        m = HUNK.match(lines[i])
        if not m:
            assert lines[i] == '', ('unexpected diff line', i, lines[i])
            i += 1
            continue
        a1 = int(m.group(1)); a2 = int(m.group(2) or a1); op = m.group(3)
        b1 = int(m.group(4)); b2 = int(m.group(5) or b1)
        i += 1
        rem, add = [], []
        while i < len(lines) and lines[i].startswith('< '):
            rem.append(lines[i][2:]); i += 1
        if i < len(lines) and lines[i] == '---':
            i += 1
        while i < len(lines) and lines[i].startswith('> '):
            add.append(lines[i][2:]); i += 1
        hunks.append((a1, a2, op, b1, b2, rem, add))
    new, pos = [], 0  # pos: index into old_lines (0-based) already copied
    for a1, a2, op, b1, b2, rem, add in hunks:
        start = a1 if op == 'a' else a1 - 1  # 'a' inserts after line a1
        new.extend(old_lines[pos:start])
        if op in 'cd':
            assert old_lines[a1 - 1:a2] == rem, ('removed lines differ', a1, a2)
            pos = a2
        else:
            pos = start
        if op in 'ca':
            assert len(add) == b2 - b1 + 1, ('added count', b1, b2)
            new.extend(add)
    new.extend(old_lines[pos:])
    return new, hunks


for title, rel, diff_path in PAIRS:
    t1 = open(S1 + '/place/' + rel, encoding='utf-8').read()
    t2 = open(S2 + '/place/' + rel, encoding='utf-8').read()
    d = open(diff_path, encoding='utf-8').read()
    applied, hunks = apply_normal_diff(t1.split('\n'), d)
    same = '\n'.join(applied) == t2
    emit('%s: stage 1 sha256 %s (%d lines), stage 2 sha256 %s (%d lines)' % (
        title, hashlib.sha256(t1.encode()).hexdigest()[:16], t1.count('\n'),
        hashlib.sha256(t2.encode()).hexdigest()[:16], t2.count('\n')))
    emit('  diff file %s: %d hunks %r; applied to stage 1 it gives stage 2 byte for byte: %s' % (
        diff_path.rsplit('/', 1)[1], len(hunks), ['%d,%d%s%d,%d' % h[:5] for h in hunks], same))
    sm = difflib.SequenceMatcher(a=t1.split('\n'), b=t2.split('\n'), autojunk=False)
    ops = [(tag, i1 + 1, i2, j1 + 1, j2) for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag != 'equal']
    emit('  difflib, independently: %d changed ranges %r' % (len(ops), ops))

m1 = {}
for line in open(S1 + '/MANIFEST.txt', encoding='utf-8').read().split('\n'):
    if line.strip():
        left, src = line.split('  <-  ', 1); sha, size, path = left.split('  ', 2); m1[path] = (sha, int(size), src)
m2 = {}
for line in open(S2 + '/MANIFEST.txt', encoding='utf-8').read().split('\n'):
    if line.strip():
        left, src = line.split('  <-  ', 1); sha, size, path = left.split('  ', 2); m2[path] = (sha, int(size), src)
emit('')
emit('MANIFEST 1: %d lines; MANIFEST 2: %d lines' % (len(m1), len(m2)))
emit('  only in 2: %r' % sorted(p[len(EVR):] for p in set(m2) - set(m1)))
emit('  only in 1: %r' % sorted(p[len(EVR):] for p in set(m1) - set(m2)))
emit('  in both, changed: %r' % sorted(p[len(EVR):] for p in set(m1) & set(m2) if m1[p][0] != m2[p][0]))
bad = []
for p, (sha, size, src) in m2.items():
    data = open(S2 + '/place/' + p, 'rb').read()
    if hashlib.sha256(data).hexdigest() != sha or len(data) != size:
        bad.append(p)
emit('  stage 2 files differing from their MANIFEST line: %d; sources in SP/psf/: %d' % (
    len(bad), sum(1 for v in m2.values() if v[2].startswith('SP/psf/') or v[2].startswith(A))))
groups = {}
for p in m2:
    g = p[len(EVR):].split('/')[0]
    groups[g] = groups.get(g, 0) + 1
emit('  groups: %r' % groups)
emit('')


def show(rel, pattern, limit=12):
    p = S2 + '/place/' + EVR + rel
    try:
        body = open(p, encoding='utf-8', errors='replace').read().split('\n')
    except OSError:
        emit('== %s: ABSENT' % rel)
        return
    hits = [(i + 1, l) for i, l in enumerate(body) if re.search(pattern, l)]
    emit('== %s (%d lines; %d matching %r)' % (rel, len(body), len(hits), pattern))
    for i, l in hits[:limit]:
        emit('    %4d: %s' % (i, l[:160]))


for rel in sorted(p[len(EVR):] for p in m2 if '/check_' in p):
    emit('state check: ' + rel)
show('orchestrator_checks/check_after_phase6_output.txt', r'entries|OK|modified|staged|1514|8136|7452', 14)
show('orchestrator_checks/check_before_final_placement_output.txt', r'entries|modified|staged|Written|written|GMT', 8)
for rel in sorted(p[len(EVR):] for p in m2 if '/briefs/' in p or 'session_text_versions' in p):
    emit('process file: ' + rel + '  <-  ' + m2[EVR + rel][2])
show('process/session_decisions_on_readings.txt', r'DECISIONS|^ ?\d+ |READING', 40)
show('process/my_failures.txt', r'reading|twenty|20 |finding|fault|second', 20)
show('process/orchestrator_transcript_audits.txt', r'Phase 6|phase 6|PHASE 6', 10)
open(OUT, 'w', encoding='utf-8').write('\n'.join(out) + '\n')
print('written:', OUT, '(%d lines)' % len(out))
