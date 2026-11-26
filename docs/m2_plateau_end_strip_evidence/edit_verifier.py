"""The six edits of scripts/verify_parity.sh for the m2-plateau-end-strip milestone (Phase 3 brief, step 2), each an
ASSERTED single replacement or insertion at an anchor that occurs exactly once in the baseline text. After the
previous milestone's docs/m2_plateau_reduction_evidence/edit_verifier.py (a read-only model). Like it, this script
starts no process: the baseline is checked against the orchestrator's hash list B/tracked.sha256 here, and against
the HEAD blob by a separate git command. The texts inserted by edits (iv), (v) and (vi) are not retyped: they are read
from the Phase 3 brief (its lines 106-109 and its two fenced code blocks, fences asserted). The one change to the
brief's python block is the one the brief asks for: its placeholder `<THE PATTERN FIXED IN STEP 1(d)>` is replaced by
the pattern fixed after the dry run of step 1(d), which found no audited name outside
TurmiteLean.Highways.PlateauSeparation (no foreign name, so the narrow pattern and no extra comment line).
 (i)   header milestone list: '# m6-stage13-reachability-exclusion, m2-growth-clock-integration and
       m2-plateau-reduction milestones).' becomes '... m2-growth-clock-integration, m2-plateau-reduction and
       m2-plateau-end-strip milestones).', re-wrapped greedily within the widest of the neighbouring header lines 2-17;
 (ii)  header archive list: docs/m2_plateau_reduction_evidence and docs/m2_plateau_separation_audit_evidence after
       docs/m2_growth_clock_integration_evidence, re-wrapped greedily within the widest line of that list;
 (iii) python list `historical`: the same two entries appended (77 entries, counted from the file);
 (iv)  the '# Verification:' paragraph: the brief's four-line sentence before '# Nothing outside turmite-lean is read or
       written.';
 (v)   the brief's eight-line shell block directly after the plateau-reduction TheoremStatements line;
 (vi)  the brief's 29-line python block, placeholder replaced, directly before
       "print(f'Proof-source scan passed for {len(plateau)} plateau-reduction Lean files.')".
Writes the edited text to the given path in the scratch folder and prints a summary and the unified diff. No other file
is written. The record wording of the pattern is assembled at run time.
Usage: python3 -I edit_verifier.py <baseline verify_parity.sh> <B/tracked.sha256> <Phase 3 brief> <out path>"""
import difflib, hashlib, re, sys

src, hl, brief_path, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
raw = open(src, 'rb').read()
print('opened:', src)
listed = [l.split('  ', 1)[0] for l in open(hl, encoding='utf-8').read().split('\n')
          if l.endswith('  scripts/verify_parity.sh')]
print('opened:', hl, '; baseline hash of scripts/verify_parity.sh there:', listed)
assert len(listed) == 1 and hashlib.sha256(raw).hexdigest() == listed[0], 'baseline sha256 mismatch'
t = raw.decode('utf-8')

brief = open(brief_path, encoding='utf-8').read().split('\n')
print('opened:', brief_path)
def fenced(open_line, close_line, fence):
    assert brief[open_line - 1] == fence, (open_line, brief[open_line - 1])
    assert brief[close_line - 1] == '```', (close_line, brief[close_line - 1])
    return '\n'.join(brief[open_line:close_line - 1]) + '\n'
sentence_lines = []
for n in (106, 107, 108, 109):
    s = brief[n - 1].strip()
    assert s.startswith('`# ') and s.endswith('`'), (n, s)
    sentence_lines.append(s[1:-1])
sentence = '\n'.join(sentence_lines) + '\n'
shell_block = fenced(112, 121, '```sh')
python_block = fenced(124, 154, '```python')
assert shell_block.count('\n') == 8 and python_block.count('\n') == 29, (shell_block.count('\n'), python_block.count('\n'))
PLACEHOLDER = '<THE PATTERN FIXED IN STEP 1(d)>'
WORD = 'ax' + 'ioms'
PATTERN = ('r"^\'(_private\\.)?TurmiteLean\\.Highways\\.PlateauSeparation\\.[^ ]+\' (does not depend on any ' + WORD
           + '|depends on ' + WORD + ': \\[.*\\])$"')
assert python_block.count(PLACEHOLDER) == 1, 'placeholder not exactly once'
python_block = python_block.replace(PLACEHOLDER, PATTERN)
print('placeholder replaced by the pattern fixed in step 1(d):', PATTERN)

def once(text, a, b):
    assert text.count(a) == 1, ('not exactly one occurrence', a)
    return text.replace(a, b)

def wrap(words, width):
    lines, cur = [], '#'
    for w in words:
        if len(cur) + 1 + len(w) <= width:
            cur += ' ' + w
        else:
            lines.append(cur)
            cur = '# ' + w
    lines.append(cur)
    return '\n'.join(lines) + '\n'

old_lines = t.split('\n')
header_width = max(len(l) for l in old_lines[1:17])
OLD_I = '# m6-stage13-reachability-exclusion, m2-growth-clock-integration and m2-plateau-reduction milestones).\n'
NEW_I = wrap('m6-stage13-reachability-exclusion, m2-growth-clock-integration, m2-plateau-reduction and '
             'm2-plateau-end-strip milestones).'.split(' '), header_width)
arch_start = next(k for k, l in enumerate(old_lines) if 'must not be a historical evidence archive' in l)
arch_end = next(k for k, l in enumerate(old_lines) if l.endswith(') or a path'))
archive_width = max(len(l) for l in old_lines[arch_start:arch_end + 1])
OLD_II = '# docs/m6_nanoda_audit_record_evidence, docs/m2_growth_clock_integration_evidence) or a path\n'
NEW_II = wrap('docs/m6_nanoda_audit_record_evidence, docs/m2_growth_clock_integration_evidence, '
              'docs/m2_plateau_reduction_evidence, docs/m2_plateau_separation_audit_evidence) or a path'.split(' '),
              archive_width)
OLD_III = "              'docs/m2_growth_clock_integration_evidence']\n"
NEW_III = ("              'docs/m2_growth_clock_integration_evidence', 'docs/m2_plateau_reduction_evidence',\n"
           "              'docs/m2_plateau_separation_audit_evidence']\n")

e = t
e = once(e, OLD_I, NEW_I)                                    # (i)
e = once(e, OLD_II, NEW_II)                                  # (ii)
e = once(e, OLD_III, NEW_III)                                # (iii)
anchor_iv = '# Nothing outside turmite-lean is read or written.\n'
e = once(e, anchor_iv, sentence + anchor_iv)                 # (iv)
anchor_v = 'lake env lean scripts/plateau/TheoremStatements.lean > "$EVIDENCE/plateau_theorem_statements.txt"\n'
e = once(e, anchor_v, anchor_v + shell_block)                # (v)
anchor_vi = "print(f'Proof-source scan passed for {len(plateau)} plateau-reduction Lean files.')\n"
e = once(e, anchor_vi, python_block + anchor_vi)             # (vi)

# ---- checks of the result
added = ['docs/m2_plateau_reduction_evidence', 'docs/m2_plateau_separation_audit_evidence']
hist_old = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", t, flags=re.S).group(1))
hist_new = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", e, flags=re.S).group(1))
assert len(hist_old) == 75 and hist_new == hist_old + added, (len(hist_old), len(hist_new))
new_lines = e.split('\n')
hdr_end_old = next(k for k, l in enumerate(old_lines) if l.endswith('milestones).'))
hdr_end_new = next(k for k, l in enumerate(new_lines) if l.endswith('milestones).'))
hdr_old = re.findall(r'm[0-9]-[\w-]+', '\n'.join(old_lines[:hdr_end_old + 1]))
hdr_new = re.findall(r'm[0-9]-[\w-]+', '\n'.join(new_lines[:hdr_end_new + 1]))
assert hdr_new == hdr_old + ['m2-plateau-end-strip'], hdr_new[-3:]
na_start = next(k for k, l in enumerate(new_lines) if 'must not be a historical evidence archive' in l)
na_end = next(k for k, l in enumerate(new_lines) if l.endswith(') or a path'))
arch_old = re.findall(r'docs/[\w]+', '\n'.join(old_lines[arch_start:arch_end + 1]))
arch_new = re.findall(r'docs/[\w]+', '\n'.join(new_lines[na_start:na_end + 1]))
assert arch_new == arch_old + added, arch_new[-3:]
for first in ('Symbols', 'WordWalker', 'Geometry'):
    lo = re.search(r'^for module in (' + first + r' .*); do$', t, flags=re.M).group(1).split()
    ln = re.search(r'^for module in (' + first + r' .*); do$', e, flags=re.M).group(1).split()
    assert ln == lo, first + ' compile loop changed'
block_start = e.index("EVIDENCE=\"$EVIDENCE\" python3 - <<'PY'\n")
assert e.index('import os\n', block_start) < e.index(python_block, block_start), 'import os does not precede (vi)'
assert e.index(anchor_v) < e.index(shell_block) < block_start, 'shell block not before the python heredoc'
sm = difflib.SequenceMatcher(a=old_lines, b=new_lines, autojunk=False)
removed = [old_lines[i] for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag in ('replace', 'delete') for i in range(i1, i2)]
inserted = [new_lines[j] for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag in ('replace', 'insert') for j in range(j1, j2)]
expected_removed = [OLD_I.rstrip('\n'), OLD_II.rstrip('\n'), OLD_III.rstrip('\n')]
assert sorted(removed) == sorted(expected_removed), removed
open(out, 'x', encoding='utf-8').write(e)
print('header milestones: %d -> %d (last: %s)' % (len(hdr_old), len(hdr_new), hdr_new[-1]))
print('header archive list entries: %d -> %d (last three: %s)' % (len(arch_old), len(arch_new), ', '.join(arch_new[-3:])))
print('historical entries: %d -> %d (the 76th and 77th: %s)' % (len(hist_old), len(hist_new), ', '.join(hist_new[-2:])))
print('the three compile loops (Parity, growth clock, plateau reduction): unchanged')
print('baseline lines re-worded or re-closed (removed by the diff): %d; lines inserted or replacing: %d'
      % (len(removed), len(inserted)))
for r in removed:
    print('  removed: %r' % r)
print('new lines of (i): %r; width limit (widest of header lines 2-17): %d' % (NEW_I, header_width))
print('new lines of (ii): %r; width limit (widest line of the archive list): %d' % (NEW_II, archive_width))
print('new lines of (iii): %r' % NEW_III)
print('lines: %d -> %d; bytes: %d -> %d' % (t.count('\n'), e.count('\n'), len(raw), len(e.encode('utf-8'))))
print('baseline sha256:', hashlib.sha256(raw).hexdigest())
print('edited sha256:', hashlib.sha256(e.encode('utf-8')).hexdigest())
print('written:', out)
sys.stdout.writelines(difflib.unified_diff(t.splitlines(True), e.splitlines(True), 'baseline', 'edited'))
