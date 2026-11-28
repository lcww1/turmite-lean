"""The six edits of scripts/verify_parity.sh for the m2-plateau-terminal-sliding milestone (Phase 2 brief, step 2), each
an ASSERTED single replacement or insertion at an anchor that occurs exactly once in the baseline text. After the
previous milestone's docs/m2_plateau_first_single_pass_evidence/edit_verifier.py (a read-only model). Like it, this
script starts no process: the baseline is checked against the measured sha256 and against the orchestrator's hash list
B/tracked.sha256 here (and against the HEAD blob by a separate git command). The texts inserted by edits (iv), (v) and
(vi) are not retyped: they were written by the orchestrating session in its Phase 2 brief and are read from it (its
lines 168-171 and its two fenced code blocks, lines 174-183 and 186-214, fences asserted). The one change to the brief's
python block is the one the brief asks for: its placeholder `<THE PATTERN FIXED IN STEP 1(d)>` is replaced by the
pattern fixed after the dry run of step 1(d), which found no audited name outside
TurmiteLean.Highways.PlateauTerminalSliding and no private name (so the narrowest pattern: no private prefix, no extra
comment line).
 (i)   header milestone list: '# m6-stage13-reachability-exclusion, m2-growth-clock-integration, m2-plateau-reduction,
       m2-plateau-end-strip' / '# and m2-plateau-first-single-pass milestones).' becomes '... m2-plateau-reduction,
       m2-plateau-end-strip, m2-plateau-first-single-pass and m2-plateau-terminal-sliding milestones).', re-wrapped
       greedily within the widest of the neighbouring header lines 2-17;
 (ii)  header archive list: docs/m2_plateau_first_single_pass_evidence after docs/m2_plateau_first_contact_evidence,
       re-wrapped greedily within the widest line of that list;
 (iii) python list `historical`: the same entry appended (80 entries, counted from the file);
 (iv)  the '# Verification:' paragraph: in the sentence beginning '# Last it builds the root of the plateau
       first-contact modules', 'Last' becomes 'Next'; and the brief's four-line sentence is inserted before
       '# Nothing outside turmite-lean is read or written.';
 (v)   the brief's eight-line shell block directly after the plateau first-contact TheoremStatements line;
 (vi)  the brief's 27-line python block, placeholder replaced, directly before
       "print(f'Proof-source scan passed for {len(contact)} plateau first-contact Lean files.')".
Writes the edited text to the given path in the scratch folder (refused if it exists) and prints a summary and the
unified diff. No other file is written. The record wording of the pattern is assembled at run time.
Usage: python3 -I edit_verifier.py <baseline verify_parity.sh> <B/tracked.sha256> <Phase 2 brief> <out path>"""
import difflib, hashlib, re, sys

src, hl, brief_path, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
raw = open(src, 'rb').read()
print('opened:', src)
MEASURED = 'c93e22486bd3d9ca779dfca18c837486cb15f4ae3669430e3e3b6f2cab441c21'
listed = [l.split('  ', 1)[0] for l in open(hl, encoding='utf-8').read().split('\n')
          if l.endswith('  scripts/verify_parity.sh')]
print('opened:', hl, '; baseline hash of scripts/verify_parity.sh there:', listed)
assert hashlib.sha256(raw).hexdigest() == MEASURED, 'baseline sha256 differs from the preflight reading'
assert len(listed) == 1 and listed[0] == MEASURED, 'baseline sha256 differs from B/tracked.sha256'
t = raw.decode('utf-8')
assert t.count('\n') == 335, t.count('\n')

brief = open(brief_path, encoding='utf-8').read().split('\n')
print('opened:', brief_path)
def fenced(open_line, close_line, fence):
    assert brief[open_line - 1] == fence, (open_line, brief[open_line - 1])
    assert brief[close_line - 1] == '```', (close_line, brief[close_line - 1])
    return '\n'.join(brief[open_line:close_line - 1]) + '\n'
sentence_lines = []
for n in (168, 169, 170, 171):
    s = brief[n - 1].strip()
    assert s.startswith('`# ') and s.endswith('`'), (n, s)
    sentence_lines.append(s[1:-1])
sentence = '\n'.join(sentence_lines) + '\n'
assert sentence_lines[0].startswith('# Last it builds the root of the terminal-sliding modules'), sentence_lines[0]
shell_block = fenced(174, 183, '```sh')
python_block = fenced(186, 214, '```python')
assert shell_block.count('\n') == 8 and python_block.count('\n') == 27, (shell_block.count('\n'), python_block.count('\n'))
PLACEHOLDER = '<THE PATTERN FIXED IN STEP 1(d)>'
WORD = 'ax' + 'ioms'
PATTERN = ('r"^\'TurmiteLean\\.Highways\\.PlateauTerminalSliding\\.[^ ]+\' (does not depend on any ' + WORD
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
OLD_I = ('# m6-stage13-reachability-exclusion, m2-growth-clock-integration, m2-plateau-reduction, m2-plateau-end-strip\n'
         '# and m2-plateau-first-single-pass milestones).\n')
NEW_I = wrap('m6-stage13-reachability-exclusion, m2-growth-clock-integration, m2-plateau-reduction, '
             'm2-plateau-end-strip, m2-plateau-first-single-pass and m2-plateau-terminal-sliding milestones).'.split(' '),
             header_width)
arch_start = next(k for k, l in enumerate(old_lines) if 'must not be a historical evidence archive' in l)
arch_end = next(k for k, l in enumerate(old_lines) if l.endswith(') or a path'))
archive_width = max(len(l) for l in old_lines[arch_start:arch_end + 1])
OLD_II = '# docs/m2_plateau_end_strip_evidence, docs/m2_plateau_first_contact_evidence) or a path\n'
NEW_II = wrap('docs/m2_plateau_end_strip_evidence, docs/m2_plateau_first_contact_evidence, '
              'docs/m2_plateau_first_single_pass_evidence) or a path'.split(' '), archive_width)
OLD_III = "              'docs/m2_plateau_first_contact_evidence']\n"
NEW_III = "              'docs/m2_plateau_first_contact_evidence', 'docs/m2_plateau_first_single_pass_evidence']\n"
OLD_IV = '# Last it builds the root of the plateau first-contact modules under TurmiteLean/Highways/PlateauFirstContact,\n'
NEW_IV = '# Next it builds the root of the plateau first-contact modules under TurmiteLean/Highways/PlateauFirstContact,\n'

e = t
e = once(e, OLD_I, NEW_I)                                    # (i)
e = once(e, OLD_II, NEW_II)                                  # (ii)
e = once(e, OLD_III, NEW_III)                                # (iii)
e = once(e, OLD_IV, NEW_IV)                                  # (iv), first part: 'Last' -> 'Next'
anchor_iv = '# Nothing outside turmite-lean is read or written.\n'
e = once(e, anchor_iv, sentence + anchor_iv)                 # (iv), second part: the new sentence
anchor_v = ('lake env lean scripts/plateau_first_contact/TheoremStatements.lean > '
            '"$EVIDENCE/plateau_first_contact_theorem_statements.txt"\n')
e = once(e, anchor_v, anchor_v + shell_block)                # (v)
anchor_vi = "print(f'Proof-source scan passed for {len(contact)} plateau first-contact Lean files.')\n"
e = once(e, anchor_vi, python_block + anchor_vi)             # (vi)

# ---- checks of the result
added = ['docs/m2_plateau_first_single_pass_evidence']
hist_old = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", t, flags=re.S).group(1))
hist_new = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", e, flags=re.S).group(1))
assert len(hist_old) == 79 and hist_new == hist_old + added and len(hist_new) == 80, (len(hist_old), len(hist_new))
new_lines = e.split('\n')
hdr_end_old = next(k for k, l in enumerate(old_lines) if l.endswith('milestones).'))
hdr_end_new = next(k for k, l in enumerate(new_lines) if l.endswith('milestones).'))
hdr_old = re.findall(r'm[0-9]-[\w-]+', '\n'.join(old_lines[:hdr_end_old + 1]))
hdr_new = re.findall(r'm[0-9]-[\w-]+', '\n'.join(new_lines[:hdr_end_new + 1]))
assert hdr_new == hdr_old + ['m2-plateau-terminal-sliding'], hdr_new[-3:]
na_start = next(k for k, l in enumerate(new_lines) if 'must not be a historical evidence archive' in l)
na_end = next(k for k, l in enumerate(new_lines) if l.endswith(') or a path'))
arch_old = re.findall(r'docs/[\w]+', '\n'.join(old_lines[arch_start:arch_end + 1]))
arch_new = re.findall(r'docs/[\w]+', '\n'.join(new_lines[na_start:na_end + 1]))
assert arch_new == arch_old + added, arch_new[-3:]
for first in ('Symbols', 'WordWalker', 'Geometry', 'Shadow', 'LocalLaws'):
    lo = re.search(r'^for module in (' + first + r' .*); do$', t, flags=re.M).group(1).split()
    ln = re.search(r'^for module in (' + first + r' .*); do$', e, flags=re.M).group(1).split()
    assert ln == lo, first + ' compile loop changed'
assert re.search(r'^for module in ShiftedData Witnesses Slide Terminal; do$', e, flags=re.M), 'new compile loop missing'
block_start = e.index("EVIDENCE=\"$EVIDENCE\" python3 - <<'PY'\n")
assert e.index('import os\n', block_start) < e.index(python_block, block_start), 'import os does not precede (vi)'
assert e.index(anchor_v) < e.index(shell_block) < block_start, 'shell block not before the python heredoc'
assert max(len(l) for l in NEW_I.splitlines()) <= header_width
assert max(len(l) for l in NEW_II.splitlines()) <= archive_width
sm = difflib.SequenceMatcher(a=old_lines, b=new_lines, autojunk=False)
removed = [old_lines[i] for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag in ('replace', 'delete') for i in range(i1, i2)]
inserted = [new_lines[j] for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag in ('replace', 'insert') for j in range(j1, j2)]
expected_removed = [*OLD_I.rstrip('\n').split('\n'), OLD_II.rstrip('\n'), OLD_III.rstrip('\n'), OLD_IV.rstrip('\n')]
assert sorted(removed) == sorted(expected_removed), removed
open(out, 'x', encoding='utf-8').write(e)
print('header milestones: %d -> %d (last: %s)' % (len(hdr_old), len(hdr_new), hdr_new[-1]))
print('header archive list entries: %d -> %d (last three: %s)' % (len(arch_old), len(arch_new), ', '.join(arch_new[-3:])))
print('historical entries: %d -> %d (the 79th and 80th: %s)' % (len(hist_old), len(hist_new), ', '.join(hist_new[-2:])))
print('the five compile loops (Parity, growth clock, plateau reduction, plateau end strip, plateau first contact): '
      'unchanged; the new loop (ShiftedData Witnesses Slide Terminal) present')
print('baseline lines re-worded or re-closed (removed by the diff): %d; lines inserted or replacing: %d'
      % (len(removed), len(inserted)))
for r in removed:
    print('  removed: %r' % r)
print('new lines of (i): %r; width limit (widest of header lines 2-17): %d' % (NEW_I, header_width))
print('new lines of (ii): %r; width limit (widest line of the archive list): %d' % (NEW_II, archive_width))
print('new lines of (iii): %r' % NEW_III)
print('new line of (iv), first part: %r' % NEW_IV)
print('lines: %d -> %d; bytes: %d -> %d' % (t.count('\n'), e.count('\n'), len(raw), len(e.encode('utf-8'))))
print('baseline sha256:', hashlib.sha256(raw).hexdigest())
print('edited sha256:', hashlib.sha256(e.encode('utf-8')).hexdigest())
print('written:', out)
sys.stdout.writelines(difflib.unified_diff(t.splitlines(True), e.splitlines(True), 'baseline', 'edited'))
