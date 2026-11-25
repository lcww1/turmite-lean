"""The six edits of scripts/verify_parity.sh for the m2-plateau-reduction milestone (Phase 3 brief, step 2), each an
ASSERTED single replacement or insertion at an anchor that occurs exactly once in the baseline text. After the
previous milestone's docs/m2_growth_clock_integration_evidence/edit_verifier.py (a read-only model). Like it, this
script starts no process: the baseline is checked against the orchestrator's hash list B/tracked.sha256 here, and
against the HEAD blob by a separate git command. The texts inserted by edits (iv), (v) and (vi) are not retyped: they
are read from the Phase 3 brief (its lines 113-116 and its two fenced code blocks, fences asserted). The one change to
the brief's python block is the one the brief asks for: its placeholder `<THE PATTERN FIXED IN STEP 1(d)>` is replaced
by the pattern fixed after the dry run of step 1(d), which found no audited name outside TurmiteLean.Highways.Plateau.
 (i)   header milestone list: '# m6-stage13-reachability-exclusion and m2-growth-clock-integration milestones).'
       becomes '# m6-stage13-reachability-exclusion, m2-growth-clock-integration and m2-plateau-reduction milestones).'
       (one line, within the width of the neighbouring header lines; the script prints both widths);
 (ii)  header archive list: docs/m2_growth_clock_integration_evidence after docs/m6_nanoda_audit_record_evidence;
 (iii) python list `historical`: the same entry appended (75 entries);
 (iv)  the '# Verification:' paragraph: the brief's four-line sentence before '# Nothing outside turmite-lean is read or
       written.';
 (v)   the brief's eight-line shell block directly after the growth-clock TheoremStatements line;
 (vi)  the brief's 29-line python block, placeholder replaced, directly before
       "print(f'Proof-source scan passed for {len(highways)} growth-clock Lean files.')".
Writes the edited text to the given path in A and prints a summary and the unified diff. No other file is written.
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
for n in (113, 114, 115, 116):
    s = brief[n - 1].strip()
    assert s.startswith('`# ') and s.endswith('`'), (n, s)
    sentence_lines.append(s[1:-1])
sentence = '\n'.join(sentence_lines) + '\n'
shell_block = fenced(119, 128, '```sh')
python_block = fenced(131, 161, '```python')
assert shell_block.count('\n') == 8 and python_block.count('\n') == 29, (shell_block.count('\n'), python_block.count('\n'))
PLACEHOLDER = '<THE PATTERN FIXED IN STEP 1(d)>'
PATTERN = r'''r"^'(_private\.)?TurmiteLean\.Highways\.Plateau\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$"'''
assert python_block.count(PLACEHOLDER) == 1, 'placeholder not exactly once'
python_block = python_block.replace(PLACEHOLDER, PATTERN)
print('placeholder replaced by the pattern fixed in step 1(d):', PATTERN)

def once(text, a, b):
    assert text.count(a) == 1, ('not exactly one occurrence', a)
    return text.replace(a, b)

e = t
# (i)
e = once(e, '# m6-stage13-reachability-exclusion and m2-growth-clock-integration milestones).\n',
         '# m6-stage13-reachability-exclusion, m2-growth-clock-integration and m2-plateau-reduction milestones).\n')
# (ii)
e = once(e, '# docs/m6_nanoda_audit_record_evidence) or a path\n',
         '# docs/m6_nanoda_audit_record_evidence, docs/m2_growth_clock_integration_evidence) or a path\n')
# (iii)
e = once(e, "              'docs/m6_stage13_reachability_exclusion_evidence', 'docs/m6_nanoda_audit_record_evidence']\n",
         "              'docs/m6_stage13_reachability_exclusion_evidence', 'docs/m6_nanoda_audit_record_evidence',\n"
         "              'docs/m2_growth_clock_integration_evidence']\n")
# (iv)
anchor_iv = '# Nothing outside turmite-lean is read or written.\n'
e = once(e, anchor_iv, sentence + anchor_iv)
# (v)
anchor_v = 'lake env lean scripts/highways/TheoremStatements.lean > "$EVIDENCE/highways_theorem_statements.txt"\n'
e = once(e, anchor_v, anchor_v + shell_block)
# (vi)
anchor_vi = "print(f'Proof-source scan passed for {len(highways)} growth-clock Lean files.')\n"
e = once(e, anchor_vi, python_block + anchor_vi)

# ---- checks of the result
hist_old = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", t, flags=re.S).group(1))
hist_new = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", e, flags=re.S).group(1))
added = ['docs/m2_growth_clock_integration_evidence']
assert len(hist_old) == 74 and hist_new == hist_old + added, (len(hist_old), len(hist_new))
hdr_old = re.findall(r'm[0-9]-[\w-]+', '\n'.join(t.split('\n')[:18]))
hdr_new = re.findall(r'm[0-9]-[\w-]+', '\n'.join(e.split('\n')[:18]))
assert hdr_new == hdr_old + ['m2-plateau-reduction'], hdr_new[-3:]
arch_old = re.findall(r'docs/[\w]+', '\n'.join(t.split('\n')[20:54]))
arch_new = re.findall(r'docs/[\w]+', '\n'.join(e.split('\n')[20:54]))
assert arch_new == arch_old + added, arch_new[-3:]
loop_old = re.search(r'^for module in (Symbols .*); do$', t, flags=re.M).group(1).split()
loop_new = re.search(r'^for module in (Symbols .*); do$', e, flags=re.M).group(1).split()
assert loop_new == loop_old, 'parity compile loop changed'
hloop_old = re.search(r'^for module in (WordWalker .*); do$', t, flags=re.M).group(1).split()
hloop_new = re.search(r'^for module in (WordWalker .*); do$', e, flags=re.M).group(1).split()
assert hloop_new == hloop_old, 'growth-clock compile loop changed'
block_start = e.index("EVIDENCE=\"$EVIDENCE\" python3 - <<'PY'\n")
assert e.index('import os\n', block_start) < e.index(python_block, block_start), 'import os does not precede (vi)'
assert e.index(anchor_v) < e.index(shell_block) < block_start, 'shell block not before the python heredoc'
# every line of the baseline is kept except the three re-worded or re-closed ones
old_lines, new_lines = t.split('\n'), e.split('\n')
sm = difflib.SequenceMatcher(a=old_lines, b=new_lines, autojunk=False)
removed = [old_lines[i] for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag in ('replace', 'delete') for i in range(i1, i2)]
inserted = [new_lines[j] for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag in ('replace', 'insert') for j in range(j1, j2)]
expected_removed = [
    '# m6-stage13-reachability-exclusion and m2-growth-clock-integration milestones).',
    '# docs/m6_nanoda_audit_record_evidence) or a path',
    "              'docs/m6_stage13_reachability_exclusion_evidence', 'docs/m6_nanoda_audit_record_evidence']",
]
assert sorted(removed) == sorted(expected_removed), removed
header_width_old = max(len(l) for l in old_lines[1:17])
open(out, 'w', encoding='utf-8').write(e)
print('header milestones: %d -> %d (last: %s)' % (len(hdr_old), len(hdr_new), hdr_new[-1]))
print('header archive list entries: %d -> %d (last two: %s)' % (len(arch_old), len(arch_new), ', '.join(arch_new[-2:])))
print('historical entries: %d -> %d (the 74th and 75th: %s)' % (len(hist_old), len(hist_new), ', '.join(hist_new[-2:])))
print('parity compile-loop entries: %d -> %d (unchanged); growth-clock loop: %d -> %d (unchanged)'
      % (len(loop_old), len(loop_new), len(hloop_old), len(hloop_new)))
print('baseline lines re-worded or re-closed (replaced): %d; lines inserted or replacing: %d' % (len(removed), len(inserted)))
print('width of the new milestone line (i): %d; max width of the neighbouring header lines 2-17: %d'
      % (len(new_lines[17]), header_width_old))
print('lines: %d -> %d; bytes: %d -> %d' % (t.count('\n'), e.count('\n'), len(raw), len(e.encode('utf-8'))))
print('baseline sha256:', hashlib.sha256(raw).hexdigest())
print('edited sha256:', hashlib.sha256(e.encode('utf-8')).hexdigest())
print('written:', out)
sys.stdout.writelines(difflib.unified_diff(t.splitlines(True), e.splitlines(True), 'baseline', 'edited'))
