"""The six edits of scripts/verify_parity.sh for the m2-growth-clock-integration milestone (Phase A2 brief, step 2),
each an ASSERTED single replacement or insertion at an anchor that occurs exactly once in the baseline text. After the
previous milestone's docs/m6_stage13_reachability_exclusion_evidence/edit_verifier.py (a read-only model); unlike it,
this script starts no process: the baseline is checked against the orchestrator's hash list B/tracked.sha256 here,
and against the HEAD blob by a separate git command. The texts inserted by edits (iv), (v) and (vi) are not retyped:
they are read from the A2 brief (its lines 105-107 and its two fenced code blocks, fences asserted).
 (i)   header milestone list: '... m6-stage13-zero-forcing and m6-stage13-reachability-exclusion milestones).'
       becomes '... m6-stage13-zero-forcing, m6-stage13-reachability-exclusion and m2-growth-clock-integration
       milestones).' (re-wrapped over the same two header lines);
 (ii)  header archive list: docs/m6_stage13_reachability_exclusion_evidence and docs/m6_nanoda_audit_record_evidence
       after docs/m6_stage13_zero_forcing_evidence;
 (iii) python list `historical`: the same two entries appended (74 entries);
 (iv)  the '# Verification:' paragraph: the brief's three-line sentence before 'Nothing outside turmite-lean is read
       or written.';
 (v)   the brief's eight-line shell block directly after the parity TheoremStatements line;
 (vi)  the brief's 23-line python block directly before "print(f'Proof-source scan passed for {len(sources)} Lean
       files.')".
Writes the edited text to the given path in A and prints a summary and the unified diff. No other file is written.
Usage: python3 -I edit_verifier.py <baseline verify_parity.sh> <B/tracked.sha256> <A2 brief> <out path>"""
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
for n in (105, 106, 107):
    s = brief[n - 1].strip()
    assert s.startswith('`# ') and s.endswith('`'), (n, s)
    sentence_lines.append(s[1:-1])
sentence = '\n'.join(sentence_lines) + '\n'
shell_block = fenced(110, 119, '```sh')
python_block = fenced(121, 145, '```python')
assert shell_block.count('\n') == 8 and python_block.count('\n') == 23, (shell_block.count('\n'), python_block.count('\n'))

def once(text, a, b):
    assert text.count(a) == 1, ('not exactly one occurrence', a)
    return text.replace(a, b)

e = t
# (i)
e = once(e, '# m6-stage11-residual-components, m6-stage13-residual-components, m6-stage13-zero-forcing and\n'
            '# m6-stage13-reachability-exclusion milestones).\n',
         '# m6-stage11-residual-components, m6-stage13-residual-components, m6-stage13-zero-forcing,\n'
         '# m6-stage13-reachability-exclusion and m2-growth-clock-integration milestones).\n')
# (ii)
e = once(e, '# docs/m6_stage13_zero_forcing_evidence) or a path\n',
         '# docs/m6_stage13_zero_forcing_evidence, docs/m6_stage13_reachability_exclusion_evidence,\n'
         '# docs/m6_nanoda_audit_record_evidence) or a path\n')
# (iii)
e = once(e, "              'docs/m6_stage13_residual_components_evidence', 'docs/m6_stage13_zero_forcing_evidence']\n",
         "              'docs/m6_stage13_residual_components_evidence', 'docs/m6_stage13_zero_forcing_evidence',\n"
         "              'docs/m6_stage13_reachability_exclusion_evidence', 'docs/m6_nanoda_audit_record_evidence']\n")
# (iv)
e = once(e, '# sources for proof placeholders, and runs the existing preserved-milestone check. Nothing outside\n'
            '# turmite-lean is read or written.\n',
         '# sources for proof placeholders, and runs the existing preserved-milestone check.\n'
         + sentence +
         '# Nothing outside turmite-lean is read or written.\n')
# (v)
anchor_v = 'lake env lean scripts/parity/TheoremStatements.lean > "$EVIDENCE/theorem_statements.txt"\n'
e = once(e, anchor_v, anchor_v + shell_block)
# (vi)
anchor_vi = "print(f'Proof-source scan passed for {len(sources)} Lean files.')\n"
e = once(e, anchor_vi, python_block + anchor_vi)

# ---- checks of the result
hist_old = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", t, flags=re.S).group(1))
hist_new = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", e, flags=re.S).group(1))
added = ['docs/m6_stage13_reachability_exclusion_evidence', 'docs/m6_nanoda_audit_record_evidence']
assert len(hist_old) == 72 and hist_new == hist_old + added, (len(hist_old), len(hist_new))
hdr_old = re.findall(r'm[0-9]-[\w-]+', '\n'.join(t.split('\n')[:18]))
hdr_new = re.findall(r'm[0-9]-[\w-]+', '\n'.join(e.split('\n')[:18]))
assert hdr_new == hdr_old + ['m2-growth-clock-integration'], hdr_new[-3:]
arch_old = re.findall(r'docs/[\w]+', '\n'.join(t.split('\n')[20:53]))
arch_new = re.findall(r'docs/[\w]+', '\n'.join(e.split('\n')[20:54]))
assert arch_new == arch_old + added, arch_new[-3:]
loop_old = re.search(r'^for module in (Symbols .*); do$', t, flags=re.M).group(1).split()
loop_new = re.search(r'^for module in (Symbols .*); do$', e, flags=re.M).group(1).split()
assert loop_new == loop_old, 'parity compile loop changed'
block_start = e.index("EVIDENCE=\"$EVIDENCE\" python3 - <<'PY'\n")
assert e.index('import os\n', block_start) < e.index(python_block, block_start), 'import os does not precede (vi)'
# every line of the baseline is kept except the six re-worded/re-wrapped ones
old_lines, new_lines = t.split('\n'), e.split('\n')
sm = difflib.SequenceMatcher(a=old_lines, b=new_lines, autojunk=False)
removed = [old_lines[i] for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag in ('replace', 'delete') for i in range(i1, i2)]
inserted = [new_lines[j] for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag in ('replace', 'insert') for j in range(j1, j2)]
expected_removed = [
    '# m6-stage11-residual-components, m6-stage13-residual-components, m6-stage13-zero-forcing and',
    '# m6-stage13-reachability-exclusion milestones).',
    '# docs/m6_stage13_zero_forcing_evidence) or a path',
    '# sources for proof placeholders, and runs the existing preserved-milestone check. Nothing outside',
    '# turmite-lean is read or written.',
    "              'docs/m6_stage13_residual_components_evidence', 'docs/m6_stage13_zero_forcing_evidence']",
]
assert sorted(removed) == sorted(expected_removed), removed
width = max(len(l) for l in new_lines[:70])
open(out, 'w', encoding='utf-8').write(e)
print('header milestones: %d -> %d (last: %s)' % (len(hdr_old), len(hdr_new), hdr_new[-1]))
print('header archive list entries: %d -> %d (last two: %s)' % (len(arch_old), len(arch_new), ', '.join(arch_new[-2:])))
print('historical entries: %d -> %d (the 73rd and 74th: %s)' % (len(hist_old), len(hist_new), ', '.join(hist_new[-2:])))
print('parity compile-loop entries: %d -> %d (unchanged)' % (len(loop_old), len(loop_new)))
print('baseline lines re-worded or re-wrapped (replaced): %d; lines inserted or replacing: %d' % (len(removed), len(inserted)))
print('max width of the first 70 lines of the edited file: %d' % width)
print('lines: %d -> %d; bytes: %d -> %d' % (t.count('\n'), e.count('\n'), len(raw), len(e.encode('utf-8'))))
print('baseline sha256:', hashlib.sha256(raw).hexdigest())
print('edited sha256:', hashlib.sha256(e.encode('utf-8')).hexdigest())
print('written:', out)
sys.stdout.writelines(difflib.unified_diff(t.splitlines(True), e.splitlines(True), 'baseline', 'edited'))
