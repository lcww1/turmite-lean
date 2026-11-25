"""The second scripted edit of scripts/verify_parity.sh for the m2-growth-clock-integration milestone (continuation
brief of Phase A2, step R2): exactly two changes to the file placed by the first edit (its sha256 is asserted), each an
ASSERTED single replacement of a text that occurs exactly once. Starts no process. The old and the new texts are not
retyped: the old (iv) sentence is read from the A2 brief (lines 105-107, as edit_verifier.py read it), the new (iv')
sentence and both (vi) lines from the continuation brief's fenced blocks (fences asserted).
 (iv') header comment: the three-line sentence inserted under (iv) is replaced by the four-line sentence of the
       continuation brief (lines 40-43);
 (vi') embedded python block: the growth-clock record-pattern line (continuation brief line 47) is replaced by the
       two lines of the continuation brief (lines 51-52): a comment and the pattern admitting TurmiteLean.Parity names.
Writes the edited text to the given path in A and prints a summary and the unified diff against the file in place.
Usage: python3 -I edit_verifier_2.py <verify_parity.sh in place> <A2 brief> <continuation brief> <out path>"""
import difflib, hashlib, re, sys

src, a2_path, a2b_path, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
raw = open(src, 'rb').read()
print('opened:', src)
FIRST_EDIT = '22821deee266a89aed4b7d70eea02f90a33d57cd55113f1398e94f0233c8f2a5'
assert hashlib.sha256(raw).hexdigest() == FIRST_EDIT, 'the file in place is not the result of the first edit'
t = raw.decode('utf-8')
a2 = open(a2_path, encoding='utf-8').read().split('\n')
print('opened:', a2_path)
a2b = open(a2b_path, encoding='utf-8').read().split('\n')
print('opened:', a2b_path)

old_sentence_lines = []
for n in (105, 106, 107):
    s = a2[n - 1].strip()
    assert s.startswith('`# ') and s.endswith('`'), (n, s)
    old_sentence_lines.append(s[1:-1])
old_sentence = '\n'.join(old_sentence_lines) + '\n'

def fenced(lines, open_line, close_line, fence):
    assert lines[open_line - 1] == fence, (open_line, lines[open_line - 1])
    assert lines[close_line - 1] == '```', (close_line, lines[close_line - 1])
    return '\n'.join(lines[open_line:close_line - 1]) + '\n'
new_sentence = fenced(a2b, 39, 44, '```')
old_pattern = fenced(a2b, 46, 48, '```python')
new_pattern = fenced(a2b, 50, 53, '```python')
assert new_sentence.count('\n') == 4 and old_pattern.count('\n') == 1 and new_pattern.count('\n') == 2
assert all(l.startswith('# ') for l in new_sentence.rstrip('\n').split('\n'))
assert old_pattern.startswith('    assert re.match(') and new_pattern.split('\n')[1].startswith('    assert re.match(')

def once(text, a, b):
    assert text.count(a) == 1, ('not exactly one occurrence', a)
    return text.replace(a, b)
e = once(t, old_sentence, new_sentence)          # (iv')
e = once(e, old_pattern, new_pattern)            # (vi')

old_lines, new_lines = t.split('\n'), e.split('\n')
sm = difflib.SequenceMatcher(a=old_lines, b=new_lines, autojunk=False)
removed = [old_lines[i] for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag in ('replace', 'delete') for i in range(i1, i2)]
inserted = [new_lines[j] for tag, i1, i2, j1, j2 in sm.get_opcodes() if tag in ('replace', 'insert') for j in range(j1, j2)]
assert sorted(removed) == sorted(old_sentence.rstrip('\n').split('\n') + old_pattern.rstrip('\n').split('\n')), removed
assert sorted(inserted) == sorted(new_sentence.rstrip('\n').split('\n') + new_pattern.rstrip('\n').split('\n')), inserted
hist = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", e, flags=re.S).group(1))
assert len(hist) == 74, len(hist)
open(out, 'w', encoding='utf-8').write(e)
print('lines removed (all inserted by the first edit): %d; lines inserted: %d' % (len(removed), len(inserted)))
print('historical entries (unchanged): %d' % len(hist))
print('lines: %d -> %d; bytes: %d -> %d' % (t.count('\n'), e.count('\n'), len(raw), len(e.encode('utf-8'))))
print('sha256 in place (first edit):', hashlib.sha256(raw).hexdigest())
print('edited sha256:', hashlib.sha256(e.encode('utf-8')).hexdigest())
print('written:', out)
sys.stdout.writelines(difflib.unified_diff(t.splitlines(True), e.splitlines(True), 'first edit', 'second edit'))
