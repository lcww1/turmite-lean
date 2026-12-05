"""Phase 5, step 3 helper (text only; starts no process): the Phase 4 extractor (final/extract_figures.py) with the
text and the passages as arguments. Lists every number, time and digest of TEXT outside section 5 (= PASSAGES, found
byte for byte) and outside the fenced code blocks (which are copied by script from named sources), with its line
number, in order. Usage: python3 -I extract_figures_v2.py TEXT PASSAGES
"""
import re
import sys

TEXT, PASSAGES = sys.argv[1:3]
text = open(TEXT, encoding='utf-8').read()
s5 = open(PASSAGES, encoding='utf-8').read()
assert text.count(s5) == 1
start = text.index(s5)
s5_first = text[:start].count('\n') + 1
s5_last = s5_first + s5.count('\n') - 1
TOKEN = re.compile(r'[0-9a-f]{40,64}|\d{1,2}:\d{2}(?::\d{2})?(?:–\d{1,2}:\d{2}(?::\d{2})?)?|\d[\d,]*(?:\.\d+)?')
code = False
for no, line in enumerate(text.split('\n'), 1):
    if s5_first <= no <= s5_last:
        continue
    if line.startswith('```'):
        code = not code
        continue
    if code:
        continue
    found = TOKEN.findall(line)
    if found:
        print('%d\t%s' % (no, ' | '.join(found)))
print('section 5 spans lines %d-%d (left out)' % (s5_first, s5_last))
