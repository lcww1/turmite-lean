"""count_words_v2.py -- the word count of a draft of the milestone's main text (Phase 3, kie). The counting rule is the
one of count_words.py, unchanged: a word is a maximal run of non-white-space characters that holds at least one letter
or digit (so table rules `|---|`, bullets `-`, heading marks `#` and lone punctuation are not words; `06fc1f00`, `V1`
and `PlateauTerminalSliding` are). The summary is the text between the line `## Summary` and the next line beginning
`## `. The only change: the limits are arguments (defaults 2400 and 140, the Phase 3 brief's), so that the verdict
line names the limit in force. Reads one file, writes one (mode 'x').
Usage: python3 -I count_words_v2.py TEXT.md OUT.txt [TOTAL_LIMIT SUMMARY_LIMIT]      ASCII."""
import hashlib, re, sys

src, dst = sys.argv[1], sys.argv[2]
total_limit = int(sys.argv[3]) if len(sys.argv) > 3 else 2400
summary_limit = int(sys.argv[4]) if len(sys.argv) > 4 else 140
data = open(src, 'rb').read()
text = data.decode('utf-8')
word = re.compile(r'\S+')
wordchar = re.compile('[0-9A-Za-z' + chr(0xC0) + '-' + chr(0xFFFF) + ']')   # built from code points: this file is ASCII
count = lambda s: sum(1 for w in word.findall(s) if wordchar.search(w))
lines = text.split('\n')
try:
    a = lines.index('## Summary')
    b = next(i for i in range(a + 1, len(lines)) if lines[i].startswith('## '))
    summary = '\n'.join(lines[a + 1:b])
except (ValueError, StopIteration):
    summary = ''
total, sw = count(text), count(summary)
sections = []
for i, l in enumerate(lines):
    if l.startswith('## '):
        j = next((k for k in range(i + 1, len(lines)) if lines[k].startswith('## ')), len(lines))
        sections.append((l[3:], count('\n'.join(lines[i:j]))))
with open(dst, 'x', encoding='utf-8') as f:
    f.write(f'{src}\nsha256 {hashlib.sha256(data).hexdigest()}; {len(data)} bytes; {text.count(chr(10))} lines\n')
    f.write(f'words, whole text: {total} (limit {total_limit}: {"within" if total <= total_limit else "OVER"})\n')
    f.write(f'words, summary: {sw} (limit {summary_limit}: {"within" if sw <= summary_limit else "OVER"})\n')
    for name, n in sections:
        f.write(f'  section {name!r}: {n}\n')
print(open(dst, encoding='utf-8').read(), end='')
