"""count_words.py -- the word count of a draft of the milestone's main text (Phase 2 step 6, kie). A word is a maximal
run of non-white-space characters that holds at least one letter or digit (so table rules `|---|`, bullets `-`,
heading marks `#` and lone punctuation are not words; `06fc1f00`, `V1` and `PlateauTerminalSliding` are). The summary
is the text between the line `## Summary` and the next line beginning `## `. Reads one file, writes one (mode 'x').
Usage: python3 -I count_words.py TEXT.md OUT.txt      ASCII."""
import hashlib, re, sys

src, dst = sys.argv[1], sys.argv[2]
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
    f.write(f'words, whole text: {total} (limit 1900: {"within" if total <= 1900 else "OVER"})\n')
    f.write(f'words, summary: {sw} (limit 140: {"within" if sw <= 140 else "OVER"})\n')
    for name, n in sections:
        f.write(f'  section {name!r}: {n}\n')
print(open(dst, encoding='utf-8').read(), end='')
