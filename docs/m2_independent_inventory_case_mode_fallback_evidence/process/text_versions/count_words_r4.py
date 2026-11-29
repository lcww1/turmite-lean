"""count_words_r4.py -- Phase 4: the word and character counts of a draft of the milestone's main text. A word is a
whitespace-separated token that holds at least one letter or digit (so table rules, bullets, arrows and lone
punctuation do not count; a path or a code span counts as one word). The Summary is the text between the line
"## Summary" and the next line that starts with "## ". Also: the words per section, the characters (Unicode code
points) and bytes of the whole file, its sha256, its non-ASCII characters, and every token that looks like a commit hash
(7 to 40 lower-case hexadecimal digits) other than the parent's ccf81af0. Writes OUTFILE with mode 'x'. ASCII.
Usage: python3 -I count_words_r4.py TEXT_FILE OUTFILE"""
import hashlib, re, sys

src, outf = sys.argv[1], sys.argv[2]
data = open(src, 'rb').read()
text = data.decode('utf-8')
lines = text.split(chr(10))


def words(s):
    return [t for t in s.split() if re.search('[A-Za-z0-9]', t)]


sections, current = [], ('(before the first heading)', [])
for line in lines:
    if line.startswith('## ') or line.startswith('# '):
        sections.append(current)
        current = (line.strip(), [])
    else:
        current[1].append(line)
sections.append(current)
out = open(outf, 'x', encoding='utf-8')


def say(s=''):
    out.write(s + chr(10))
    print(s)


total = len(words(text))
summary = [s for s in sections if s[0] == '## Summary']
sw = len(words(chr(10).join(summary[0][1]))) if len(summary) == 1 else None
say(f'count_words_r4.py -- {src}')
say(f'  sha256 {hashlib.sha256(data).hexdigest()}; {len(data)} bytes; {len(text)} characters; {len(lines) - 1} lines')
say(f'  words: {total} (limit 2400: {"within" if total <= 2400 else "OVER"})')
say(f'  Summary words: {sw} (limit 140: {"within" if sw is not None and sw <= 140 else "OVER or missing"})')
for head, body in sections:
    say(f'    {len(words(head)) + len(words(chr(10).join(body))):5d}  {head[:80]}')
nonascii = sorted({c for c in text if ord(c) > 127})
say(f'  non-ASCII characters: {[hex(ord(c)) for c in nonascii]}')
hexes = sorted({t for t in re.findall('[0-9a-f]{7,40}', text) if t != 'ccf81af0' and re.search('[a-f]', t) and re.search('[0-9]', t)})
say(f'  hexadecimal tokens other than ccf81af0 (a commit hash of this milestone must not appear): {hexes}')
out.close()
