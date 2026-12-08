"""compare_sections_3_to_7.py — shows whether sections 3 to 7 of two versions of the report are byte-identical.
Subagent scratch tool, Phase 6.

Usage: python3 -I compare_sections_3_to_7.py OLD NEW OUTPUT

Text processing only; it starts no process and writes OUTPUT (exclusive creation). In each text it takes the lines
from the heading that begins "## 3." up to, not including, the heading that begins "## 8.", and compares the two
parts as bytes; it writes the line range, the line count, the byte count and the sha256 of each part, and whether
they are identical. Exit status 0 if they are, 1 otherwise.
"""
import hashlib
import sys


def part(path):
    lines = open(path, 'rb').read().split(b'\n')
    a = next(i for i, ln in enumerate(lines) if ln.startswith(b'## 3.'))
    b = next(i for i, ln in enumerate(lines) if ln.startswith(b'## 8.'))
    chunk = b'\n'.join(lines[a:b]) + b'\n'
    return a + 1, b, chunk


def main():
    if len(sys.argv) != 4:
        sys.exit('usage: compare_sections_3_to_7.py OLD NEW OUTPUT')
    out = []
    parts = []
    for p in sys.argv[1:3]:
        a, b, chunk = part(p)
        parts.append(chunk)
        out.append('%s: sections 3 to 7 = lines %d to %d (%d lines), %d bytes, sha256 %s'
                   % (p, a, b, b - a + 1, len(chunk), hashlib.sha256(chunk).hexdigest()))
    same = parts[0] == parts[1]
    out.append('sections 3 to 7 byte-identical: %s' % ('yes' if same else 'NO'))
    with open(sys.argv[3], 'x', encoding='utf-8') as fh:
        fh.write('\n'.join(out) + '\n')
    print('\n'.join(out))
    sys.exit(0 if same else 1)


main()
