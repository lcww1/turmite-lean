"""Text processing only (Phase 4, Task A): prose word count and line lengths of a Markdown text.

  python3 -I text_stats.py TEXT [OUT]

Prose is every line outside fenced code blocks, table lines (beginning with '|') and block quotations (beginning with
'>'); headings count as prose. Words are runs of non-white-space characters. Prints, per '## ' section, the prose words,
then the total, the longest prose line, every prose line over 118 characters, the number of lines and the sha256.
With OUT, writes the same to OUT (exclusive creation). Starts no process.
"""
import hashlib
import sys


def main(path, out_path=None):
    data = open(path, 'rb').read()
    lines = data.decode('utf-8').split('\n')
    if lines and lines[-1] == '':
        lines = lines[:-1]
    in_code = False
    section = '(before section 1)'
    words = {}
    order = []
    longest = (0, 0, '')
    over = []
    for number, line in enumerate(lines, 1):
        if line.startswith('```'):
            in_code = not in_code
            continue
        if in_code or line.startswith('|') or line.startswith('>'):
            continue
        if line.startswith('## '):
            section = line[3:].strip()
        if section not in words:
            words[section] = 0
            order.append(section)
        words[section] += len(line.split())
        if len(line) > longest[0]:
            longest = (len(line), number, line)
        if len(line) > 118:
            over.append((number, len(line)))
    out = [f'{path}: {len(lines)} lines, {len(data)} bytes, sha256 {hashlib.sha256(data).hexdigest()}']
    out.extend(f'  {words[name]:5d}  {name}' for name in order)
    out.append(f'prose words in all: {sum(words.values())}')
    out.append(f'longest prose line: {longest[0]} characters (line {longest[1]})')
    out.append(f'prose lines over 118 characters: {len(over)} {over}')
    if in_code:
        out.append('WARNING: a code fence is not closed')
    if out_path:
        with open(out_path, 'x', encoding='utf-8') as handle:
            handle.write('\n'.join(out) + '\n')
    print('\n'.join(out))


if __name__ == '__main__':
    if len(sys.argv) not in (2, 3):
        sys.exit('usage: text_stats.py TEXT [OUT]')
    main(*sys.argv[1:])
