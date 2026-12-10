"""count_words_2.py (subagent scratch, Phase 6, step 3): the counting script of the report's text, sharing no code with
the generator. It is count_words.py with the limit of prose words as an argument (the Phase 6 brief allows 5,500 in
the ten sections; count_words.py tested the Phase 5 limit of 5,400). Text processing only; it starts no process.
Usage: python3 -I count_words_2.py TEXT [LIMIT]   (LIMIT defaults to 5500)

Prose words are the white-space-separated words of the lines outside code blocks, tables (lines beginning with '|')
and block quotations (lines beginning with '>'); headings count. It prints the words of each section (a section begins
at a line beginning with '## ' or '### '), the total of the ten sections (from the heading of section 1 on), the total
with the title and the preface, the longest such line and every such line longer than 118 characters."""
import sys

WIDTH = 118


def main(path, limit):
    with open(path, encoding='utf-8') as handle:
        lines = handle.read().split('\n')
    fence, section, per, order = False, 'title and preface', {}, ['title and preface']
    total, ten, longest, over = 0, 0, (0, 0), []
    started = False
    for number, line in enumerate(lines, 1):
        if line.startswith('```'):
            fence = not fence
            continue
        if fence or line.startswith('|') or line.startswith('>'):
            continue
        if line.startswith('## ') or line.startswith('### '):
            section = line
            if section not in per:
                order.append(section)
            if line.startswith('## 1.'):
                started = True
        n = len(line.split())
        per[section] = per.get(section, 0) + n
        total += n
        ten += n if started else 0
        if len(line) > longest[0]:
            longest = (len(line), number)
        if len(line) > WIDTH:
            over.append(number)
    print(f'text: {path}')
    for name in order:
        print(f'{per.get(name, 0):6d}  {name}')
    print(f'prose words in the ten sections (from the heading of section 1 on, headings included): {ten}')
    print(f'prose words in all, title and preface included: {total}')
    print(f'longest prose line: {longest[0]} characters (line {longest[1]}); lines over {WIDTH} characters: {over}')
    print('RESULT:', 'PASS' if ten <= limit and not over else 'FAIL', f'(at most {limit:,} in the ten sections; no prose '
          f'line over {WIDTH} characters)')


main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 5500)
