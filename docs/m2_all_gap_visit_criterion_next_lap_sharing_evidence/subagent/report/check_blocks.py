"""check_blocks.py (subagent scratch, Phase 4, Task A): the block-quotation check, sharing no code with the text
generator. Text processing and hashing only; it starts no process. Usage: python3 -I check_blocks.py TEXT

The text must hold exactly four block quotations (runs of lines beginning with '> '), all in its section 6, in this
order: lines 752 to 755 of the earlier report; line 43 of the verbatim record without its first and last character;
lines 915 to 916 of the earlier report; line 46 of the record without its first and last character. Each is compared
with its source, the '> ' prefixes removed: line by line where the source is the earlier report, and white space
collapsed in every case. The first and last characters removed from the record lines are printed. The git blob
identity of the earlier report (sha1 of 'blob <size>' NUL and the bytes) is computed and compared with the identity
that git gave at 0a9680af."""
import hashlib
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
RECORD = REPO + '/docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md'
EARLIER = REPO + '/docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md'
EARLIER_BLOB = 'e58c1168060cfe94050ba23e1039c19567c979b5'


def read_lines(path):
    with open(path, encoding='utf-8') as handle:
        return handle.read().split('\n')


def squash(text):
    return ' '.join(text.split())


def blocks(lines):
    found, current, section, fence = [], None, None, False
    for number, line in enumerate(lines, 1):
        if line.startswith('```'):
            fence = not fence
        if not fence and line.startswith('## '):
            section = line
        if not fence and line.startswith('> '):
            if current is None:
                current = (number, section, [])
                found.append(current)
            current[2].append(line[2:])
        else:
            current = None
    return found


def main(text_path):
    lines = read_lines(text_path)
    record = read_lines(RECORD)
    earlier = read_lines(EARLIER)
    with open(EARLIER, 'rb') as handle:
        data = handle.read()
    blob = hashlib.sha1(b'blob %d\x00' % len(data) + data).hexdigest()
    print(f'text: {text_path}')
    print(f'earlier report: {len(earlier) - 1} lines; git blob identity computed here {blob}; expected {EARLIER_BLOB}: '
          f'{"EQUAL" if blob == EARLIER_BLOB else "DIFFERENT"}')
    found = blocks(lines)
    print(f'block quotations in the text: {len(found)}')
    expected = [('earlier report lines 752-755', earlier[751:755], True),
                ('record line 43 without its first and last character', [record[42].strip()[1:-1]], False),
                ('earlier report lines 915-916', earlier[914:916], True),
                ('record line 46 without its first and last character', [record[45].strip()[1:-1]], False)]
    for n in (43, 46):
        text = record[n - 1].strip()
        print(f'record line {n}: first character {text[0]!r} (U+{ord(text[0]):04X}), last character {text[-1]!r} '
              f'(U+{ord(text[-1]):04X}), {len(text)} characters')
    ok = len(found) == 4
    for k, (label, source, by_line) in enumerate(expected):
        if k >= len(found):
            print(f'FAIL block {k + 1}: missing ({label})')
            ok = False
            continue
        start, section, quoted = found[k]
        same_collapsed = squash(' '.join(quoted)) == squash(' '.join(source))
        same_lines = (quoted == source) if by_line else None
        good = same_collapsed and (same_lines is not False) and section is not None and section.startswith('## 6.')
        ok = ok and good
        print(f'{"OK  " if good else "FAIL"} block {k + 1} at text line {start} ({len(quoted)} lines, in {section!r}): '
              f'{label}; equal with white space collapsed: {same_collapsed}'
              + (f'; equal line by line: {same_lines}' if by_line else ''))
    print('RESULT:', 'PASS' if ok and blob == EARLIER_BLOB else 'FAIL')


main(sys.argv[1])
