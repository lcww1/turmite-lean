"""check_quotes.py (subagent scratch, Phase 4, Task A): the quotation check, written apart from the text generator and
sharing no code with it. Text processing only; it starts no process. Usage: python3 -I check_quotes.py TEXT

Every quotation in guillemets outside code blocks and block quotations must carry a tag [C:n], [C:n-m],
[M2:path:n] or [M2:path:n-m]; the quoted text, white space collapsed, must occur in the named line or lines of the
verbatim record (C) or of the repository file (M2), the lines joined by single spaces. Paragraphs are joined first,
so a quotation may run over a line break. The script also counts the prose words and the longest prose line (outside
code blocks, tables and block quotations), and lists guillemets in block quotations, which are not checked here."""
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
RECORD = REPO + '/docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md'
CLOSED = {'BlankReplayCandidates.lean', 'BlankReplayCorrespondence.lean', 'BlankReplayCoverage.lean',
          'BlankReplayObservation.lean', 'BlankReplayState.lean', 'ReplayTraversal.lean'}
TAG = re.compile(r'«([^«»]*)»\[([^\]]*)\]')


def read_lines(path):
    with open(path, encoding='utf-8') as handle:
        return handle.read().split('\n')


def squash(text):
    return ' '.join(text.split())


def segments(lines):
    """Prose paragraphs (joined), table rows and headings, with their first line number; code and block quotations
    are skipped. Also returns the prose statistics and the block-quotation lines."""
    segs, para, start, fence, words, ten, longest, quoted, seen_one = [], [], 0, False, 0, 0, (0, 0), [], False

    def flush():
        nonlocal para
        if para:
            segs.append((start, ' '.join(para)))
            para = []

    for number, line in enumerate(lines, 1):
        if line.startswith('```'):
            flush()
            fence = not fence
            continue
        if fence:
            continue
        if line.startswith('>'):
            flush()
            quoted.append((number, line))
            continue
        if line.startswith('|'):
            flush()
            segs.append((number, line))
            continue
        if line.startswith('## 1.'):
            seen_one = True
        n = len(line.split())
        words += n
        ten += n if seen_one else 0
        if len(line) > longest[0]:
            longest = (len(line), number)
        if not line.strip() or line.startswith('#') or line.startswith('- '):
            flush()
            if line.strip():
                if line.startswith('- '):
                    para, start = [line], number
                else:
                    segs.append((number, line))
            continue
        if not para:
            start = number
        para.append(line.strip())
    flush()
    return segs, words, ten, longest, quoted


def check(text_path):
    lines = read_lines(text_path)
    record = read_lines(RECORD)
    segs, words, ten, longest, quoted = segments(lines)
    print(f'text: {text_path}')
    print(f'prose words outside code blocks, tables and block quotations: {words} in all; {ten} from the heading of '
          f'section 1 on')
    print(f'longest prose line: {longest[0]} characters (line {longest[1]})')
    total, good, bad, stray = 0, 0, 0, 0
    for number, seg in segs:
        found = list(TAG.finditer(seg))
        opens = seg.count('«')
        closes = seg.count('»')
        if opens != len(found) or closes != len(found):
            stray += 1
            print(f'FAIL line {number}: {opens} opening and {closes} closing guillemets, {len(found)} tagged quotations')
        for match in found:
            total += 1
            quote, tag = squash(match.group(1)), match.group(2)
            parts = tag.split(':')
            try:
                if parts[0] == 'C' and len(parts) == 2:
                    a, _, b = parts[1].partition('-')
                    a, b = int(a), int(b or a)
                    source = squash(' '.join(record[a - 1:b]))
                    where = f'record lines {a}-{b}'
                elif parts[0] == 'M2' and len(parts) == 3:
                    path = parts[1]
                    if path.split('/')[-1] in CLOSED:
                        raise ValueError('closed module named')
                    a, _, b = parts[2].partition('-')
                    a, b = int(a), int(b or a)
                    source = squash(' '.join(read_lines(REPO + '/' + path)[a - 1:b]))
                    where = f'{path} lines {a}-{b}'
                else:
                    raise ValueError('unknown tag form')
            except (ValueError, OSError) as error:
                bad += 1
                print(f'FAIL line {number}: tag [{tag}]: {error}')
                continue
            if quote and quote in source:
                good += 1
                print(f'OK   line {number}: [{tag}] ({where}) «{quote[:90]}{"…" if len(quote) > 90 else ""}»')
            else:
                bad += 1
                print(f'FAIL line {number}: [{tag}] ({where}): quotation not found: «{quote[:120]}»')
    print(f'tagged quotations: {total}; found in their sources: {good}; not found: {bad}; segments with an untagged '
          f'guillemet: {stray}')
    inside = [(n, line) for n, line in quoted if '«' in line]
    print(f'block-quotation lines: {len(quoted)}; of them holding guillemets (quoted text of another document, not '
          f'checked as tags of this text): {len(inside)}')
    for n, line in inside:
        print(f'   line {n}: {line[:110]}')
    print('RESULT:', 'PASS' if bad == 0 and stray == 0 and total > 0 else 'FAIL')


check(sys.argv[1])
