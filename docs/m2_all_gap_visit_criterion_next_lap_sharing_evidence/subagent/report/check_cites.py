"""check_cites.py (subagent scratch, Phase 4, Task A): the citation check, sharing no code with the text generator.
Text processing only; it starts no process. Usage: python3 -I check_cites.py TEXT

A citation is a code span holding a declaration name followed, after ' (' or ', ', by a code span holding a Lean
file's repository path, a colon and a line number. For each, the cited line of the cited file must hold the name's
last component as a whole word; the line is printed. Every code span of the form path.lean:line in the text (outside
code blocks and block quotations) must belong to such a citation. The six closed modules are never opened."""
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
CLOSED = {'BlankReplayCandidates.lean', 'BlankReplayCorrespondence.lean', 'BlankReplayCoverage.lean',
          'BlankReplayObservation.lean', 'BlankReplayState.lean', 'ReplayTraversal.lean'}
CITE = re.compile(r'`([A-Za-z_][A-Za-z0-9_.\']*)`\s*(?:\(|,)\s*`([A-Za-z0-9_/]+\.lean):(\d+)`')
SPAN = re.compile(r'`([A-Za-z0-9_/]+\.lean):(\d+)`')


def read_lines(path):
    with open(path, encoding='utf-8') as handle:
        return handle.read().split('\n')


def prose(lines):
    """The text outside code blocks and block quotations, paragraphs joined so that a citation may cross a line."""
    out, para, fence = [], [], False
    for line in lines:
        if line.startswith('```'):
            fence = not fence
            out.append(' '.join(para))
            para = []
            continue
        if fence or line.startswith('>'):
            continue
        if not line.strip() or line.startswith('|') or line.startswith('#'):
            out.append(' '.join(para))
            para = []
            out.append(line)
            continue
        para.append(line.strip())
    out.append(' '.join(para))
    return out


def main(text_path):
    segments = prose(read_lines(text_path))
    cache = {}
    total, good, bad, spans, cited_spans = 0, 0, 0, 0, 0
    print(f'text: {text_path}')
    for seg in segments:
        spans += len(SPAN.findall(seg))
        for match in CITE.finditer(seg):
            total += 1
            cited_spans += 1
            name, path, line = match.group(1), match.group(2), int(match.group(3))
            if path.split('/')[-1] in CLOSED:
                bad += 1
                print(f'FAIL {name} {path}:{line}: a closed module; not opened')
                continue
            if path not in cache:
                cache[path] = read_lines(REPO + '/' + path)
            src = cache[path]
            text = src[line - 1] if 0 < line <= len(src) else ''
            last = name.split('.')[-1]
            hit = re.search(r'(?<![A-Za-z0-9_\'])' + re.escape(last) + r'(?![A-Za-z0-9_\'])', text) is not None
            if hit:
                good += 1
            else:
                bad += 1
            print(f'{"OK  " if hit else "FAIL"} {name} {path}:{line} | {text.strip()[:150]}')
    print(f'citations: {total}; cited line holds the name: {good}; does not: {bad}')
    print(f'code spans of the form path.lean:line: {spans}; inside a citation: {cited_spans}; outside: '
          f'{spans - cited_spans}')
    print(f'files opened: {len(cache)}')
    print('RESULT:', 'PASS' if bad == 0 and total > 0 and spans == cited_spans else 'FAIL')


main(sys.argv[1])
