"""Text processing only (Phase 4, Task A): check every tagged quotation of a Markdown text against its source.

  python3 -I quote_check.py TEXT OUT

A tagged quotation is «text»[C:n], «text»[C:n-m], «text»[M2:path:n] or «text»[M2:path:n-m], anywhere in the text (also
inside block quotations and tables; a quotation may run over a line break). C names lines of the verbatim record
docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md, M2 a file of the repository by its repository path.
The check: the quoted text with white space collapsed occurs in the named line or lines joined by single spaces, white
space collapsed. Also reported: every guillemet that does not belong to a tagged quotation. Writes OUT (exclusive
creation) and prints a summary. This script shares no code with the generator. Starts no process.
"""
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
RECORD = 'docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md'
CLOSED = ('BlankReplayCandidates', 'BlankReplayCorrespondence', 'BlankReplayCoverage', 'BlankReplayObservation',
          'BlankReplayState', 'ReplayTraversal')
PATTERN = re.compile(r'«(.*?)»\[(C|M2):([^\]]+)\]', re.S)


def squash(text):
    return re.sub(r'\s+', ' ', text).strip()


def source_lines(relative):
    if any(relative == f'TurmiteLean/Parity/{name}.lean' for name in CLOSED):
        raise SystemExit(f'refused: closed module {relative}')
    with open(f'{REPO}/{relative}', encoding='utf-8') as handle:
        return handle.read().split('\n')


def main(text_path, out_path):
    text = open(text_path, encoding='utf-8').read()
    results = []
    spans = []
    cache = {}
    for match in PATTERN.finditer(text):
        spans.append((match.start(), match.end()))
        quoted, kind, spec = match.group(1), match.group(2), match.group(3)
        if kind == 'C':
            relative, lines = RECORD, spec
        else:
            relative, lines = spec.rsplit(':', 1)
        first, _, last = lines.partition('-')
        first = int(first)
        last = int(last) if last else first
        if relative not in cache:
            cache[relative] = source_lines(relative)
        joined = squash(' '.join(cache[relative][first - 1:last]))
        ok = squash(quoted) in joined
        line_no = text.count('\n', 0, match.start()) + 1
        results.append(f'{"OK  " if ok else "FAIL"} text line {line_no} [{kind}:{spec}] {squash(quoted)[:90]}')
    stray = []
    for position, char in enumerate(text):
        if char in '«»' and not any(start <= position < end for start, end in spans):
            stray.append(text.count('\n', 0, position) + 1)
    failures = sum(1 for line in results if line.startswith('FAIL'))
    summary = [f'quotation check of {text_path}', f'tagged quotations: {len(results)}; OK: {len(results) - failures}; '
               f'FAIL: {failures}; guillemets outside a tagged quotation: {len(stray)} {stray}']
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(summary + results) + '\n')
    print('\n'.join(summary))
    for line in results:
        if line.startswith('FAIL'):
            print(line)
    return 1 if failures or stray else 0


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('usage: quote_check.py TEXT OUT')
    sys.exit(main(sys.argv[1], sys.argv[2]))
