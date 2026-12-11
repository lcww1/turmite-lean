"""Text processing only (Phase 4, Task A): check every citation of a declaration by path:line in a Markdown text.

  python3 -I cite_check.py TEXT OUT

A citation is a name in backticks followed by a space and, in parentheses, a backticked repository path with a line
number: `name` (`path:line`). Fenced code blocks are left out and white space is collapsed before the search. The
check: the cited line of the cited file contains the cited name, or, for a dotted name, its last component (reported as
such). Writes OUT (exclusive creation) and prints a summary. Starts no process.
"""
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
CLOSED = ('BlankReplayCandidates', 'BlankReplayCorrespondence', 'BlankReplayCoverage', 'BlankReplayObservation',
          'BlankReplayState', 'ReplayTraversal')


def main(text_path, out_path):
    text = open(text_path, encoding='utf-8').read()
    text = re.sub(r'^```.*?^```', ' ', text, flags=re.S | re.M)
    flat = re.sub(r'\s+', ' ', text)
    results = []
    files = {}
    for match in re.finditer(r'`([^`]+)` \(`([^`]+?):(\d+)`\)', flat):
        name, relative, number = match.group(1), match.group(2), int(match.group(3))
        if any(relative == f'TurmiteLean/Parity/{closed}.lean' for closed in CLOSED):
            raise SystemExit(f'refused: closed module {relative}')
        if relative not in files:
            files[relative] = open(f'{REPO}/{relative}', encoding='utf-8').read().split('\n')
        line = files[relative][number - 1] if number <= len(files[relative]) else ''
        if name in line:
            verdict = 'OK  '
        elif '.' in name and name.rsplit('.', 1)[1] in line:
            verdict = 'OK (last component)'
        else:
            verdict = 'FAIL'
        results.append(f'{verdict} `{name}` ({relative}:{number}): {line.strip()[:100]}')
    failures = sum(1 for line in results if line.startswith('FAIL'))
    summary = [f'citation check of {text_path}', f'citations: {len(results)}; FAIL: {failures}; distinct: '
               f'{len(set(results))}']
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(summary + results) + '\n')
    print('\n'.join(summary))
    for line in results:
        if line.startswith('FAIL'):
            print(line)
    return 1 if failures else 0


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('usage: cite_check.py TEXT OUT')
    sys.exit(main(sys.argv[1], sys.argv[2]))
