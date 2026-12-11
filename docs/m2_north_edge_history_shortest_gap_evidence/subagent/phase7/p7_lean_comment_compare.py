"""Text processing only (Phase 7, Task B, item 4): compare the three issued versions of the session's second example
file, conform_corrections_more_orch.lean.txt, as first elaborated (issued with Phase 5), after the first correction
(issued with Phase 6) and after the second correction (issued with Phase 7), outside their doc comments, and show the
corrected header of the last.

  python3 -I p7_lean_comment_compare.py OUT

A doc comment is a block that opens with /-- or /-! and closes with the next -/ (the file nests none). For each pair
of versions: the hunks and changed lines of a line diff, and whether the texts with every doc comment removed are
equal. For the last version: occurrences of east, East and c.1 + 1 outside its doc comments, and its header (the
module doc comment) in full. Writes OUT (exclusive creation) and prints it. Starts no process; reads three files.
"""
import difflib
import hashlib
import re
import sys

ROOT = '/private/tmp/claude-501/s/287161708042/scratchpad'
NAME = 'conform_corrections_more_orch.lean.txt'
VERSIONS = [('Phase 5 (as first elaborated)', f'{ROOT}/neh_inputs_phase5/{NAME}'),
            ('Phase 6 (first correction)', f'{ROOT}/neh_inputs_phase6/{NAME}'),
            ('Phase 7 (second correction)', f'{ROOT}/neh_inputs_phase7/{NAME}')]
DOC = re.compile(r'/-[-!].*?-/', re.S)


def main(out_path):
    texts = [(label, path, open(path, encoding='utf-8').read()) for label, path in VERSIONS]
    out = []
    for label, path, text in texts:
        out.append(f'{label}: {path}: {len(text.splitlines())} lines, {len(text.encode())} bytes, sha256 '
                   f'{hashlib.sha256(text.encode()).hexdigest()}, doc comments {len(DOC.findall(text))}')
    for (la, _pa, ta), (lb, _pb, tb) in ((texts[0], texts[1]), (texts[1], texts[2]), (texts[0], texts[2])):
        diff = list(difflib.unified_diff(ta.splitlines(), tb.splitlines(), lineterm='', n=0))
        hunks = [line for line in diff if line.startswith('@@')]
        removed = [line for line in diff if line.startswith('-') and not line.startswith('---')]
        added = [line for line in diff if line.startswith('+') and not line.startswith('+++')]
        same = DOC.sub('/-DOC-/', ta) == DOC.sub('/-DOC-/', tb)
        out.append(f'{la} -> {lb}: hunks {hunks}; lines removed {len(removed)}, added {len(added)}; identical outside '
                   f'doc comments: {same}')
        if (la, lb) == (texts[1][0], texts[2][0]):
            out.extend('  ' + line for line in removed + added)
    last = texts[2][2]
    code = DOC.sub('/-DOC-/', last)
    out.append(f'outside the doc comments of the last version: east {len(re.findall("east", code))}, '
               f'East {len(re.findall("East", code))}, c.1 + 1 {code.count("c.1 + 1")}')
    header = DOC.search(last)
    out.append('the module doc comment of the last version, in full:')
    out.extend('  ' + line for line in header.group(0).splitlines())
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    print('\n'.join(out))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: p7_lean_comment_compare.py OUT')
    main(sys.argv[1])
