"""Text processing only (Phase 6, Task B, item 5): compare the session's two example files as first elaborated (the
copies issued with Phase 5) with the corrected copies issued with Phase 6, outside their doc comments.

  python3 -I p6_lean_comment_compare.py OUT

A doc comment is a block that opens with /-- or /-! and closes with the next -/ (these files nest none). Each file is
compared twice: whole (the changed lines are counted by difflib) and with every doc comment removed (equal or not).
Writes OUT (exclusive creation) and prints it. Starts no process; reads the four named files only.
"""
import difflib
import hashlib
import re
import sys

P5 = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_phase5'
P6 = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_phase6'
NAMES = ['conform_corrections_orch.lean.txt', 'conform_corrections_more_orch.lean.txt']


def strip_doc(text):
    return re.sub(r'/-[-!].*?-/', '/-DOC-/', text, flags=re.S)


def main(out_path):
    out = []
    for name in NAMES:
        old = open(f'{P5}/{name}', encoding='utf-8').read()
        new = open(f'{P6}/{name}', encoding='utf-8').read()
        diff = list(difflib.unified_diff(old.splitlines(), new.splitlines(), lineterm='', n=0))
        removed = sum(1 for line in diff if line.startswith('-') and not line.startswith('---'))
        added = sum(1 for line in diff if line.startswith('+') and not line.startswith('+++'))
        hunks = [line for line in diff if line.startswith('@@')]
        same = strip_doc(old) == strip_doc(new)
        out.append(f'{name}: as first elaborated {len(old.splitlines())} lines '
                   f'(sha256 {hashlib.sha256(old.encode()).hexdigest()}), corrected {len(new.splitlines())} lines '
                   f'(sha256 {hashlib.sha256(new.encode()).hexdigest()}); hunks {len(hunks)} {hunks}; lines removed '
                   f'{removed}, added {added}; identical outside doc comments: {same}; doc comments '
                   f'{len(re.findall(r"/-[-!]", old))} and {len(re.findall(r"/-[-!]", new))}')
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    print('\n'.join(out))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: p6_lean_comment_compare.py OUT')
    main(sys.argv[1])
