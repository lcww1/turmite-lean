#!/usr/bin/env python3
"""Orchestrator (lvs): make the copy for the evidence of one output of original_checkout_state_lvs.py. The script's
last line ends with two fields about the ADDITIONAL untracked files of the original checkout (a digest of their
list and their newest modification time). The commission has those files reported by aggregate count only, so the
copy leaves the two fields out and says so in its first line; everything else is unchanged. A header of the input
(the lines before the line that starts with `taken `) is dropped, and so is a note of the harness about its
shell's directory after a displayed result. Text only.
usage: python3 -I original_checkout_output_for_evidence_lvs.py <output of the script, or its displayed result> <out (must not exist)>"""
import os, re, sys
src, out = sys.argv[1:3]
assert not os.path.exists(out)
L = open(src, encoding='utf-8').read().rstrip('\n').split('\n')
i = [n for n, l in enumerate(L) if l.startswith('taken ')]
assert len(i) == 1
L = [l for l in L[i[0]:] if not l.startswith('Shell cwd was reset to ')]   # a note of the harness after a displayed result
m = re.match(r'^(untracked files in all: \d+ \| in the private list: \d+ \| additional \(aggregate\): \d+) \| sha256 of the additional-files list [0-9a-f]{64} \| newest modification among them \S+ \S+ GMT$', L[-1])
assert m and len(L) == 13, (len(L), L[-1][:60])        # the script prints thirteen lines
assert not any('additional-files' in l or 'newest modification' in l for l in L[:-1])
L[-1] = m.group(1)
head = ("The orchestrating session's read-only check of the original checkout, as its script displayed it, WITHOUT the last "
        "two fields of the last line (a digest of the list of additional untracked files and their newest modification "
        "time: the commission has those files reported by aggregate count only).")
open(out, 'w', encoding='utf-8').write(head + '\n' + '\n'.join(L) + '\n')
print('written: %d lines | last line: %s' % (len(L) + 1, L[-1]))
