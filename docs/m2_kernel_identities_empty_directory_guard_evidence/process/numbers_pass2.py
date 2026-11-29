"""numbers_pass2.py -- Phase 4 (kie), part (c) of the second reading of the session's texts: every number in the second
versions of the evidence README and of the commit message, with its line and a few words around it, so that each can
be checked against an output (the checks are in A/review_of_session_texts_pass2.txt). A number is a run of digits
(with ',' or '.' inside, as in 7,332 or 5.5) that is not part of a longer name (digits next to a letter, '_', '/',
'.' before or '-' are skipped, so paths, hashes, stamps and dates are not listed; the review checks those names
separately), or a number word (one ... twenty, the ordinals first ... fourteenth, and 'both'), any letter case. Reads
two files; writes OUT (mode 'x') and prints it.
Usage: python3 -I numbers_pass2.py OUT.txt      ASCII."""
import re, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
TEXTS = [SP + '/kie_inputs_phase4/texts/evidence_README.md', SP + '/kie_inputs_phase4/texts/commit_message.txt']
WORDS = ('one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen '
         'eighteen nineteen twenty first second third fourth fifth sixth seventh eighth ninth tenth eleventh twelfth '
         'thirteenth fourteenth both').split()
OUT = open(sys.argv[1], 'x', encoding='utf-8')


def say(s=''):
    OUT.write(s + '\n')
    print(s)


num = re.compile(r'(?<![\w./-])(\d[\d,.]*\d|\d)(?![\w/-])')
word = re.compile(r'\b(' + '|'.join(WORDS) + r')\b', re.I)
name = re.compile(r'\S*\d\S*')
for path in TEXTS:
    lines = open(path, encoding='utf-8').read().split('\n')
    say(f'== {path} ({len(lines)} lines)')
    total_n = total_w = 0
    for no, line in enumerate(lines, 1):
        found = []
        for m in num.finditer(line):
            found.append(('number', m.group(1), m.start()))
        for m in word.finditer(line):
            found.append(('word', m.group(1), m.start()))
        for kind, val, pos in sorted(found, key=lambda x: x[2]):
            ctx = line[max(0, pos - 35):pos + len(val) + 35].replace('`', '')
            say(f'  {no:4d} {kind:6s} {val!a:>12}  ...{ctx!a}...')
            if kind == 'number':
                total_n += 1
            else:
                total_w += 1
    say(f'  numbers {total_n}, number words {total_w}')
    say('')
OUT.close()
