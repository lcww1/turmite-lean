"""Scratch check (subagent, Phase 1c): text processing only, run as `python3 -I index_check.py FILE...`.

For each Lean module named on the command line it blanks comments and string literals (the stripper of
scripts/plateau_south_support_side/check_outputs.py, copied in scan_modules.py and here) and lists, from the CODE
only: every distinct argument written after `lapIter`, after `historyParity Parity.blank blank_blockAligned`, after
`stageCertificate Parity.blank blank_blockAligned`, after `natParity`, after `originIter` and after
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport` (a parenthesised group or one token), whether any of
them is a bare numeral, and every line holding the word `decide`. It starts no process and writes nothing.
"""

import re
import sys


def strip_comments_and_strings(text):
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth > 0:
            if text.startswith('/-', i):
                depth += 1
                out.append('  ')
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                out.append('  ')
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            out.append('  ')
            i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            j = min(j + 1, n)
            out.append(''.join('\n' if c == '\n' else ' ' for c in text[i:j]))
            i = j
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


HEADS = ['lapIter', 'historyParity Parity.blank blank_blockAligned', 'stageCertificate Parity.blank blank_blockAligned',
         'natParity', 'originIter', 'returnTime Parity.blank blank_blockAligned.finiteRotorSupport']


def argument_after(code, start):
    i = start
    while i < len(code) and code[i] in ' \t\n':
        i += 1
    if i >= len(code):
        return None
    if code[i] == '(':
        depth = 0
        j = i
        while j < len(code):
            if code[j] == '(':
                depth += 1
            elif code[j] == ')':
                depth -= 1
                if depth == 0:
                    return ' '.join(code[i + 1:j].split())
            j += 1
        return None
    match = re.match(r"[^\s()⟨⟩,]+", code[i:])
    return match.group(0) if match else None


def main(paths):
    for path in paths:
        with open(path, encoding='utf-8') as handle:
            text = handle.read()
        code = strip_comments_and_strings(text)
        print('== ' + path)
        for head in HEADS:
            pattern = re.compile(r'(?<![A-Za-z0-9_.])' + re.escape(head) + r'(?![A-Za-z0-9_\'])')
            arguments = {}
            for match in pattern.finditer(code):
                argument = argument_after(code, match.end())
                if argument is None:
                    continue
                line = code.count('\n', 0, match.start()) + 1
                arguments.setdefault(argument, []).append(line)
            numerals = [a for a in arguments if re.fullmatch(r'[0-9]+', a)]
            print(head + ': ' + str(len(arguments)) + ' distinct arguments; bare numerals: ' + repr(numerals))
            for argument in sorted(arguments):
                print('  ' + argument + '  (lines ' + ','.join(str(x) for x in arguments[argument]) + ')')
        decide_lines = [k + 1 for k, line in enumerate(code.split('\n')) if re.search(r'\bdecide\b', line)]
        print('lines with decide: ' + repr(decide_lines))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
