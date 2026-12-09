"""Scratch scan (subagent, Phase 1): text processing only, run as `python3 -I scan_modules.py FILE...`.

For each Lean module named on the command line it applies the module tests of
scripts/plateau_south_support_side/check_outputs.py (its lines 108 to 120 and its comment/string stripper, copied
here), with the eight target short names of this milestone in place of that checker's two, and reports EVERY hit
(not only the first). It then lists every line holding one of the words decide, rfl, simp, omega, norm_num, with
its line number and text, for the manual review of step 7. It starts no process and writes nothing.
"""

import re
import sys

MODULE_TOKENS = re.compile(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b'
                           r'|#eval|#reduce|#compile|run_cmd|run_elab|run_meta|builtin_initialize|set_option')
DECLARATION_WORD = re.compile(
    r'\b(instance|attribute|notation|macro_rules|macro|syntax|elab_rules|elab|opaque|partial|initialize|export|def'
    r'|abbrev|structure|inductive|class|declare_syntax_cat|deriving|infixl|infixr|infix|prefix|postfix)\b')
THEOREM_WORD = re.compile(r'\btheorem\b')
THEOREM_HEAD = re.compile(r'[ \t]*(private[ \t]+)?theorem[ \t]+')
THEOREM_NAME = re.compile(r'[^ \t({\[:]*')
PRIVATE_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_']*")
TARGET_NAMES = (
    'firstContact_later_visits_pos',
    'firstContact_later_visits_mod_four',
    'firstContact_four_le_later_visits_of_not_exchanged',
    'firstContact_exchanged_of_gap_three',
    'firstContact_later_counts_of_gap_four_of_not_exchanged',
    'topRight_cell_shares_iff_onGamma_succ',
    'topRight_cell_not_shares_iff_onGamma_succ_succ',
    'topRight_cell_onGamma_succ_xor_succ_succ',
)
TACTIC_WORD = re.compile(r'\b(decide|rfl|simp|omega|norm_num)\b')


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


def scan(path):
    with open(path, encoding='utf-8') as handle:
        text = handle.read()
    raw_lines = text.split('\n')
    code_lines = strip_comments_and_strings(text).split('\n')
    hits = []
    theorems = []
    for number, line in enumerate(raw_lines, 1):
        for match in MODULE_TOKENS.finditer(line):
            hits.append((number, 'token', match.group(0)))
        code = code_lines[number - 1]
        for match in DECLARATION_WORD.finditer(code):
            hits.append((number, 'declaration word', match.group(1)))
        if '@[' in code:
            hits.append((number, 'attribute', '@['))
        occurrences = THEOREM_WORD.findall(code)
        if occurrences:
            head = THEOREM_HEAD.match(code)
            if len(occurrences) != 1 or not head:
                hits.append((number, 'theorem placement', code.strip()))
                continue
            name = THEOREM_NAME.match(code, head.end()).group(0)
            if head.group(1):
                if not PRIVATE_NAME.fullmatch(name):
                    hits.append((number, 'private theorem name', name))
                theorems.append((number, 'private', name))
            else:
                if name not in TARGET_NAMES:
                    hits.append((number, 'public theorem name', name))
                theorems.append((number, 'public', name))
    tactic_lines = []
    for number, code in enumerate(code_lines, 1):
        words = TACTIC_WORD.findall(code)
        if words:
            tactic_lines.append((number, ','.join(words), raw_lines[number - 1].strip()))
    return hits, theorems, tactic_lines


def main(paths):
    total_hits = 0
    for path in paths:
        hits, theorems, tactic_lines = scan(path)
        total_hits += len(hits)
        print('== ' + path)
        print('hits: ' + str(len(hits)))
        for hit in hits:
            print('  HIT line %d: %s: %s' % hit)
        print('theorems: %d (public %d, private %d)' % (
            len(theorems), sum(1 for t in theorems if t[1] == 'public'),
            sum(1 for t in theorems if t[1] == 'private')))
        for number, kind, name in theorems:
            print('  line %d: %s %s' % (number, kind, name))
        print('lines with decide/rfl/simp/omega/norm_num: ' + str(len(tactic_lines)))
        for number, words, text in tactic_lines:
            print('  line %d [%s]: %s' % (number, words, text))
    print('total hits: ' + str(total_hits))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
