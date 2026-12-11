"""Text processing only: the source scan of the new Lean modules (step 7 of the brief, and a pre-check before placing).

Usage: python3 -I scan_modules.py FILE...   (each FILE an absolute path of a Lean module or of a draft of one)

It starts no process and writes nothing: it reads each file as UTF-8 and prints. The token lists are copied verbatim
from /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_all_gap_sharing/check_outputs.py lines 108 to 120 (read, not
imported). The comment and string stripper is my own implementation of the description in that file's header (lines 12
to 14 and 26 to 27): /- ... -/ blocks (nested ones included), -- line comments and "..." literals are blanked out, line
breaks kept; character literals are not recognised (so the scan also reports every double quote and every single quote
standing between two non-word characters in the code, of which there should be none).

Checks per file, each reported as PASS or FAIL with the offending lines:
 S1 MODULE_TOKENS anywhere in the text (comments and docstrings included);
 S2 DECLARATION_WORD anywhere in the stripped code;
 S3 every whole word `theorem` in the stripped code stands at a line start after optional white space and at most
    `private`, followed by a name; a private name matches PRIVATE_NAME, a public one is one of the two target names;
    at most one theorem per line;
 S4 no `@[` in the stripped code;
 S5 no double quote in the stripped code and no character literal of the form 'x' in the stripped code.
Then it LISTS (it does not judge) every whole-word occurrence of decide, rfl, simp, omega, norm_num in the stripped
code, with its line number and the line, followed by the nearest preceding `have`/`show`/`theorem` line, so that the
goal of each call can be stated in the hand-back.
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
TARGET_NAMES = ('topRight_cell_even_and_south_history_eq_north_history',
                'topRight_cell_visit_iff_north_history_odd_of_gap_three')
TACTIC_WORD = re.compile(r'\b(decide|rfl|simp|omega|norm_num)\b')
CHAR_LITERAL = re.compile(r"(?<![A-Za-z0-9_'.])'[^'\s]'")


def strip(text):
    """Blank out /- -/ blocks (nested), -- comments and "..." strings, keeping line breaks."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    in_line_comment = False
    while i < n:
        ch = text[i]
        two = text[i:i + 2]
        if in_line_comment:
            if ch == '\n':
                in_line_comment = False
                out.append('\n')
            else:
                out.append(' ')
            i += 1
            continue
        if depth > 0:
            if two == '/-':
                depth += 1
                out.append('  ')
                i += 2
                continue
            if two == '-/':
                depth -= 1
                out.append('  ')
                i += 2
                continue
            out.append('\n' if ch == '\n' else ' ')
            i += 1
            continue
        if in_string:
            if ch == '\\' and i + 1 < n:
                out.append('  ' if text[i + 1] != '\n' else ' \n')
                i += 2
                continue
            if ch == '"':
                in_string = False
            out.append('\n' if ch == '\n' else ' ')
            i += 1
            continue
        if two == '/-':
            depth = 1
            out.append('  ')
            i += 2
            continue
        if two == '--':
            in_line_comment = True
            out.append('  ')
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(' ')
            i += 1
            continue
        out.append(ch)
        i += 1
    return ''.join(out)


def scan(path):
    text = open(path, encoding='utf-8').read()
    code = strip(text)
    if len(code) != len(text) or code.count('\n') != text.count('\n'):
        print('  internal: stripper changed the length or the line count')
    raw_lines = text.split('\n')
    code_lines = code.split('\n')
    ok = True
    print('FILE', path)
    print('  lines', text.count('\n'), 'characters', len(text), 'bytes', len(text.encode('utf-8')))
    hits = [(k + 1, m.group(0)) for k, line in enumerate(raw_lines) for m in MODULE_TOKENS.finditer(line)]
    print('  S1 module tokens anywhere:', 'PASS' if not hits else 'FAIL %r' % hits)
    ok = ok and not hits
    hits = [(k + 1, m.group(0)) for k, line in enumerate(code_lines) for m in DECLARATION_WORD.finditer(line)]
    print('  S2 declaration words in code:', 'PASS' if not hits else 'FAIL %r' % hits)
    ok = ok and not hits
    bad = []
    names = []
    for k, line in enumerate(code_lines):
        found = list(THEOREM_WORD.finditer(line))
        if not found:
            continue
        if len(found) > 1:
            bad.append((k + 1, 'more than one theorem'))
            continue
        m = THEOREM_HEAD.match(line)
        if not m or m.end() <= found[0].start():
            bad.append((k + 1, 'theorem not at line start'))
            continue
        name = THEOREM_NAME.match(line, m.end()).group(0)
        if m.group(1):
            if not PRIVATE_NAME.fullmatch(name):
                bad.append((k + 1, 'private name %r' % name))
            names.append(('private', name, k + 1))
        else:
            if name not in TARGET_NAMES:
                bad.append((k + 1, 'public name %r' % name))
            names.append(('public', name, k + 1))
    print('  S3 theorem heads:', 'PASS' if not bad else 'FAIL %r' % bad)
    ok = ok and not bad
    for kind, name, line_no in names:
        print('     %-7s line %4d  %s' % (kind, line_no, name))
    hits = [k + 1 for k, line in enumerate(code_lines) if '@[' in line]
    print('  S4 no @[ in code:', 'PASS' if not hits else 'FAIL lines %r' % hits)
    ok = ok and not hits
    hits = [k + 1 for k, line in enumerate(code_lines) if '"' in line or CHAR_LITERAL.search(line)]
    print('  S5 no string or character literal in code:', 'PASS' if not hits else 'FAIL lines %r' % hits)
    ok = ok and not hits
    print('  tactic words decide/rfl/simp/omega/norm_num in code (listed, not judged):')
    count = 0
    for k, line in enumerate(code_lines):
        for m in TACTIC_WORD.finditer(line):
            count += 1
            ctx = ''
            for j in range(k, -1, -1):
                s = code_lines[j].strip()
                if s.startswith(('have ', 'show ', 'theorem ', 'private theorem ', 'rcases ', '· have ')) or j == k and s:
                    ctx = '%d: %s' % (j + 1, raw_lines[j].strip())
                    if j != k:
                        break
            print('     line %4d  %-8s | %s' % (k + 1, m.group(0), raw_lines[k].strip()))
            if ctx and not ctx.startswith('%d:' % (k + 1)):
                print('                         context ' + ctx)
    print('  tactic word count:', count)
    print('  RESULT', 'PASS' if ok else 'FAIL')
    return ok


if __name__ == '__main__':
    if len(sys.argv) < 2:
        sys.exit('usage: scan_modules.py FILE...')
    results = [scan(p) for p in sys.argv[1:]]
    print('ALL PASS' if all(results) else 'SOME FAIL')
