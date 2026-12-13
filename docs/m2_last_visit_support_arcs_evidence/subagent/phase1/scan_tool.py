"""Source scan of the new Lean modules (maker: the Phase 1 subagent).

Text processing only. It applies the token lists of scripts/plateau_north_edge_history/check_outputs.py lines 108 to
120 (read, not imported) with FOUR target short names in place of that file's two, as described in its lines 8 to 34:
MODULE_TOKENS anywhere in the text (comments included); outside comments and string literals: no declaration or
command word of DECLARATION_WORD as a whole word, every whole word `theorem` at the start of a line after optional
white space and at most `private`, followed by a name (private: [A-Za-z][A-Za-z0-9_']*, public: one of the four target
short names), at most one theorem per line, and no `@[`. It also lists, with line numbers, every line of code (comments
stripped) holding one of the tactic words decide, rfl, simp, omega, and every line holding a numeral directly after
one of the stage words, for the manual review of step 7.

Usage: python3 -I scan_tool.py OUTFILE MODULE...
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
TARGETS = {
    'topRight_cell_north_history_eq_natParity_last_pass',
    'topRight_cell_last_pass_exchanged',
    'topRight_cell_side_history_eq_natParity_last_pass',
    'not_both_entry_sides_support_of_gap_three',
}
TACTIC_WORD = re.compile(r'\b(decide|rfl|simp|omega)\b')
STAGE_NUMERAL = re.compile(
    r'\b(lapIter|visitCount|returnTime|walkFootprint|tiling|historyParity|W|visitedIter|countersIter|labelsIter)'
    r'\s+\(?\s*[0-9]')


def strip(text):
    """Blank out /- ... -/ blocks (nested), -- line comments and "..." string literals, keeping line breaks."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        two = text[i:i + 2]
        if depth > 0:
            if two == '/-':
                depth += 1
                out.append('  ')
                i += 2
            elif two == '-/':
                depth -= 1
                out.append('  ')
                i += 2
            else:
                out.append('\n' if ch == '\n' else ' ')
                i += 1
        elif in_string:
            if ch == '\\' and i + 1 < n:
                out.append('  ' if text[i + 1] != '\n' else ' \n')
                i += 2
            elif ch == '"':
                in_string = False
                out.append(' ')
                i += 1
            else:
                out.append('\n' if ch == '\n' else ' ')
                i += 1
        else:
            if two == '/-':
                depth = 1
                out.append('  ')
                i += 2
            elif two == '--':
                j = text.find('\n', i)
                if j < 0:
                    j = n
                out.append(' ' * (j - i))
                i = j
            elif ch == '"':
                in_string = True
                out.append(' ')
                i += 1
            else:
                out.append(ch)
                i += 1
    return ''.join(out)


def scan(path, lines_out):
    text = open(path, encoding='utf-8').read()
    hits = 0
    lines_out.append('== module ' + path)
    for k, line in enumerate(text.split('\n'), 1):
        for m in MODULE_TOKENS.finditer(line):
            lines_out.append('HIT module-token line %d: %r' % (k, m.group(0)))
            hits += 1
    code = strip(text)
    theorems = []
    for k, line in enumerate(code.split('\n'), 1):
        for m in DECLARATION_WORD.finditer(line):
            lines_out.append('HIT declaration-word line %d: %r' % (k, m.group(0)))
            hits += 1
        if '@[' in line:
            lines_out.append('HIT attribute line %d' % k)
            hits += 1
        occ = THEOREM_WORD.findall(line)
        if occ:
            if len(occ) > 1:
                lines_out.append('HIT two theorems on line %d' % k)
                hits += 1
            head = THEOREM_HEAD.match(line)
            if not head:
                lines_out.append('HIT theorem not at line start, line %d' % k)
                hits += 1
                continue
            name = THEOREM_NAME.match(line, head.end()).group(0)
            if head.group(1):
                ok = PRIVATE_NAME.fullmatch(name) is not None
                kind = 'private'
            else:
                ok = name in TARGETS
                kind = 'public'
            theorems.append((k, kind, name, ok))
            if not ok:
                lines_out.append('HIT bad theorem name line %d: %s %r' % (k, kind, name))
                hits += 1
    for k, kind, name, ok in theorems:
        lines_out.append('theorem line %d: %s %s %s' % (k, kind, name, 'ok' if ok else 'BAD'))
    lines_out.append('theorem count: %d (public %d, private %d)' % (
        len(theorems), sum(1 for t in theorems if t[1] == 'public'), sum(1 for t in theorems if t[1] == 'private')))
    for k, line in enumerate(code.split('\n'), 1):
        tw = TACTIC_WORD.findall(line)
        if tw:
            lines_out.append('tactic-word line %d %s: %s' % (k, ','.join(tw), line.strip()))
    for k, line in enumerate(code.split('\n'), 1):
        if STAGE_NUMERAL.search(line):
            lines_out.append('HIT stage word followed by a numeral, line %d: %s' % (k, line.strip()))
            hits += 1
    lines_out.append('hits: %d' % hits)
    return hits


def main():
    out = sys.argv[1]
    lines = []
    total = 0
    for path in sys.argv[2:]:
        total += scan(path, lines)
    lines.append('TOTAL hits: %d' % total)
    with open(out, 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines) + '\n')
    print('\n'.join(l for l in lines if l.startswith(('HIT', 'TOTAL', 'theorem count', '== module'))))


if __name__ == '__main__':
    main()
