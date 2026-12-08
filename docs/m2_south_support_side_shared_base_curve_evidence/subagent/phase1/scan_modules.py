"""Text processing only (Phase 1 subagent scratch): a source scan of the two new modules. It reads the two module files
and prints; it starts no process and writes nothing itself (the shell redirects its output into scan.txt).

Part 1 re-implements, from the text of scripts/plateau_lower_row_separation/check_outputs.py as read (its lines 108-120
and 135-214), the module rules of that checker's scan: the token list anywhere (comments included); outside comments
and string literals the declaration and command words, the two characters @[ and the theorem-head rule, with the two
public target names of this milestone. It reports every hit, not only the first.
Part 2 lists every occurrence, outside comments and strings, of the tactic words decide, rfl, simp, omega and norm_num
(whole words), with its line number and the code line, for the annotation of what each proves.
Part 3 lists every numeral in the code outside comments and strings, with its line, for the same annotation."""
import re

MODULES = [
    '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean',
    '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean',
]
TARGET_NAMES = ('topRight_cell_south_support_side', 'topRight_cell_shared_base_curve')

MODULE_TOKENS = re.compile(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b'
                           r'|#eval|#reduce|#compile|run_cmd|run_elab|run_meta|builtin_initialize|set_option')
DECLARATION_WORD = re.compile(
    r'\b(instance|attribute|notation|macro_rules|macro|syntax|elab_rules|elab|opaque|partial|initialize|export|def'
    r'|abbrev|structure|inductive|class|declare_syntax_cat|deriving|infixl|infixr|infix|prefix|postfix)\b')
THEOREM_WORD = re.compile(r'\btheorem\b')
THEOREM_HEAD = re.compile(r'[ \t]*(private[ \t]+)?theorem[ \t]+')
THEOREM_NAME = re.compile(r'[^ \t({\[:]*')
PRIVATE_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_']*")
TACTIC_WORD = re.compile(r'\b(decide|rfl|simp|omega|norm_num)\b')
NUMERAL = re.compile(r'(?<![A-Za-z0-9_\'.₀₁₂₃₄₅₆₇₈₉])[0-9]+(?![A-Za-z0-9_])')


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


for path in MODULES:
    with open(path, encoding='utf-8') as handle:
        text = handle.read()
    raw = text.split('\n')
    code = strip_comments_and_strings(text).split('\n')
    assert len(raw) == len(code)
    hits = []
    theorems = []
    for number, line in enumerate(raw, 1):
        for match in MODULE_TOKENS.finditer(line):
            hits.append((number, 'token ' + match.group(0)))
        c = code[number - 1]
        for match in DECLARATION_WORD.finditer(c):
            hits.append((number, 'declaration word ' + match.group(1)))
        if '@[' in c:
            hits.append((number, '@['))
        occurrences = THEOREM_WORD.findall(c)
        if occurrences:
            head = THEOREM_HEAD.match(c)
            if len(occurrences) != 1 or not head:
                hits.append((number, 'theorem not at the start of a line or twice on a line'))
            else:
                name = THEOREM_NAME.match(c, head.end()).group(0)
                if head.group(1):
                    theorems.append((number, 'private', name))
                    if not PRIVATE_NAME.fullmatch(name):
                        hits.append((number, 'private theorem name ' + name))
                else:
                    theorems.append((number, 'public', name))
                    if name not in TARGET_NAMES:
                        hits.append((number, 'public theorem name ' + name))
    print('== MODULE', path)
    print('lines', len(raw) - 1 if text.endswith('\n') else len(raw))
    print('Part 1: rule hits', len(hits))
    for h in hits:
        print('  HIT line %d: %s' % h)
    print('Part 1: theorem heads', len(theorems), '(public %d, private %d)' % (
        sum(1 for t in theorems if t[1] == 'public'), sum(1 for t in theorems if t[1] == 'private')))
    for t in theorems:
        print('  line %d: %s %s' % t)
    tactics = [(number, m.group(1), code[number - 1].strip())
               for number in range(1, len(code) + 1) for m in TACTIC_WORD.finditer(code[number - 1])]
    print('Part 2: tactic-word occurrences', len(tactics))
    for number, word, line in tactics:
        print('  line %d: %s | %s' % (number, word, line))
    numerals = [(number, m.group(0), code[number - 1].strip())
                for number in range(1, len(code) + 1) for m in NUMERAL.finditer(code[number - 1])]
    print('Part 3: numerals in code', len(numerals))
    for number, value, line in numerals:
        print('  line %d: %s | %s' % (number, value, line))
