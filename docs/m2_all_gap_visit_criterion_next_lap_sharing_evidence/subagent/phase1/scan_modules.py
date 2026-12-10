"""Source scan of the two new modules (subagent scratch, Phase 1, step 7). Text processing only: it reads the files
named on the command line, prints, writes nothing and starts no process. Usage:
  python3 -I scan_modules.py MODULE_FILE [MODULE_FILE ...]

Written by the subagent from the header (lines 8 to 34) and the token lists (lines 114 to 126) of
/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_first_contact_visit_count/check_outputs.py, not from its code:
 T1 the module tokens anywhere in the text, comments included;
 T2 after blanking comments (nested block comments, line comments) and string literals, line breaks kept:
    (i) the declaration and command words as whole words, (ii) the shape of every `theorem` (start of a line, at most
    `private`, then a name; private names [A-Za-z][A-Za-z0-9_']*, public names one of the two targets; one per line),
    (iii) no `@[`;
 T3 every whole-word decide, rfl, simp, simp_all, simpa, omega, norm_num, native_decide in the code, with its line;
 T4 every code line that names lapIter, visitCount, returnTime, walkFootprint, tiling, historyParity, countersIter,
    crossingCounter or counters together with a decimal digit, with its line (for the reading of numerals);
 T5 character literals: none expected (the stripper does not recognise them).
"""
import hashlib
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
TARGETS = ('topRight_cell_shares_iff_visit', 'topRight_cell_shares_of_onGamma_succ')
TACTIC = re.compile(r'\b(decide|rfl|simp|simp_all|simpa|omega|norm_num|native_decide)\b')
STAGE = re.compile(r'\b(lapIter|visitCount|returnTime|walkFootprint|tiling|historyParity|countersIter|crossingCounter'
                   r'|counters)\b')
DIGIT = re.compile(r'[0-9]')
CHAR_LITERAL = re.compile(r"'(?:\\.|[^\\'])'")


def strip(text):
    """Blank out block comments (nested), line comments and string literals; keep line breaks."""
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
            while i < n and text[i] != '\n':
                out.append(' ')
                i += 1
        elif text[i] == '"':
            out.append(' ')
            i += 1
            while i < n and text[i] != '"':
                if text[i] == '\\' and i + 1 < n:
                    out.append('  ' if text[i + 1] != '\n' else ' \n')
                    i += 2
                    continue
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
            if i < n:
                out.append(' ')
                i += 1
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def scan(path):
    with open(path, 'rb') as f:
        raw = f.read()
    text = raw.decode('utf-8')
    lines = text.split('\n')
    print(f'== {path}')
    print(f'   bytes {len(raw)}, lines {text.count(chr(10))}, sha256 {hashlib.sha256(raw).hexdigest()}')
    problems = 0
    t1 = [(k + 1, m.group(0)) for k, line in enumerate(lines) for m in MODULE_TOKENS.finditer(line)]
    print(f'   T1 module tokens anywhere: {len(t1)} hit(s)' + ''.join(f'\n      line {a}: {b}' for a, b in t1))
    problems += len(t1)
    code = strip(text)
    code_lines = code.split('\n')
    if len(code_lines) != len(lines):
        print('   STRIPPER ERROR: line count changed')
        problems += 1
    t2i = [(k + 1, m.group(0)) for k, line in enumerate(code_lines) for m in DECLARATION_WORD.finditer(line)]
    print(f'   T2(i) declaration and command words in code: {len(t2i)} hit(s)'
          + ''.join(f'\n      line {a}: {b}' for a, b in t2i))
    problems += len(t2i)
    theorems = []
    for k, line in enumerate(code_lines):
        hits = THEOREM_WORD.findall(line)
        if not hits:
            continue
        if len(hits) > 1:
            print(f'      line {k + 1}: more than one theorem word')
            problems += 1
            continue
        m = THEOREM_HEAD.match(line)
        if not m:
            print(f'      line {k + 1}: theorem not at the start of a line')
            problems += 1
            continue
        name = THEOREM_NAME.match(line, m.end()).group(0)
        private = m.group(1) is not None
        ok = (PRIVATE_NAME.fullmatch(name) is not None) if private else (name in TARGETS)
        theorems.append((k + 1, 'private' if private else 'public', name, ok))
        if not ok:
            problems += 1
    print(f'   T2(ii) theorems: {len(theorems)}'
          + ''.join(f'\n      line {a}: {b} {c} {"ok" if d else "BAD SHAPE"}' for a, b, c, d in theorems))
    t2iii = [k + 1 for k, line in enumerate(code_lines) if '@[' in line]
    print(f'   T2(iii) @[ in code: {len(t2iii)} hit(s) {t2iii}')
    problems += len(t2iii)
    t3 = [(k + 1, m.group(0), lines[k].strip()) for k, line in enumerate(code_lines) for m in TACTIC.finditer(line)]
    print(f'   T3 decide/rfl/simp/omega/norm_num words in code: {len(t3)}'
          + ''.join(f'\n      line {a}: {b} | {c}' for a, b, c in t3))
    t4 = [(k + 1, lines[k].strip()) for k, line in enumerate(code_lines)
          if STAGE.search(line) and DIGIT.search(line)]
    print(f'   T4 code lines naming a stage function together with a digit: {len(t4)}'
          + ''.join(f'\n      line {a}: {b}' for a, b in t4))
    t5 = [(k + 1, m.group(0)) for k, line in enumerate(code_lines) for m in CHAR_LITERAL.finditer(line)]
    print(f'   T5 character literals in code: {len(t5)}' + ''.join(f'\n      line {a}: {b}' for a, b in t5))
    publics = [c for (_, b, c, _) in theorems if b == 'public']
    print(f'   public theorems: {publics}')
    print(f'   T1 + T2 problems: {problems}')
    return problems


def main():
    total = 0
    for path in sys.argv[1:]:
        total += scan(path)
    print(f'TOTAL T1 + T2 problems over {len(sys.argv) - 1} module(s): {total}')


main()
