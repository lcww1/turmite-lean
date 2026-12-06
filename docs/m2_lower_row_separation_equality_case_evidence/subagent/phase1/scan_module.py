"""Source scan of the new module (Phase 1, step 5). Text processing only: python3 -I, starts no process.

It reads the module and writes scan.txt (refusing to overwrite). Checks, with the token lists of
scripts/plateau_top_right_cell/check_outputs.py (lines 108 to 120, copied below):
 1. anywhere in the text, comments included: the whole words sorry, admit, axiom, native_decide, unsafe,
    implemented_by and the substrings #eval, #reduce, #compile, run_cmd, run_elab, run_meta, builtin_initialize,
    set_option;
 2. in the code (block comments, nested ones included, line comments and string literals blanked, line breaks kept):
    the two characters @[, every declaration word of the checker's list (whole words), and the theorem lines: the
    word theorem at the start of a line after optional white space and at most `private`, followed on that line by
    white space and a name; a private name must match [A-Za-z][A-Za-z0-9_']*, a non-private name must be one of the
    two target names; at most one theorem per line;
 3. in the code: every occurrence of the tactic words decide, rfl, simp, simp_all, omega, norm_num, rw, rewrite,
    with its line, the line text, and whether that line mentions lapIter, visitCount, returnTime, walkFootprint,
    tiling or historyParity, and which numerals it holds;
 4. in the code: every numeral literal, with its line.
"""

import hashlib
import re
import sys

MODULE = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean'
OUT = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs/scan.txt'
TARGETS = ('topRight_cell_not_connected_lower_support', 'singlePass_support_side')

MODULE_TOKENS = re.compile(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b'
                           r'|#eval|#reduce|#compile|run_cmd|run_elab|run_meta|builtin_initialize|set_option')
DECLARATION_WORD = re.compile(
    r'\b(instance|attribute|notation|macro_rules|macro|syntax|elab_rules|elab|opaque|partial|initialize|export|def'
    r'|abbrev|structure|inductive|class|declare_syntax_cat|deriving|infixl|infixr|infix|prefix|postfix)\b')
THEOREM_WORD = re.compile(r'\btheorem\b')
THEOREM_HEAD = re.compile(r'[ \t]*(private[ \t]+)?theorem[ \t]+')
THEOREM_NAME = re.compile(r'[^ \t({\[:]*')
PRIVATE_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_']*")
TACTIC_WORD = re.compile(r'\b(decide|rfl|simp|simp_all|omega|norm_num|rw|rewrite)\b')
STAGE_WORD = re.compile(r'\b(lapIter|visitCount|returnTime|walkFootprint|tiling|historyParity)\b')
NUMERAL = re.compile(r'(?<![A-Za-z0-9_.\'])[0-9]+(?![A-Za-z0-9_\'])')


def strip(text):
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


def line_of(text, pos):
    return text.count('\n', 0, pos) + 1


def main():
    raw = open(MODULE, 'rb').read()
    text = raw.decode('utf-8')
    code = strip(text)
    assert len(code) == len(text) and code.count('\n') == text.count('\n')
    rep = []
    rep.append('scan of ' + MODULE)
    rep.append('sha256 ' + hashlib.sha256(raw).hexdigest() + ', ' + str(len(raw)) + ' bytes, '
               + str(text.count('\n')) + ' lines')
    failures = 0

    hits = [(line_of(text, m.start()), m.group(0)) for m in MODULE_TOKENS.finditer(text)]
    rep.append('1. forbidden tokens anywhere (comments included): ' + str(len(hits)) + ' hits')
    for ln, tok in hits:
        rep.append('   line %d: %s' % (ln, tok))
    failures += len(hits)

    at = [line_of(code, m.start()) for m in re.finditer(re.escape('@['), code)]
    rep.append('2a. "@[" in the code: ' + str(len(at)) + ' hits' + ('' if not at else ' at lines ' + repr(at)))
    failures += len(at)
    decl = [(line_of(code, m.start()), m.group(0)) for m in DECLARATION_WORD.finditer(code)]
    rep.append('2b. declaration words of the checker list in the code: ' + str(len(decl)) + ' hits')
    for ln, tok in decl:
        rep.append('   line %d: %s' % (ln, tok))
    failures += len(decl)

    code_lines = code.split('\n')
    theorems = []
    for idx, cl in enumerate(code_lines):
        count = len(THEOREM_WORD.findall(cl))
        if count == 0:
            continue
        ok = True
        why = ''
        m = THEOREM_HEAD.match(cl)
        if count != 1:
            ok, why = False, 'more than one theorem on the line'
        elif m is None:
            ok, why = False, 'theorem not at the start of the line (after at most private)'
        else:
            name = THEOREM_NAME.match(cl, m.end()).group(0)
            private = m.group(1) is not None
            if private:
                if PRIVATE_NAME.fullmatch(name) is None:
                    ok, why = False, 'private name not of the form [A-Za-z][A-Za-z0-9_\']*'
            elif name not in TARGETS:
                ok, why = False, 'public theorem that is not a target'
            theorems.append((idx + 1, 'private' if private else 'public', name))
        if not ok:
            failures += 1
            rep.append('   FAIL line %d: %s' % (idx + 1, why))
    rep.append('2c. theorem lines in the code: ' + str(len(theorems)))
    for ln, kind, name in theorems:
        rep.append('   line %d: %s theorem %s' % (ln, kind, name))
    public = sorted(name for _, kind, name in theorems if kind == 'public')
    rep.append('   public theorems: ' + repr(public) + '; the two targets exactly: '
               + ('yes' if public == sorted(TARGETS) else 'NO'))
    if public != sorted(TARGETS):
        failures += 1

    tac = [(line_of(code, m.start()), m.group(0)) for m in TACTIC_WORD.finditer(code)]
    rep.append('3. tactic words decide, rfl, simp, simp_all, omega, norm_num, rw, rewrite in the code: '
               + str(len(tac)) + ' occurrences')
    for ln, tok in tac:
        cl = code_lines[ln - 1]
        stages = sorted(set(STAGE_WORD.findall(cl)))
        nums = NUMERAL.findall(cl)
        rep.append('   line %d: %s | line text: %s | stage words on the line: %s | numerals on the line: %s'
                   % (ln, tok, cl.strip(), stages if stages else 'none', nums if nums else 'none'))

    nums = []
    for idx, cl in enumerate(code_lines):
        found = NUMERAL.findall(cl)
        if found:
            nums.append((idx + 1, found, cl.strip()))
    rep.append('4. numeral literals in the code: ' + str(sum(len(f) for _, f, _ in nums)) + ' on '
               + str(len(nums)) + ' lines')
    for ln, found, cl in nums:
        rep.append('   line %d: %s | %s' % (ln, ' '.join(found), cl))

    rep.append('RESULT: ' + ('PASS (no forbidden token, no attribute, no declaration word, theorem lines as required)'
                             if failures == 0 else 'FAIL (' + str(failures) + ' problems)'))
    with open(OUT, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(rep) + '\n')
    print('\n'.join(rep))
    return 0 if failures == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
