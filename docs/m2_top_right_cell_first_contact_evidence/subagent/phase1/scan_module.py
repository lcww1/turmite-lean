"""Text scan of the new Lean module (Phase 1, step 5). Text processing only: reads ONE named file, prints.

Usage: python3 -I scan_module.py ANNOTATIONS_JSON_OR_DASH

The token lists are those of lines 109-119 of
/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_slide_failure/check_outputs.py (copied, not imported).
"""
import hashlib
import json
import re
import sys

MODULE = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean'
TARGETS = {'topRight_cell_ne_first_contact'}

MODULE_TOKENS = re.compile(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b'
                           r'|#eval|#reduce|#compile|run_cmd|run_elab|run_meta|builtin_initialize|set_option')
DECLARATION_WORD = re.compile(
    r'\b(instance|attribute|notation|macro_rules|macro|syntax|elab_rules|elab|opaque|partial|initialize|export|def'
    r'|abbrev|structure|inductive|class|declare_syntax_cat|deriving|infixl|infixr|infix|prefix|postfix)\b')
THEOREM_WORD = re.compile(r'\btheorem\b')
THEOREM_HEAD = re.compile(r'[ \t]*(private[ \t]+)?theorem[ \t]+')
THEOREM_NAME = re.compile(r'[^ \t({\[:]*')
PRIVATE_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_']*")
TACTIC_WORD = re.compile(r'\b(decide|rfl|simp|simp_all|omega|norm_num|native_decide)\b')
STAGE_WORD = re.compile(r'\b(lapIter|visitCount|returnTime|walkFootprint|departureCount|historyParity)\b')
NUMERAL = re.compile(r'(?<![A-Za-z0-9_\'.])[0-9]+(?![A-Za-z0-9_])')


def strip(text):
    """Blank out /- -/ blocks (nested), -- line comments and "..." literals; keep line breaks."""
    out = []
    i, n, depth, in_str = 0, len(text), 0, False
    while i < n:
        c = text[i]
        if depth > 0:
            if text.startswith('/-', i):
                depth += 1
                out.append('  ')
                i += 2
                continue
            if text.startswith('-/', i):
                depth -= 1
                out.append('  ')
                i += 2
                continue
            out.append('\n' if c == '\n' else ' ')
            i += 1
            continue
        if in_str:
            if c == '\\' and i + 1 < n:
                out.append(' ' + ('\n' if text[i + 1] == '\n' else ' '))
                i += 2
                continue
            if c == '"':
                in_str = False
            out.append('\n' if c == '\n' else ' ')
            i += 1
            continue
        if text.startswith('/-', i):
            depth = 1
            out.append('  ')
            i += 2
            continue
        if text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i))
            i = j
            continue
        if c == '"':
            in_str = True
            out.append(' ')
            i += 1
            continue
        out.append(c)
        i += 1
    return ''.join(out)


def main():
    annotations = {}
    if len(sys.argv) > 1 and sys.argv[1] != '-':
        with open(sys.argv[1], encoding='utf-8') as fh:
            annotations = {int(k): v for k, v in json.load(fh).items()}
    raw = open(MODULE, 'rb').read()
    text = raw.decode('utf-8')
    lines = text.split('\n')
    print('module:', MODULE)
    print('bytes:', len(raw), ' lines (LF count):', raw.count(b'\n'), ' sha256:', hashlib.sha256(raw).hexdigest())
    print('ends with LF:', raw.endswith(b'\n'), ' CR present:', b'\r' in raw, ' tab present:', b'\t' in raw)
    fails = 0

    print('\n[1] module tokens anywhere (comments included):')
    hits = [(k + 1, m.group(0)) for k, ln in enumerate(lines) for m in MODULE_TOKENS.finditer(ln)]
    for h in hits:
        print('  HIT line %d: %s' % h)
    print('  hits:', len(hits))
    fails += len(hits)

    stripped = strip(text)
    slines = stripped.split('\n')
    if len(slines) != len(lines):
        print('STRIPPER LINE COUNT MISMATCH', len(slines), len(lines))
        fails += 1

    print('\n[2] declaration and command words outside comments and strings:')
    dh = [(k + 1, m.group(0)) for k, ln in enumerate(slines) for m in DECLARATION_WORD.finditer(ln)]
    for h in dh:
        print('  HIT line %d: %s' % h)
    print('  hits:', len(dh))
    fails += len(dh)

    print('\n[3] theorem heads outside comments and strings:')
    publics, privates = [], []
    for k, ln in enumerate(slines):
        occ = len(THEOREM_WORD.findall(ln))
        if occ == 0:
            continue
        m = THEOREM_HEAD.match(ln)
        if occ > 1 or not m:
            print('  BAD line %d: %r' % (k + 1, ln))
            fails += 1
            continue
        name = THEOREM_NAME.match(ln, m.end()).group(0)
        if m.group(1):
            ok = PRIVATE_NAME.fullmatch(name) is not None
            privates.append((k + 1, name))
        else:
            ok = name in TARGETS
            publics.append((k + 1, name))
        print('  line %d: %s %s %s' % (k + 1, 'private' if m.group(1) else 'public', name, 'ok' if ok else 'BAD'))
        if not ok:
            fails += 1
    print('  public theorems:', len(publics), ' private theorems:', len(privates))

    print('\n[4] "@[" outside comments and strings:', stripped.count('@['), '; anywhere:', text.count('@['))
    fails += text.count('@[')

    print('\n[5] decide / rfl / simp / simp_all / omega / norm_num / native_decide outside comments and strings:')
    occ = []
    for k, ln in enumerate(slines):
        for m in TACTIC_WORD.finditer(ln):
            occ.append((k + 1, m.group(0)))
    for (no, word) in occ:
        src = lines[no - 1].strip()
        stage = sorted(set(STAGE_WORD.findall(slines[no - 1])))
        nums = NUMERAL.findall(slines[no - 1])
        print('  line %d: %s' % (no, word))
        print('    source line: %s' % src)
        print('    stage words on the line: %s; numerals on the line: %s' % (stage or 'none', nums or 'none'))
        print('    goal (annotation): %s' % annotations.get(no, 'NOT ANNOTATED'))
    print('  occurrences:', len(occ))
    missing = [no for (no, _) in occ if no not in annotations]
    print('  occurrences without annotation:', len(missing))

    print('\n[6] lines longer than 120 characters:')
    long_lines = [(k + 1, len(ln)) for k, ln in enumerate(lines) if len(ln) > 120]
    for h in long_lines:
        print('  line %d: %d characters' % h)
    print('  long lines:', len(long_lines))

    print('\nRESULT:', 'PASS' if fails == 0 else 'FAIL (%d)' % fails)


main()
