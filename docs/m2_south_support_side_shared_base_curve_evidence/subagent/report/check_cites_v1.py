"""check_cites_v1.py — citation check of the report text (first version). Subagent scratch tool, Phase 4.

Usage: python3 -I check_cites_v1.py TEXT OUTPUT

Text processing only; it starts no process and writes OUTPUT (exclusive creation). A citation is a declaration name
in backticks followed by its file and line in backticks inside parentheses: `name` (`path.lean:n`). For each, the
file must be on the readable list (the 333 Lean files without the closed modules, or the two new modules) and its
line n must hold the last component of the name as a whole identifier; the line is printed. Every `path.lean:n` of
the text that is not part of such a citation is listed as uncaptured. Exit status 0 when every citation passes and
none is uncaptured, 1 otherwise.
"""
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
LEAN_LIST = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc_inputs_open/lean_files_no_replay.txt'
NEW = {'TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean',
       'TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean'}
CITE = re.compile(r"`([A-Za-z_][A-Za-z0-9_'.]*)`\s*\(\s*`([A-Za-z0-9_./-]+\.lean):(\d+)`\s*\)")
ANY = re.compile(r"`([A-Za-z0-9_./-]+\.lean):(\d+)`")


def main():
    if len(sys.argv) != 3:
        sys.exit('usage: check_cites_v1.py TEXT OUTPUT')
    text = open(sys.argv[1], encoding='utf-8').read()
    names = set(NEW)
    with open(LEAN_LIST, encoding='utf-8') as fh:
        names.update(ln.strip() for ln in fh if ln.strip())
    cache = {}
    out = []
    n_ok = n_fail = 0
    spans = []
    for m in CITE.finditer(text):
        name, rel, n = m.group(1), m.group(2), int(m.group(3))
        spans.append(m.span(2))
        line_no = text.count('\n', 0, m.start()) + 1
        if rel not in names:
            out.append('FAIL text line %d %s (%s:%d) -- file not on the readable list' % (line_no, name, rel, n))
            n_fail += 1
            continue
        if rel not in cache:
            with open(REPO + '/' + rel, encoding='utf-8') as fh:
                cache[rel] = fh.read().split('\n')
        lines = cache[rel]
        src = lines[n - 1] if 0 < n <= len(lines) else ''
        last = name.split('.')[-1]
        hit = re.search(r"(?<![A-Za-z0-9_'])" + re.escape(last) + r"(?![A-Za-z0-9_'])", src) is not None
        verdict = 'OK' if hit else 'FAIL'
        if hit:
            n_ok += 1
        else:
            n_fail += 1
        shown = src.strip()
        shown = shown if len(shown) <= 110 else shown[:107] + '...'
        out.append('%s text line %d %s (%s:%d) | %s' % (verdict, line_no, name, rel, n, shown))
    uncaptured = []
    for m in ANY.finditer(text):
        inner = (m.start() + 1, m.start() + 1 + len(m.group(1)))
        if inner not in spans:
            uncaptured.append('UNCAPTURED text line %d %s:%s' % (text.count('\n', 0, m.start()) + 1,
                                                                 m.group(1), m.group(2)))
    out.extend(uncaptured)
    out.append('citations %d, OK %d, FAIL %d, uncaptured path:line %d' % (n_ok + n_fail, n_ok, n_fail,
                                                                         len(uncaptured)))
    with open(sys.argv[2], 'x', encoding='utf-8') as fh:
        fh.write('\n'.join(out) + '\n')
    print(out[-1])
    sys.exit(0 if n_fail == 0 and not uncaptured else 1)


main()
