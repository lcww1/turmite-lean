"""check_quotes_v1.py — quotation check of the report text (first version). Subagent scratch tool, Phase 4.

Usage: python3 -I check_quotes_v1.py TEXT OUTPUT

Text processing only; it starts no process and writes OUTPUT (exclusive creation). Every tagged quotation of TEXT,
`«text»[C:n]`, `«text»[C:n-m]`, `«text»[M2:path:n]` or `«text»[M2:path:n-m]`, is checked: the text between the
guillemets, white space collapsed, must occur in the named line or lines of the named file, joined by single spaces
and white space collapsed. [C:...] names lines of the verbatim record, and only its lines 12 to 73 (the commission)
are accepted. [M2:...] names a repository file, opened only if it is on the list of readable files below (Lean files
only from the list of 333 files without the closed modules, or the two new modules). A guillemet outside a matched
tag is reported. Exit status 0 when every check passes, 1 otherwise.
"""
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
RECORD_REL = 'docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md'
LEAN_LIST = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc_inputs_open/lean_files_no_replay.txt'
EXTRA = {
    RECORD_REL,
    'TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean',
    'TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean',
    'docs/m2_rho_ge_four_reachability_anchor_audit.md',
    'docs/m2_lower_row_separation_equality_case_report.md',
    'scripts/plateau_south_support_side/verify_plateau_south_support_side.sh',
    'scripts/plateau_south_support_side/check_outputs.py',
}
TAG = re.compile(r'«(.*?)»\[(C|M2):([^\]]+)\]', re.S)


def collapse(s):
    return re.sub(r'\s+', ' ', s).strip()


def allowed():
    names = set(EXTRA)
    with open(LEAN_LIST, encoding='utf-8') as fh:
        for ln in fh:
            ln = ln.strip()
            if ln:
                names.add(ln)
    return names


def lines_of(rel, cache):
    if rel not in cache:
        with open(REPO + '/' + rel, encoding='utf-8') as fh:
            cache[rel] = fh.read().split('\n')
    return cache[rel]


def span(ref):
    m = re.fullmatch(r'(\d+)(?:-(\d+))?', ref)
    if not m:
        return None
    a = int(m.group(1))
    b = int(m.group(2)) if m.group(2) else a
    return (a, b) if a <= b else None


def main():
    if len(sys.argv) != 3:
        sys.exit('usage: check_quotes_v1.py TEXT OUTPUT')
    text = open(sys.argv[1], encoding='utf-8').read()
    ok_names = allowed()
    cache = {}
    out = []
    n_ok = n_fail = 0
    matches = list(TAG.finditer(text))
    for m in matches:
        quote = collapse(m.group(1))
        kind, ref = m.group(2), m.group(3)
        line_no = text.count('\n', 0, m.start()) + 1
        verdict, why = 'FAIL', ''
        if kind == 'C':
            sp = span(ref)
            if sp is None or sp[0] < 12 or sp[1] > 73:
                why = 'bad commission line reference'
            else:
                lines = lines_of(RECORD_REL, cache)
                target = collapse(' '.join(lines[sp[0] - 1:sp[1]]))
                verdict = 'OK' if quote in target else 'FAIL'
                why = '' if verdict == 'OK' else 'not found in the named record lines'
        else:
            if ':' not in ref:
                why = 'no line number'
            else:
                rel, lr = ref.rsplit(':', 1)
                sp = span(lr)
                if rel not in ok_names:
                    why = 'file not on the readable list'
                elif sp is None:
                    why = 'bad line reference'
                else:
                    lines = lines_of(rel, cache)
                    target = collapse(' '.join(lines[sp[0] - 1:sp[1]]))
                    verdict = 'OK' if quote in target else 'FAIL'
                    why = '' if verdict == 'OK' else 'not found in the named lines'
        if verdict == 'OK':
            n_ok += 1
        else:
            n_fail += 1
        shown = quote if len(quote) <= 90 else quote[:87] + '...'
        out.append('%s text line %d [%s:%s] «%s»%s' % (verdict, line_no, kind, ref, shown,
                                                      (' -- ' + why) if why else ''))
    stray_open = text.count('«') - len(matches)
    stray_close = text.count('»') - len(matches)
    out.append('tags %d, OK %d, FAIL %d; guillemets outside a matched tag: « %d, » %d'
               % (len(matches), n_ok, n_fail, stray_open, stray_close))
    with open(sys.argv[2], 'x', encoding='utf-8') as fh:
        fh.write('\n'.join(out) + '\n')
    print(out[-1])
    sys.exit(0 if n_fail == 0 and stray_open == 0 and stray_close == 0 else 1)


main()
