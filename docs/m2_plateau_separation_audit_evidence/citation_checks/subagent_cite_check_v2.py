# cite_check_v2.py -- as cite_check_v1.py, but a bare tag whose line reference is not a number (a tag
# definition such as [R:n] or [M2:p:n]) is listed as a definition and not resolved.
# Usage: python3 -I cite_check_v2.py DRAFT REPORT_FOR_R_TAGS OUTFILE
#   [R:n]          line n of REPORT_FOR_R_TAGS (repository-relative path, or '-' if the draft has no R tags)
#   [CS:n]         line n of docs/m2_plateau_separation_audit_instruction_verbatim.md
#   [RJ:n]         line n of the orchestrator's byte copy of the review's RESULT.json (OPEN folder)
#   [M2:path:n]    line n of path in the repository working tree (never a closed Replay module)
# A quotation is “text” or `text` immediately followed (optional spaces) by one tag.
# PASS when text is an exact substring of the stated line. Reads only the named files; writes only OUTFILE.
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean/'
A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/psa/'
OPEN = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/psa_inputs_open/'
CS_FILE = 'docs/m2_plateau_separation_audit_instruction_verbatim.md'
RJ_FILE = OPEN + 'codex_review_RESULT.json'

draft, rfile, outfile = sys.argv[1], sys.argv[2], sys.argv[3]
if not outfile.startswith(A) or os.path.exists(outfile):
    sys.exit('refusing: output outside A or already present')

cache = {}


def lines_of(absolute):
    if 'Replay' in absolute:
        raise SystemExit('refusing: closed-module path')
    if absolute not in cache:
        with open(absolute, encoding='utf-8') as fh:
            cache[absolute] = fh.read().split('\n')
    return cache[absolute]


def resolve(kind, ref):
    """Return (absolute path, line number) or (None, None) when the reference is not numeric."""
    if kind == 'M2':
        path, _, n = ref.rpartition(':')
        absolute = REPO + path
    elif kind == 'R':
        if rfile == '-':
            return None, None
        absolute, n = REPO + rfile, ref
    elif kind == 'CS':
        absolute, n = REPO + CS_FILE, ref
    else:
        absolute, n = RJ_FILE, ref
    if not n.isdigit():
        return None, None
    return absolute, int(n)


text = open(draft, encoding='utf-8').read()
quote_pat = re.compile(r'(“([^”]*)”|`([^`]*)`)[ \t]*\[(R|CS|RJ|M2):([^\]]+)\]')
tag_pat = re.compile(r'\[(R|CS|RJ|M2):([^\]]+)\]')
results = []
quoted_starts = set()
for m in quote_pat.finditer(text):
    q = m.group(2) if m.group(2) is not None else m.group(3)
    kind, ref = m.group(4), m.group(5)
    quoted_starts.add(m.start(4) - 1)
    absolute, n = resolve(kind, ref)
    if absolute is None:
        results.append(('FAIL', kind, ref, 'unresolvable reference', q))
        continue
    try:
        ls = lines_of(absolute)
    except FileNotFoundError:
        results.append(('FAIL', kind, ref, 'file missing', q))
        continue
    if n < 1 or n > len(ls):
        results.append(('FAIL', kind, ref, 'line out of range', q))
    elif q in ls[n - 1]:
        results.append(('PASS', kind, ref, '', q))
    else:
        results.append(('FAIL', kind, ref, 'not on line', q))
bare = []
for m in tag_pat.finditer(text):
    if m.start() in quoted_starts:
        continue
    kind, ref = m.group(1), m.group(2)
    absolute, n = resolve(kind, ref)
    if absolute is None:
        bare.append((kind, ref, 'definition (not resolved)'))
        continue
    try:
        ls = lines_of(absolute)
        bare.append((kind, ref, 'line exists' if 1 <= n <= len(ls) else 'LINE MISSING'))
    except FileNotFoundError:
        bare.append((kind, ref, 'FILE MISSING'))
npass = sum(1 for r in results if r[0] == 'PASS')
nfail = len(results) - npass
with open(outfile, 'w', encoding='utf-8') as out:
    out.write('draft=%s R-file=%s\n' % (draft, rfile))
    out.write('quotations=%d PASS=%d FAIL=%d bare_tags=%d\n' % (len(results), npass, nfail, len(bare)))
    for r in results:
        out.write('%s [%s:%s] %s | %s\n' % (r[0], r[1], r[2], r[3], r[4][:160]))
    for b in bare:
        out.write('BARE [%s:%s] %s\n' % b)
print('quotations=%d PASS=%d FAIL=%d bare_tags=%d' % (len(results), npass, nfail, len(bare)))
for r in results:
    if r[0] != 'PASS':
        print('%s [%s:%s] %s | %s' % (r[0], r[1], r[2], r[3], r[4][:160]))
for b in bare:
    print('BARE [%s:%s] %s' % b)
