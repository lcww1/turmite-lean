"""build_text_3.py (subagent scratch, Phases 4 and 5, Task A): the text generator of the report's second version.
It is build_text_2.py with one addition, the placeholder {{ML:<path>:<line>|<text>}}, a quotation anchored at one
named line. Text processing only: it reads the template and the named source files, expands the placeholders by
copying text from those sources, wraps the prose lines (an inline code span is never broken, and a continuation line
never begins with a Markdown marker), writes the output file ONCE (exclusive creation) and prints its statistics. It
starts no process. Usage:
  python3 -I build_text_3.py TEMPLATE OUTPUT

Placeholders (each copied from a source, never typed):
  {{Q:<n>:<prefix>}}   the sentence of line n of the verbatim record that begins with <prefix> (up to the first ". "
                       after it, or the end of the line), as «sentence»[C:<n>]
  {{QX:<n>:<text>}}    <text>, which must occur in line n of the verbatim record, as «text»[C:<n>]
  {{QL:<n>}}           the whole of line n of the verbatim record, as «line»[C:<n>]
  {{M:<path>|<text>}}  <text>, which must occur (white space collapsed) in one line or in 2 or 3 consecutive lines of the
                       repository file <path>, as «text»[M2:<path>:<n>] or «text»[M2:<path>:<n>-<m>] (the first match)
  {{ML:<path>:<n>|<text>}} <text>, which must occur in line n of the repository file <path>, as «text»[M2:<path>:<n>]
  {{FILES_TABLE}} {{STATEMENTS}} {{ABBREV}} {{HELPERS_VC}} {{HELPERS_NL}} {{MAPPING}} {{INVENTORY_TABLE}} {{IMPORT_NL}}
  {{BQ_REPORT:<a>:<b>}} lines a to b of the earlier report as a block quotation
  {{BQ_RECORD:<n>}}    line n of the verbatim record without its first and last character, as a block quotation
Prose lines of the template are logical lines (one per paragraph or list item); they are wrapped at 118 characters,
list items with a two-space hanging indent."""
import hashlib
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
RECORD = REPO + '/docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md'
OLD_REPORT = REPO + '/docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_record/focused_all_gap_sharing'
VC = 'TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean'
NL = 'TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean'
SEVEN = [VC, NL, 'scripts/plateau_all_gap_sharing/KernelAudit.lean',
         'scripts/plateau_all_gap_sharing/TheoremStatements.lean', 'scripts/plateau_all_gap_sharing/check_outputs.py',
         'scripts/plateau_all_gap_sharing/expected_theorem_statements.txt',
         'scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh']
WIDTH = 118
COUNTS = {}
MARKER = re.compile(r'([-+*>#|=]+|\d+[.)])$')


def lines_of(path):
    with open(path, encoding='utf-8') as handle:
        return handle.read().split('\n')


RECORD_LINES = lines_of(RECORD)


def record_line(n):
    return RECORD_LINES[n - 1]


def collapse(text):
    return ' '.join(text.split())


def count(kind):
    COUNTS[kind] = COUNTS.get(kind, 0) + 1


def q_sentence(n, prefix):
    line = record_line(n)
    start = line.find(prefix)
    if start < 0:
        sys.exit(f'Q: prefix {prefix!r} not in record line {n}')
    if line.find(prefix, start + 1) >= 0:
        sys.exit(f'Q: prefix {prefix!r} occurs twice in record line {n}')
    end = line.find('. ', start + len(prefix))
    sentence = line[start:].rstrip() if end < 0 else line[start:end + 1]
    count('Q')
    return f'«{sentence}»[C:{n}]'


def qx(n, text):
    if text not in record_line(n):
        sys.exit(f'QX: {text!r} not in record line {n}')
    count('QX')
    return f'«{text}»[C:{n}]'


def ql(n):
    count('QL')
    return f'«{record_line(n).strip()}»[C:{n}]'


def m_quote(path, text):
    src = lines_of(REPO + '/' + path)
    want = collapse(text)
    for size in (1, 2, 3):
        for i in range(len(src) - size + 1):
            if want in collapse(' '.join(src[i:i + size])):
                count('M')
                where = f'{i + 1}' if size == 1 else f'{i + 1}-{i + size}'
                return f'«{text}»[M2:{path}:{where}]'
    sys.exit(f'M: {text!r} not found in {path}')


def ml_quote(path, n, text):
    src = lines_of(REPO + '/' + path)
    if not 0 < n <= len(src) or collapse(text) not in collapse(src[n - 1]):
        sys.exit(f'ML: {text!r} not in line {n} of {path}')
    count('ML')
    return f'«{text}»[M2:{path}:{n}]'


def expand_inline(line):
    def repl(match):
        body = match.group(1)
        if body.startswith('Q:'):
            _, n, prefix = body.split(':', 2)
            return q_sentence(int(n), prefix)
        if body.startswith('QX:'):
            _, n, text = body.split(':', 2)
            return qx(int(n), text)
        if body.startswith('QL:'):
            return ql(int(body[3:]))
        if body.startswith('ML:'):
            head, text = body[3:].split('|', 1)
            path, n = head.rsplit(':', 1)
            return ml_quote(path, int(n), text)
        if body.startswith('M:'):
            path, text = body[2:].split('|', 1)
            return m_quote(path, text)
        sys.exit(f'unknown inline placeholder {body!r}')
    return re.sub(r'\{\{((?:Q|QX|QL|M|ML):[^}]*)\}\}', repl, line)


def code_block(text_lines):
    return ['```'] + text_lines + ['```']


def helper_statements(path, names):
    src = lines_of(REPO + '/' + path)
    out = []
    for name in names:
        head = f'private theorem {name} '
        starts = [i for i, line in enumerate(src) if line.startswith(head)]
        if len(starts) != 1:
            sys.exit(f'helper {name}: {len(starts)} heads in {path}')
        i = starts[0]
        block = []
        while True:
            block.append(src[i])
            if src[i].rstrip().endswith(':= by'):
                break
            i += 1
        if out:
            out.append('')
        out.extend(block)
    count('HELPERS')
    return code_block(out)


def dec(field):
    parts = field.split('/')
    return '.'.join(bytes.fromhex(p[2:]).decode('utf-8') if p.startswith('s:') else p[2:] for p in parts[1:])


def inventory_table():
    table = lines_of(REC + '/plateau_all_gap_sharing_kernel_declarations.txt')
    stream = lines_of(REC + '/plateau_all_gap_sharing_kernel_identities.txt')
    transcript = lines_of(REC + '/plateau_all_gap_sharing_kernel_axiom_audit.txt')
    rows = ['| # | kind | module | name | dependencies |', '|---:|---|---|---|---|']
    for i, (row, rec) in enumerate(zip(table[1:-2], stream[1:-2])):
        g = row.split(' ')
        f = rec.split(' ')
        deps = [dec(x) for x in f[4:4 + int(f[3])]]
        text = transcript[i]
        name = text[1:text.index("'", 1)]
        if dec(f[2]) != name or dec(g[4]) != name or int(g[1]) != i:
            sys.exit(f'inventory row {i} inconsistent')
        module = dec(g[3]).split('.')[-1]
        rows.append(f'| {i} | {g[2]} | {module} | `{name}` | {", ".join(deps)} |')
    count('INVENTORY_TABLE')
    return rows


def files_table():
    rows = ['| file | lines | bytes | sha256 |', '|---|---:|---:|---|']
    for path in SEVEN:
        with open(REPO + '/' + path, 'rb') as handle:
            data = handle.read()
        rows.append(f'| `{path}` | {data.count(b"\n")} | {len(data):,} | `{hashlib.sha256(data).hexdigest()}` |')
    count('FILES_TABLE')
    return rows


def expand_block(line):
    stripped = line.strip()
    if stripped == '{{FILES_TABLE}}':
        return files_table()
    if stripped == '{{STATEMENTS}}':
        count('STATEMENTS')
        return code_block(lines_of(REC + '/plateau_all_gap_sharing_theorem_statements.txt')[:-1])
    if stripped == '{{ABBREV}}':
        count('ABBREV')
        return code_block(RECORD_LINES[23:28])
    if stripped == '{{MAPPING}}':
        count('MAPPING')
        return code_block(RECORD_LINES[57:63])
    if stripped == '{{IMPORT_NL}}':
        count('IMPORT_NL')
        return code_block(lines_of(REPO + '/' + NL)[0:1])
    if stripped == '{{HELPERS_VC}}':
        return helper_statements(VC, ['arcEntry_label_eq', 'changeMask_of_sides_ne', 'witness_of_visit'])
    if stripped == '{{HELPERS_NL}}':
        return helper_statements(NL, ['onCompanion_of_onGamma_next', 'component_cell_unvisited',
                                      'component_tile_agree', 'connection_transfer'])
    if stripped == '{{INVENTORY_TABLE}}':
        return inventory_table()
    match = re.fullmatch(r'\{\{BQ_REPORT:(\d+):(\d+)\}\}', stripped)
    if match:
        a, b = int(match.group(1)), int(match.group(2))
        count('BQ')
        return ['> ' + line for line in lines_of(OLD_REPORT)[a - 1:b]]
    match = re.fullmatch(r'\{\{BQ_RECORD:(\d+)\}\}', stripped)
    if match:
        text = record_line(int(match.group(1))).strip()
        count('BQ')
        return ['> ' + text[1:-1]]
    return None


def units(text):
    """Words of a prose line, a code span with spaces inside kept as one unit."""
    out, buf = [], None
    for word in text.split():
        if buf is None:
            if word.count('`') % 2 == 1:
                buf = word
            else:
                out.append(word)
        else:
            buf += ' ' + word
            if word.count('`') % 2 == 1:
                out.append(buf)
                buf = None
    if buf is not None:
        sys.exit(f'unclosed code span in: {text[:80]!r}')
    return out


def wrap_units(us, indent):
    lines, cur, curlen = [], [], 0
    for u in us:
        if not cur:
            cur, curlen = [u], (len(indent) if lines else 0) + len(u)
        elif curlen + 1 + len(u) <= WIDTH:
            cur.append(u)
            curlen += 1 + len(u)
        else:
            lines.append(cur)
            cur, curlen = [u], len(indent) + len(u)
    if cur:
        lines.append(cur)
    return lines


def wrap(text, indent):
    us = units(text)
    for _ in range(100):
        lines = wrap_units(us, indent)
        bad = next((i for i in range(1, len(lines)) if MARKER.match(lines[i][0])), None)
        if bad is None:
            return [(indent if k else '') + ' '.join(line) for k, line in enumerate(lines)]
        idx = sum(len(line) for line in lines[:bad])
        us = us[:idx - 1] + [us[idx - 1] + ' ' + us[idx]] + us[idx + 1:]
    sys.exit('wrap: marker fix did not converge')


def main(template, output):
    out = []
    in_code = False
    for line in lines_of(template):
        if line.startswith('```'):
            in_code = not in_code
            out.append(line)
            continue
        if in_code:
            out.append(line)
            continue
        block = expand_block(line)
        if block is not None:
            out.extend(block)
            continue
        line = expand_inline(line)
        if not line.strip() or line.startswith('#') or line.startswith('|') or line.startswith('>'):
            out.append(line)
        elif line.startswith('- '):
            out.extend(wrap(line, '  '))
        else:
            out.extend(wrap(line, ''))
    if '{{' in '\n'.join(out):
        sys.exit('an unexpanded placeholder remains')
    text = '\n'.join(out).rstrip('\n') + '\n'
    data = text.encode('utf-8')
    with open(output, 'xb') as handle:
        handle.write(data)
    words, ten, longest, in_code, too_long, section = 0, 0, (0, 0), False, [], None
    for number, line in enumerate(text.split('\n'), 1):
        if line.startswith('```'):
            in_code = not in_code
            continue
        if in_code or line.startswith('|') or line.startswith('>'):
            continue
        if line.startswith('## '):
            section = line
        n = len(line.split())
        words += n
        if section is not None:
            ten += n
        if len(line) > longest[0]:
            longest = (len(line), number)
        if len(line) > WIDTH:
            too_long.append(number)
    print(f'written {output}: {len(data)} bytes, {text.count(chr(10))} lines, sha256 {hashlib.sha256(data).hexdigest()}')
    print(f'placeholders expanded: {dict(sorted(COUNTS.items()))}')
    print(f'prose words (outside code blocks, tables and block quotations): {words} in all, title and preface '
          f'included; {ten} in the ten sections (from the heading of section 1 on, headings included)')
    print(f'longest prose line: {longest[0]} characters (line {longest[1]}); lines over {WIDTH}: {too_long}')


main(sys.argv[1], sys.argv[2])
