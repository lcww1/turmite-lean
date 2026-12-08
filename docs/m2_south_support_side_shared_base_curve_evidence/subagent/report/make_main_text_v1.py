"""make_main_text_v1.py — build the report text (first version) from a template. Subagent scratch tool, Phase 4.

Usage: python3 -I make_main_text_v1.py TEMPLATE OUTPUT

Text processing only: it reads files and writes OUTPUT (exclusive creation; it refuses an existing path). It starts
no process. The blocks marked "by script" in the text are made here:
  @@SNAPSHOT_TABLE@@     lines, bytes and sha256 of the seven new source files (each digest also compared with the
                         frozen digest; a difference stops the script);
  @@STATEMENTS_BLOCK@@   the run of record's captured signatures, verbatim;
  @@ABBREV_BLOCK@@       lines 22 to 27 of the verbatim record;
  @@DRIVERS_BLOCK@@      lines 62 to 67 of the verbatim record;
  @@HELPERS_A_BLOCK@@    the doc line and statement of ten helpers of SouthSide.lean (from the doc line, with a
                         preceding `open Classical in`, through the line ending in `:=` or `:= by`);
  @@HELPERS_B_BLOCK@@    the same for three helpers of SharedBaseCurve.lean;
  @@INVENTORY_TABLE@@    the 39 rows of the run of record's declarations table, decoded, with the names and the
                         dependency lists of the transcript (cross-checked against the table and the stream).
Prose lines of the template (one paragraph or list item per line) are wrapped to at most 118 characters, a code span
of at most 100 characters never being broken; a continuation line that would start a Markdown construct is avoided by
a narrower wrap. Code blocks, tables, headings
and block quotations are copied unchanged. It prints the prose word count (outside code blocks, tables and block quotations), the longest such
line, the line count and the sha256 of OUTPUT.
"""
import hashlib
import re
import sys
import textwrap

REPO = '/Users/liamwelsh/Claude/turmite-lean'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc_record/focused_south_support_side'
RECORD = REPO + '/docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md'
SS = REPO + '/TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean'
SB = REPO + '/TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean'
NS = 'TurmiteLean.Highways.PlateauSouthSupportSide'
WIDTH = 118

FROZEN = [
    ('TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean',
     '5e921324ef222e50ef35f939b6cf30b7e49bdcc69edd2f2dc2b91e071907319f'),
    ('TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean',
     'f8cfb56fc9375919c5c6d44d624fe1e7015860f03d6ad7f0a9999e9f09f56d22'),
    ('scripts/plateau_south_support_side/KernelAudit.lean',
     'ee7ec4300003549d9a21890f475bf059f4cfa2f0e66a39bb2a99bf3087311c57'),
    ('scripts/plateau_south_support_side/TheoremStatements.lean',
     'a8a0f08c65e525c968ff9e21cdf6be2910985cf16d04d025e300d34d538df102'),
    ('scripts/plateau_south_support_side/check_outputs.py',
     '0b706f60bf09e5311b52e65c4f5e081ebebe9a3c79eddd00cd13ffdbef603be8'),
    ('scripts/plateau_south_support_side/expected_theorem_statements.txt',
     '4a23f8e2417d5f19ef65ff1aa199255ae8e1dff190e131f4647b4bcbbfbc9f6c'),
    ('scripts/plateau_south_support_side/verify_plateau_south_support_side.sh',
     '122bc89a3cc581d94e61c949c3574842770c5aad8d814b2e9804e8b4616307e3'),
]
HELPERS_A = [('north_neighbour_absent', 151), ('east_neighbour_absent', 159), ('blank_return_cells_eq', 167),
             ('closing_move_end_mem', 174), ('move_endpoints_mem', 184), ('no_move_crosses', 201),
             ('countP_range_add_of_false', 227), ('counters_eq_of_no_crossing', 245),
             ('labelDifference_zero_of_counters_eq', 265), ('labelDifference_zero_of_absent', 280)]
HELPERS_B = [('component_cell_unvisited', 166), ('component_tile_agree', 182), ('connection_transfer', 200)]

HAZARD = re.compile(r'^(?:[-*+>](?:\s|$)|#|\||\d+[.)](?:\s|$)|=+\s*$|```|~~~)')


def fail(msg):
    sys.stderr.write('make_main_text_v1: ' + msg + '\n')
    sys.exit(1)


def text_lines(path):
    data = open(path, 'rb').read().decode('utf-8')
    if not data.endswith('\n'):
        fail('no final line break: ' + path)
    return data[:-1].split('\n')


def fence(lines):
    for ln in lines:
        if ln.startswith('```'):
            fail('a fence line inside a block')
    return ['```'] + lines + ['```']


def snapshot_table():
    out = ['| file | lines | bytes | sha256 |', '|---|---:|---:|---|']
    for rel, want in FROZEN:
        data = open(REPO + '/' + rel, 'rb').read()
        sha = hashlib.sha256(data).hexdigest()
        if sha != want:
            fail('digest differs from the frozen digest: ' + rel)
        out.append('| `%s` | %d | %d | `%s` |' % (rel, data.count(b'\n'), len(data), sha))
    return out


def record_lines(a, b):
    lines = text_lines(RECORD)
    if len(lines) != 73:
        fail('the record does not have 73 lines')
    return lines[a - 1:b]


def helpers_block(path, helpers):
    lines = text_lines(path)
    out = []
    for name, head in helpers:
        h = head - 1
        if ('private theorem ' + name + ' ') not in lines[h] and not lines[h].rstrip().endswith(
                'private theorem ' + name):
            fail('head line %d does not declare %s' % (head, name))
        start = h - 1
        if not lines[start].lstrip().startswith('/--'):
            fail('no doc line before %s' % name)
        if start >= 1 and lines[start - 1].strip() == 'open Classical in':
            start -= 1
        end = h
        while not (lines[end].rstrip().endswith(':= by') or lines[end].rstrip().endswith(':=')):
            end += 1
            if end - h > 20:
                fail('no end of the statement of %s' % name)
        if out:
            out.append('')
        out.extend(lines[start:end + 1])
        print('helper %s: lines %d-%d' % (name, start + 1, end + 1))
    return fence(out)


def decode_name(field):
    parts = field.split('/')
    k = int(parts[0])
    comps = parts[1:]
    if len(comps) != k:
        fail('bad name field: ' + field)
    out = []
    for c in comps:
        if c.startswith('s:'):
            out.append(bytes.fromhex(c[2:]).decode('utf-8'))
        elif c.startswith('n:'):
            out.append(str(int(c[2:])))
        else:
            fail('bad component: ' + c)
    return '.'.join(out)


def inventory_table():
    table = text_lines(REC + '/plateau_south_support_side_kernel_declarations.txt')
    trans = text_lines(REC + '/plateau_south_support_side_kernel_axiom_audit.txt')
    stream = text_lines(REC + '/plateau_south_support_side_kernel_identities.txt')
    if table[0] != 'turmite-lean-kernel-declarations 1 plateau_south_support_side 39' or table[-1] != 'end 39':
        fail('table header or trailer')
    if stream[0] != 'turmite-lean-kernel-identities 1 plateau_south_support_side 39' or stream[-1] != 'end 39 105 7373':
        fail('stream header or trailer')
    rows = table[1:-1]
    recs = stream[1:-1]
    if not (len(rows) == len(trans) == len(recs) == 39):
        fail('row counts')
    out = ['| # | kind | module | name | dependencies |', '|---:|---|---|---|---|']
    counts = {}
    for i in range(39):
        f = rows[i].split(' ')
        if len(f) != 5 or f[0] != 'I' or f[1] != str(i):
            fail('table row %d' % i)
        kind = f[2]
        module = decode_name(f[3])
        name = decode_name(f[4])
        if not module.startswith(NS + '.'):
            fail('module outside the namespace: ' + module)
        short_module = module[len(NS) + 1:]
        m = re.fullmatch(r"'(.*)' depends on axioms: \[(.*)\]", trans[i])
        if not m:
            fail('transcript line %d' % (i + 1))
        if m.group(1) != name:
            fail('transcript name differs from the table at row %d' % i)
        deps = [d.strip() for d in m.group(2).split(',')]
        g = recs[i].split(' ')
        if g[0] != 'D' or g[1] != str(i) or decode_name(g[2]) != name:
            fail('stream record %d' % i)
        d = int(g[3])
        if [decode_name(x) for x in g[4:4 + d]] != deps:
            fail('stream dependencies differ from the transcript at record %d' % i)
        out.append('| %d | %s | %s | `%s` | %s |' % (i, kind, short_module, name, ', '.join(deps)))
        priv = name.startswith('_private.')
        aux = '._proof_' in name
        key = (short_module, 'aux' if aux else ('private' if priv else 'public'), ', '.join(deps))
        counts[key] = counts.get(key, 0) + 1
    for k in sorted(counts):
        print('inventory', k, counts[k])
    return out


def wrap(text, first, nxt):
    if ' ' in text:
        fail('a no-break space in the template')
    # a code span of at most 100 characters is kept on one line: its spaces become no-break spaces while wrapping
    prot = re.sub(r'`[^`]+`', lambda m: m.group(0).replace(' ', ' ') if len(m.group(0)) <= 100 else m.group(0),
                  text)
    for width in range(WIDTH, 90, -1):
        w = textwrap.TextWrapper(width=width, initial_indent=first, subsequent_indent=nxt,
                                 break_long_words=False, break_on_hyphens=False)
        res = [x.replace(' ', ' ') for x in w.wrap(prot)]
        if all(len(x) <= WIDTH for x in res) and not any(HAZARD.match(x[len(nxt):]) for x in res[1:]):
            if width != WIDTH:
                print('narrower wrap (%d) for: %s' % (width, text[:70]))
            return res
    fail('cannot wrap: ' + text[:70])


def main():
    if len(sys.argv) != 3:
        fail('usage: make_main_text_v1.py TEMPLATE OUTPUT')
    template = text_lines(sys.argv[1])
    blocks = {
        '@@SNAPSHOT_TABLE@@': snapshot_table(),
        '@@STATEMENTS_BLOCK@@': fence(text_lines(REC + '/plateau_south_support_side_theorem_statements.txt')),
        '@@ABBREV_BLOCK@@': fence(record_lines(22, 27)),
        '@@DRIVERS_BLOCK@@': fence(record_lines(62, 67)),
        '@@HELPERS_A_BLOCK@@': helpers_block(SS, HELPERS_A),
        '@@HELPERS_B_BLOCK@@': helpers_block(SB, HELPERS_B),
        '@@INVENTORY_TABLE@@': inventory_table(),
    }
    used = set()
    out = []
    in_code = False
    for ln in template:
        if ln.startswith('```'):
            in_code = not in_code
            out.append(ln)
            continue
        if in_code or ln == '' or ln.startswith('|') or ln.startswith('#') or ln.startswith('>'):
            out.append(ln)
            continue
        if ln.startswith('@@'):
            if ln not in blocks:
                fail('unknown placeholder ' + ln)
            used.add(ln)
            out.extend(blocks[ln])
            continue
        if ln.startswith('- '):
            out.extend(wrap(ln[2:], '- ', '  '))
        else:
            out.extend(wrap(ln, '', ''))
    if in_code:
        fail('unclosed code block in the template')
    if used != set(blocks):
        fail('placeholders not used: ' + ', '.join(sorted(set(blocks) - used)))
    text = '\n'.join(out) + '\n'
    with open(sys.argv[2], 'x', encoding='utf-8') as fh:
        fh.write(text)
    # statistics
    words = 0
    longest = (0, 0)
    in_code = False
    for n, ln in enumerate(out, 1):
        if ln.startswith('```'):
            in_code = not in_code
            continue
        if in_code or ln.startswith('|') or ln.startswith('>'):
            continue
        words += len(ln.split())
        if len(ln) > longest[0]:
            longest = (len(ln), n)
    print('output', sys.argv[2])
    print('prose words', words)
    print('longest prose line', longest[0], 'characters, line', longest[1])
    print('lines', len(out))
    print('sha256', hashlib.sha256(text.encode('utf-8')).hexdigest())


main()
