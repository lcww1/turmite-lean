"""Phase 4: build the report's first version from a template (text processing only; starts no process).

Usage: python3 -I gen_main_text_v1.py <template> <output> <snapshot_values_out>

Placeholders (delimited by @@{ and }@@, fields separated by the broken bar):
  QC¦<a>[-<b>]¦<start>¦<end>       quotation from lines a..b of the verbatim record, tagged [C:a] or [C:a-b]
  QM¦<path>¦<a>[-<b>]¦<start>¦<end> quotation from a repository file, tagged [M2:<path>:a] or [M2:<path>:a-b]
  BQC¦<a>                          a block quotation of the whole record line a, tagged [C:a]
  HELPER¦<module>¦<name>           a code block with the statement lines of a private theorem of a new module
  STATEMENTS                       a code block with the run of record's captured signatures, verbatim
  SNAPSHOT                         a table of the seven new files: path, lines, bytes, sha256
  INVENTORY                        a table of the 64 declarations from the run of record's files
The text of a quotation runs from the first occurrence of <start> in the joined lines (each line stripped, joined
by single spaces) to the end of the first occurrence of <end> at or after that point. Prose lines outside code
blocks, tables, block quotations and headings are then wrapped at 118 characters.
"""
import hashlib
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
RECORD = REPO + '/docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/fcv_record/focused_first_contact_visit_count'
MODULES = {
    'VisitCount': REPO + '/TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean',
    'ShortestGap': REPO + '/TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean',
}
SEVEN = [
    'TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean',
    'TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean',
    'scripts/plateau_first_contact_visit_count/KernelAudit.lean',
    'scripts/plateau_first_contact_visit_count/TheoremStatements.lean',
    'scripts/plateau_first_contact_visit_count/check_outputs.py',
    'scripts/plateau_first_contact_visit_count/expected_theorem_statements.txt',
    'scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh',
]
ALLOWED_REPO_FILES = {
    'docs/m2_larger_gap_first_contact_shared_curve_audit.md',
    'docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md',
    'TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean',
    'TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean',
    'TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean',
    'scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh',
    'scripts/plateau_first_contact_visit_count/check_outputs.py',
}
WIDTH = 118


def read_lines(path):
    with open(path, encoding='utf-8') as f:
        return f.read().split('\n')


def span(lines, spec):
    if '-' in spec:
        a, b = spec.split('-')
        a, b = int(a), int(b)
    else:
        a = b = int(spec)
    if not (1 <= a <= b <= len(lines)):
        raise SystemExit('line range out of bounds: ' + spec)
    joined = ' '.join(l.strip() for l in lines[a - 1:b])
    return re.sub(r'\s+', ' ', joined), (str(a) if a == b else '%d-%d' % (a, b))


def cut(text, start, end, where):
    i = text.find(start)
    if i < 0:
        raise SystemExit('start phrase not found in %s: %r' % (where, start))
    j = text.find(end, i)
    if j < 0:
        raise SystemExit('end phrase not found in %s after start: %r' % (where, end))
    return text[i:j + len(end)]


def helper(module, name):
    lines = read_lines(MODULES[module])
    head = re.compile(r'^private theorem ' + re.escape(name) + r'(\s|$)')
    starts = [i for i, l in enumerate(lines) if head.match(l)]
    if len(starts) != 1:
        raise SystemExit('helper %s in %s: %d heads' % (name, module, len(starts)))
    i = starts[0]
    out = []
    for l in lines[i:]:
        out.append(l)
        s = l.rstrip()
        if s.endswith(':= by') or s.endswith(':='):
            break
    else:
        raise SystemExit('helper %s: no end of statement' % name)
    return '```lean\n' + '\n'.join(out) + '\n```', i + 1


def statements():
    with open(REC + '/plateau_first_contact_visit_count_theorem_statements.txt', encoding='utf-8') as f:
        data = f.read()
    if not data.endswith('\n'):
        raise SystemExit('statements file does not end with a newline')
    return '```\n' + data + '```'


snapshot_rows = []


def snapshot():
    rows = ['| path | lines | bytes | sha256 |', '|---|---:|---:|---|']
    for rel in SEVEN:
        with open(REPO + '/' + rel, 'rb') as f:
            data = f.read()
        n_lines = data.count(b'\n')
        digest = hashlib.sha256(data).hexdigest()
        rows.append('| `%s` | %d | %s | `%s` |' % (rel, n_lines, format(len(data), ','), digest))
        snapshot_rows.append('%s\t%d\t%d\t%s' % (rel, n_lines, len(data), digest))
    return '\n'.join(rows)


def decode_name(enc):
    parts = enc.split('/')
    count = int(parts[0])
    comps = []
    for p in parts[1:]:
        kind, _, val = p.partition(':')
        if kind == 's':
            comps.append(bytes.fromhex(val).decode('utf-8'))
        elif kind == 'n':
            comps.append(val)
        else:
            raise SystemExit('unknown name component: ' + p)
    if len(comps) != count:
        raise SystemExit('component count mismatch: ' + enc)
    return '.'.join(comps)


def inventory():
    decl = read_lines(REC + '/plateau_first_contact_visit_count_kernel_declarations.txt')
    audit = read_lines(REC + '/plateau_first_contact_visit_count_kernel_axiom_audit.txt')
    deps = {}
    pat = re.compile(r"^'(.*)' depends on axioms: \[(.*)\]$")
    for l in audit:
        if not l:
            continue
        m = pat.match(l)
        if not m:
            raise SystemExit('unparsed audit line: ' + l[:80])
        deps[m.group(1)] = m.group(2)
    rows = ['| # | kind | module | name | dependencies |', '|---:|---|---|---|---|']
    seen = 0
    for l in decl:
        if not l.startswith('I '):
            continue
        f = l.split(' ')
        idx, kind, mod, name = f[1], f[2], decode_name(f[3]), decode_name(f[4])
        short = mod.rsplit('.', 1)[1]
        if name not in deps:
            raise SystemExit('no audit line for ' + name)
        rows.append('| %s | %s | %s | `%s` | %s |' % (idx, kind, short, name, deps[name]))
        seen += 1
    if seen != 64 or len(deps) != 64:
        raise SystemExit('expected 64 rows and 64 audit lines, got %d and %d' % (seen, len(deps)))
    return '\n'.join(rows)


def expand(template):
    record = read_lines(RECORD)

    def repl(m):
        fields = m.group(1).split('¦')
        kind = fields[0]
        if kind == 'QC':
            text, tag = span(record, fields[1])
            return '«%s»[C:%s]' % (cut(text, fields[2], fields[3], 'record ' + fields[1]), tag)
        if kind == 'QM':
            rel = fields[1]
            if rel not in ALLOWED_REPO_FILES:
                raise SystemExit('file not allowed for quotation: ' + rel)
            text, tag = span(read_lines(REPO + '/' + rel), fields[2])
            return '«%s»[M2:%s:%s]' % (cut(text, fields[3], fields[4], rel), rel, tag)
        if kind == 'BQC':
            text, tag = span(record, fields[1])
            return '> «%s»[C:%s]' % (text, tag)
        if kind == 'HELPER':
            block, _ = helper(fields[1], fields[2])
            return block
        if kind == 'STATEMENTS':
            return statements()
        if kind == 'SNAPSHOT':
            return snapshot()
        if kind == 'INVENTORY':
            return inventory()
        raise SystemExit('unknown placeholder: ' + kind)

    return re.sub(r'@@\{(.*?)\}@@', repl, template, flags=re.S)


UNSAFE_START = re.compile(r'^(?:[-+*=]|\d+[.)])$|^[#>|]')


def wrap_line(line):
    # A continuation line never starts with a token that Markdown could read as a list marker, a heading, a block
    # quotation or a table row: such a token is carried down together with the word before it.
    if len(line) <= WIDTH:
        return [line]
    m = re.match(r'^(\s*(?:- |\* |\d+\. )?)', line)
    lead = m.group(1)
    indent = ' ' * len(lead)
    words = [w for w in line[len(lead):].split(' ') if w != '']
    out = []
    prefix = lead
    cur = []
    for w in words:
        if not cur or len(prefix + ' '.join(cur + [w])) <= WIDTH:
            cur.append(w)
            continue
        carry = [w]
        while UNSAFE_START.match(carry[0]) and len(cur) > 1:
            carry.insert(0, cur.pop())
        out.append(prefix + ' '.join(cur))
        prefix = indent
        cur = carry
    out.append(prefix + ' '.join(cur))
    return out


def wrap(text):
    out = []
    in_code = False
    for line in text.split('\n'):
        if line.startswith('```'):
            in_code = not in_code
            out.append(line)
            continue
        if in_code or line.startswith('|') or line.startswith('>') or line.startswith('#') or not line.strip():
            out.append(line)
            continue
        out.extend(wrap_line(line))
    return '\n'.join(out)


def main():
    template_path, out_path, snap_path = sys.argv[1], sys.argv[2], sys.argv[3]
    with open(template_path, encoding='utf-8') as f:
        template = f.read()
    text = wrap(expand(template))
    if '@@{' in text or '}@@' in text:
        raise SystemExit('unexpanded placeholder left')
    with open(out_path, 'x', encoding='utf-8') as f:
        f.write(text)
    with open(snap_path, 'x', encoding='utf-8') as f:
        f.write('\n'.join(snapshot_rows) + '\n')
    print('written', out_path, len(text.encode('utf-8')), 'bytes', text.count('\n'), 'newlines')


main()
