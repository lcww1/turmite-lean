"""Phase 6b, Task B: build /private/tmp/claude-501/s/287161708042/scratchpad/trf/final/main_text_v4.md from
final/main_text_template_8.md. Text processing only; starts no process. Every quotation is copied by this script:
  @@CONTRACT@@   lines 15-20 of the commission (OPEN/commission_trf.txt): the predicate TopRight and the contract;
  @@STATEMENT@@  the run of record's captured signature (REC/focused_top_right_cell/..._theorem_statements.txt);
  @@SINGLEPASS@@ lines 52-53 of TurmiteLean/Highways/PlateauFirstContact/Contact.lean;
  @@INVENTORY@@  a table made from the run of record's identity stream, declarations table and transcript;
  @@SECTION5@@   P6/replacement_passages.md (sixth version), byte for byte.
The mechanical check (the measurements printed below) runs in both modes; --write also asserts the limits of the
Phase 6b brief (at most 3,600 words outside section 5, no line over 118 characters outside code blocks and tables,
nine second-level headings) and writes the text once (it refuses to overwrite).
Usage: python3 -I build_text_v3.py --check | --write
"""
import hashlib
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/'
TEMPLATE = A + 'final/main_text_template_8.md'
OUT = A + 'final/main_text_v4.md'
COMMISSION = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_open/commission_trf.txt'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_record/focused_top_right_cell/'
CONTACT = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauFirstContact/Contact.lean'
PASSAGES = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase6/replacement_passages.md'
PASSAGES_SHA = 'e4e1734920aec6daa3b9b7ab9f966984bdee95ef4050ca55cac97eb34a48f6ed'
WORD_LIMIT = 3600
PRIV = '_private.TurmiteLean.Highways.PlateauTopRightCell.FirstContact.0.TurmiteLean.Highways.PlateauTopRightCell.'
NS = 'TurmiteLean.Highways.PlateauTopRightCell.'


def lines_of(path, first, last):
    text = open(path, encoding='utf-8').read().split('\n')
    return '\n'.join(text[first - 1:last])


def ident(field):
    parts = field.split('/')
    assert len(parts) == int(parts[0]) + 1, field
    return '.'.join(bytes.fromhex(p[2:]).decode('utf-8') if p.startswith('s:') else p[2:] for p in parts[1:])


def inventory():
    stream = open(REC + 'plateau_top_right_cell_kernel_identities.txt', encoding='ascii').read().split('\n')[:-1]
    table = open(REC + 'plateau_top_right_cell_kernel_declarations.txt', encoding='ascii').read().split('\n')[:-1]
    transcript = open(REC + 'plateau_top_right_cell_kernel_axiom_audit.txt', encoding='utf-8').read().split('\n')[:-1]
    records, rows = stream[1:-1], table[1:-1]
    assert len(records) == len(rows) == len(transcript) == 24
    out = []
    for i, (rec, row, line) in enumerate(zip(records, rows, transcript)):
        f, g = rec.split(' '), row.split(' ')
        assert int(f[1]) == i and int(g[1]) == i and g[4] == f[2]
        name = ident(f[2])
        deps = [ident(x) for x in f[4:4 + int(f[3])]]
        assert bytes.fromhex(f[-1]).decode('utf-8') == line and line.startswith("'" + name + "'")
        module = ident(g[3])
        assert module.startswith(NS)
        short = name[len(PRIV):] + ' (private)' if name.startswith(PRIV) else name[len(NS):]
        assert name.startswith(PRIV) or name.startswith(NS)
        out.append((str(i), g[2], module[len(NS):], short, ', '.join(deps)))
    head = ('i', 'kind', 'module', 'name', 'dependencies')
    widths = [max(len(r[k]) for r in out + [head]) for k in range(4)]
    fmt = lambda r: '  '.join(r[k].ljust(widths[k]) for k in range(4)) + '  ' + r[4]
    return '\n'.join([fmt(head)] + [fmt(r) for r in out])


def prose_lines(t):
    res, code = [], False
    for ln in t.split('\n'):
        if ln.startswith('```'):
            code = not code
            continue
        if code or ln.startswith('|'):
            continue
        res.append(ln)
    return res


def main():
    mode = sys.argv[1:]
    assert mode in (['--check'], ['--write']), mode
    text = open(TEMPLATE, encoding='utf-8').read()
    section5_bytes = open(PASSAGES, 'rb').read()
    assert hashlib.sha256(section5_bytes).hexdigest() == PASSAGES_SHA
    section5 = section5_bytes.decode('utf-8')
    statement = open(REC + 'plateau_top_right_cell_theorem_statements.txt', encoding='utf-8').read()
    assert statement.endswith('\n')
    fills = {
        '@@CONTRACT@@': lines_of(COMMISSION, 15, 20),
        '@@STATEMENT@@': statement[:-1],
        '@@SINGLEPASS@@': lines_of(CONTACT, 52, 53),
        '@@INVENTORY@@': inventory(),
    }
    assert fills['@@CONTRACT@@'].lstrip().startswith('TopRight F c :=')
    assert '∃ c★ : Cell, TopRight F c★ ∧' in fills['@@CONTRACT@@']
    assert fills['@@SINGLEPASS@@'].startswith('def SinglePass (i j k : Nat) (x : Cell) : Prop :=')
    for key, value in fills.items():
        assert text.count(key) == 1, key
        text = text.replace(key, value)
    assert text.count('@@SECTION5@@\n') == 1
    text = text.replace('@@SECTION5@@\n', section5 + '\n')
    assert '@@' not in text
    data = text.encode('utf-8')
    assert data.count(section5_bytes) == 1, 'section 5 must occur exactly once, byte for byte'
    start = text.index(section5)
    outside = text[:start] + text[start + len(section5):]
    long_lines = [ln for ln in prose_lines(outside) if len(ln) > 118]
    odd_ticks = [ln for ln in prose_lines(outside) if ln.count('`') % 2]
    headings = [ln for ln in text.split('\n') if ln.startswith('## ')]
    words_outside = len(outside.split())
    print('words outside section 5 (every word, code blocks and tables included):', words_outside,
          '; limit', WORD_LIMIT)
    print('words outside section 5 (prose only):', len(' '.join(prose_lines(outside)).split()))
    print('words of section 5:', len(section5.split()), '; words in all:', len(text.split()))
    print('longest line outside section 5, code blocks and tables:', max(len(ln) for ln in prose_lines(outside)),
          '; lines over 118:', len(long_lines))
    for ln in long_lines:
        print('    %d: %s' % (len(ln), ln[:100]))
    print('prose lines with an odd number of backticks:', len(odd_ticks))
    for ln in odd_ticks:
        print('   ', ln[:110])
    print('second-level headings:', len(headings))
    for h in headings:
        print('   ', h)
    print('lines (LF):', data.count(b'\n'), '; bytes:', len(data), '; sha256:', hashlib.sha256(data).hexdigest())
    print('section 5 occurs exactly once, byte for byte:', data.count(section5_bytes) == 1)
    if mode == ['--write']:
        assert not long_lines and not odd_ticks and len(headings) == 9 and words_outside <= WORD_LIMIT
        with open(OUT, 'x', encoding='utf-8') as handle:
            handle.write(text)
        print('wrote', OUT)


main()
