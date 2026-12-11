"""Text processing only (Phase 4, Task A): generate a version of the main text from the three templates.

  python3 -I gen_main_text.py OUT_MD CLAIMS_OUT

Template syntax. Quotations: <<C:n|text>> or <<C:n-m|text>> (the verbatim record) and <<M:path:n|text>> or
<<M:path:n-m|text>> (a repository file), written with the brackets U+27EA and U+27EB (legacy double braces are
converted first). The emitted quotation is COPIED from the source by this script: the named lines are joined by single
spaces with white space collapsed; 'START~~END' copies from the first occurrence of START through the first occurrence
of END after it; text without '~~' must occur as it stands and is copied. Values: [[value|KEY]] written with U+27E6 and
U+27E7 emit the value and enter it, with its source, into the claims list; the script checks that the value's times and
numbers occur in that source. Directives on a line of their own: '@@CODE C n m', '@@CODE M path n m' and '@@CODE STMT'
copy lines verbatim into a fenced code block; '@@TABLE DECL' builds the declarations table from the run of record's
declarations table and axiom audit. Paragraphs and list items are wrapped at 118 characters. Writes OUT_MD and
CLAIMS_OUT (exclusive creation). Starts no process; reads only the files named here or in the templates.
"""
import datetime
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'
P4 = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_phase4'
P5 = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_phase5'
P6 = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_phase6'
P7 = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_phase7'
OPEN = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_open'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
RUNREC = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_record/focused_north_edge_history'
REC_PATH = 'docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md'
STMT = RUNREC + '/plateau_north_edge_history_theorem_statements.txt'
DECL = RUNREC + '/plateau_north_edge_history_kernel_declarations.txt'
AXF = RUNREC + '/plateau_north_edge_history_kernel_axiom_audit.txt'
TEMPLATES = [A + '/text_src/part1_v5.tmpl', A + '/text_src/part2_v4.tmpl', A + '/text_src/part3_v4.tmpl']
CLOSED = {'TurmiteLean/Parity/' + name + '.lean' for name in
          ['BlankReplayCandidates', 'BlankReplayCorrespondence', 'BlankReplayCoverage', 'BlankReplayObservation',
           'BlankReplayState', 'ReplayTraversal']}
KEYS = {
    'REC': REPO + '/' + REC_PATH,
    'AUD': REPO + '/docs/m2_strict_gap_visit_forcing_audit.md',
    'SG': REPO + '/TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean',
    'MOD1': REPO + '/TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean',
    'MOD2': REPO + '/TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean',
    'CLK': A + '/clock.txt', 'STP': A + '/steps_log.txt', 'FAIL': A + '/failures.txt', 'CND': A + '/conduct.txt',
    'RUNS': A + '/p4_runs_summary.txt', 'CTL': A + '/p4_controls_digest.txt', 'P0': A + '/phase4_step0_preflight.txt',
    'CH1': A + '/p4_checks_1.txt', 'CH2': A + '/p4_checks_2.txt', 'CH3': A + '/p4_checks_3.txt',
    'CH4': A + '/p4_checks_4.txt',
    'FRZ': A + '/frozen_p4_step0_repo.txt', 'DECL': DECL, 'AXF': AXF, 'MF': P4 + '/my_failures.txt',
    'CONF': A + '/conform.lean', 'MF5': P5 + '/my_failures.txt', 'P4S5': A + '/phase4_step5_state.txt',
    'P5S0': A + '/phase5_step0_preflight.txt', 'MF6': P6 + '/my_failures.txt',
    'P5S4': A + '/phase5_step4_state.txt', 'P6S0': A + '/phase6_step0_preflight.txt',
    'P6S4': A + '/phase6_step4_state.txt', 'P7S0': A + '/phase7_step0_preflight.txt', 'MF7': P7 + '/my_failures.txt',
}
SF = P4 + '/session_figures.txt'
SFA = P5 + '/session_figures_addendum_1.txt'
SFB = P6 + '/session_figures_addendum_2.txt'
SFC = P7 + '/session_figures_addendum_3.txt'
WIDTH = 118


def collapse(text):
    return ' '.join(text.split())


def allowed_lean():
    names = set()
    for line in open(OPEN + '/lean_files_no_replay.txt', encoding='utf-8'):
        line = line.strip()
        if line:
            names.add(line[len(REPO) + 1:] if line.startswith(REPO + '/') else line)
    return names


ALLOWED = allowed_lean() | {'TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean',
                            'TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean'}
FILE_CACHE = {}


def repo_lines(path):
    if path in CLOSED:
        raise SystemExit(f'refused: {path} is a closed module')
    if path.startswith('TurmiteLean/') and path not in ALLOWED:
        raise SystemExit(f'refused: {path} is not in the library list')
    if path not in FILE_CACHE:
        FILE_CACHE[path] = open(REPO + '/' + path, encoding='utf-8').read().split('\n')
    return FILE_CACHE[path]


def span(spec):
    if '-' in spec:
        first, last = spec.split('-')
        return int(first), int(last)
    return int(spec), int(spec)


def quote(kind, spec, text, log):
    if kind == 'C':
        path, lines_spec, tag = REC_PATH, spec, f'C:{spec}'
    else:
        path, lines_spec = spec.rsplit(':', 1)
        tag = f'M2:{path}:{lines_spec}'
    lines = repo_lines(path)
    first, last = span(lines_spec)
    source = collapse(' '.join(lines[first - 1:last]))
    if '~~' in text:
        start, end = (collapse(part) for part in text.split('~~'))
        i = source.find(start)
        if i < 0:
            raise SystemExit(f'quotation start not found in {tag}: {start!r}')
        j = source.find(end, i + len(start))
        if j < 0:
            raise SystemExit(f'quotation end not found in {tag} after its start: {end!r}')
        copied = source[i:j + len(end)]
    else:
        copied = collapse(text)
        if copied not in source:
            raise SystemExit(f'quotation not found in {tag}: {copied!r}')
    log.append(('tag', tag, copied))
    return f'«{copied}»[{tag}]'


def sf_item(key):
    item = key.split('.', 1)[1]
    text = open(SF, encoding='utf-8').read()
    match = re.search(r'^ ?' + re.escape(item) + r'\. ', text, re.M)
    if not match:
        return text, f'{SF} (item {item} NOT LOCATED; whole file searched)'
    following = re.search(r'^ ?[A-K]\d*\. ', text[match.end():], re.M)
    end = match.end() + following.start() if following else len(text)
    return text[match.start():end], f'{SF}, item {item}'


def sfa_item(key, source=None):
    source = source or SFA
    item = key.split('.', 1)[1]
    text = open(source, encoding='utf-8').read()
    match = re.search(r'^' + re.escape(item) + r' \(', text, re.M)
    if not match:
        return text, f'{source} (item {item} NOT LOCATED; whole file searched)'
    following = re.search(r"^[A-Z]\d*'* \(", text[match.end():], re.M)
    end = match.end() + following.start() if following else len(text)
    return text[match.start():end], f'{source}, item {item}'


def value_found(value, source_text):
    hexes = re.findall(r'[0-9a-f]{12,}', value)
    rest = re.sub(r'[0-9a-f]{12,}', ' ', value)
    rest = re.sub(r'\d{4}-\d{2}-\d{2}', ' ', rest.replace('T', ' ').replace('Z', ' '))
    tokens = re.findall(r'\d[\d,.:]*\d|\d', rest)
    missing = []
    for token in tokens:
        plain = token.replace(',', '')
        if token not in source_text and plain not in source_text:
            missing.append(token)
    for token in hexes:
        if token not in source_text:
            missing.append(token)
    return missing


LINE_KEYS = {'REC', 'AUD', 'SG', 'MOD1', 'MOD2'}


def value(text, key, log):
    if key.endswith('#'):
        where = KEYS[key[:-1]]
        log.append(('value', text, key, where, 'COUNT over that file (not a literal of it)'))
        return text
    if key in LINE_KEYS:
        where = KEYS[key]
        count = len(open(where, encoding='utf-8').read().split('\n')) - 1
        ok = all(int(n) <= count for n in re.findall(r'\d+', text))
        log.append(('value', text, key, where, f'LINE NUMBER (file of {count} lines)' if ok else 'NOT FOUND: beyond the file'))
        return text
    sources = []
    wheres = []
    for part in key.split('+'):
        if part.startswith('SF.'):
            source_text, where = sf_item(part)
        elif part.startswith('SFA.'):
            source_text, where = sfa_item(part)
        elif part.startswith('SFB.'):
            source_text, where = sfa_item(part, SFB)
        elif part.startswith('SFC.'):
            source_text, where = sfa_item(part, SFC)
        else:
            where = KEYS[part]
            source_text = open(where, encoding='utf-8').read()
        sources.append(source_text)
        wheres.append(where)
    missing = value_found(text, '\n'.join(sources))
    log.append(('value', text, key, ' + '.join(wheres), 'FOUND' if not missing else 'NOT FOUND: ' + ' '.join(missing)))
    return text


def scan_other(text, log):
    stripped = re.sub(r'⟦[^⟧]*⟧', ' ', text)
    stripped = re.sub(r'«[^»]*»\[[^\]]*\]', ' ', stripped)
    stripped = re.sub(r'`[^`]*`', ' ', stripped)
    for match in re.finditer(r'\S*\d\S*', stripped):
        context = ' '.join(stripped[max(0, match.start() - 45):match.end() + 30].split())
        log.append(('other', match.group(0), context))


def expand_inline(text, log, scan=True):
    text = re.sub(r'⟪(C|M):([^|⟫]+)\|(.*?)⟫', lambda m: quote(m.group(1), m.group(2), m.group(3), log), text,
                  flags=re.S)
    if scan:
        scan_other(text, log)
    text = re.sub(r'⟦([^|⟧]+)\|([^⟧]+)⟧', lambda m: value(m.group(1), m.group(2), log), text)
    if '⟪' in text or '⟫' in text or '⟦' in text or '⟧' in text:
        raise SystemExit(f'unexpanded marker in: {text[:120]!r}')
    return text


def dangerous(word):
    return (word in {'+', '-', '*', '>', '=', '|'} or word.startswith('#') or word.startswith('>')
            or word.startswith('|') or re.fullmatch(r'\d+[.)]', word) is not None)


def wrap(text, first_prefix='', rest_prefix=''):
    words = text.split(' ')
    lines = []
    current = []
    prefix = first_prefix
    for word in words:
        if not word:
            continue
        candidate = prefix + ' '.join(current + [word])
        if current and len(candidate) > WIDTH:
            if dangerous(word) and len(current) > 1:
                moved = current.pop()
                lines.append(prefix + ' '.join(current))
                current = [moved, word]
            else:
                lines.append(prefix + ' '.join(current))
                current = [word]
            prefix = rest_prefix
        else:
            current.append(word)
    if current:
        lines.append(prefix + ' '.join(current))
    return lines


def code_block(lines):
    return ['```'] + lines + ['```']


def decode_name(field):
    parts = field.split('/')
    out = []
    for part in parts[1:]:
        kind, payload = part.split(':', 1)
        out.append(bytes.fromhex(payload).decode('utf-8') if kind == 's' else payload)
    return '.'.join(out)


def decl_table(log):
    deps = {}
    for line in open(AXF, encoding='utf-8'):
        match = re.match(r"'(.+)' depends on axioms: \[(.*)\]$", line.rstrip('\n'))
        if match:
            deps[match.group(1)] = match.group(2)
    rows = ['| # | kind | module | name | dependencies |', '|---:|---|---|---|---|']
    count = 0
    for line in open(DECL, encoding='utf-8'):
        fields = line.split()
        if not fields or fields[0] != 'I':
            continue
        index, kind, module, name = fields[1], fields[2], decode_name(fields[3]), decode_name(fields[4])
        short = module.rsplit('.', 1)[1]
        rows.append(f'| {index} | {kind} | {short} | `{name}` | {deps.get(name, "NOT FOUND")} |')
        count += 1
    log.append(('table', f'DECL: {count} rows from {DECL} and {AXF}'))
    return rows


def directive(line, log):
    words = line.split()
    if words[:2] == ['@@CODE', 'C']:
        first, last = int(words[2]), int(words[3])
        log.append(('code', f'{REC_PATH} lines {first}-{last}'))
        return code_block(repo_lines(REC_PATH)[first - 1:last])
    if words[:2] == ['@@CODE', 'M']:
        path, first, last = words[2], int(words[3]), int(words[4])
        log.append(('code', f'{path} lines {first}-{last}'))
        return code_block(repo_lines(path)[first - 1:last])
    if words == ['@@CODE', 'STMT']:
        lines = open(STMT, encoding='utf-8').read().split('\n')
        if lines and lines[-1] == '':
            lines = lines[:-1]
        log.append(('code', f'{STMT}, all {len(lines)} lines'))
        return code_block(lines)
    if words == ['@@TABLE', 'DECL']:
        return decl_table(log)
    raise SystemExit(f'unknown directive: {line}')


def main(out_md, claims_out, template=None):
    paths = [template] if template else TEMPLATES
    raw = '\n\n'.join(open(path, encoding='utf-8').read().strip('\n') for path in paths)
    raw = raw.replace('}}}', '}⟫').replace('}}', '⟫').replace('{{', '⟪')
    log = []
    out = []
    blocks = re.split(r'\n\s*\n', raw)
    for block in blocks:
        lines = block.split('\n')
        if all(line.startswith('@@') for line in lines):
            for index, line in enumerate(lines):
                if index:
                    out.append('')
                out.extend(directive(line, log))
        elif lines[0].startswith('#'):
            out.extend(expand_inline(line, log, scan=False) for line in lines)
        elif lines[0].startswith('|') or lines[0].startswith('>') or lines[0].startswith('```'):
            out.extend(expand_inline(line, log) for line in lines)
        elif re.match(r'(- |\d+\. )', lines[0]):
            items = []
            for line in lines:
                if re.match(r'(- |\d+\. )', line):
                    items.append(line)
                else:
                    items[-1] += ' ' + line.strip()
            for item in items:
                marker = re.match(r'(- |\d+\. )', item).group(1)
                body = expand_inline(item[len(marker):], log)
                out.extend(wrap(body, marker, ' ' * len(marker)))
        else:
            body = expand_inline(' '.join(line.strip() for line in lines), log)
            out.extend(wrap(body))
        out.append('')
    while out and out[-1] == '':
        out.pop()
    text = '\n'.join(out) + '\n'
    with open(out_md, 'x', encoding='utf-8') as handle:
        handle.write(text)
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S UTC')
    claims = [f'Claims list of {out_md}, generated {stamp} by gen_main_text.py: every value with its source, every '
              f'quotation, every generated table and code block; then the other digit-bearing tokens of the prose.']
    claims.append('== values (number, time or digest | key | source file | check of its numbers in that source)')
    claims.extend(f'{e[1]} | {e[2]} | {e[3]} | {e[4]}' for e in log if e[0] == 'value')
    claims.append('== quotations (tag | the copied text)')
    claims.extend(f'[{e[1]}] | {e[2]}' for e in log if e[0] == 'tag')
    claims.append('== code blocks and tables copied or built by script')
    claims.extend(e[1] for e in log if e[0] in ('code', 'table'))
    claims.append('== citations of declarations by path:line (each checked by cite_check.py)')
    flat = ' '.join(text.split())
    for match in re.finditer(r'`([^`]+)` \(`([^`]+?):(\d+)`\)', flat):
        claims.append(f'{match.group(1)} | {match.group(2)}:{match.group(3)}')
    claims.append('== other digit-bearing tokens of the prose and the hand-written tables (outside quotations, code '
                  'spans and marked values): token | context')
    claims.extend(f'{e[1]} | {e[2]}' for e in log if e[0] == 'other')
    with open(claims_out, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(claims) + '\n')
    bad = [e for e in log if e[0] == 'value' and e[4].startswith('NOT FOUND')]
    print(f'written {out_md}: {len(text.splitlines())} lines; values {sum(1 for e in log if e[0] == "value")}, '
          f'not found in their source {len(bad)}; quotations {sum(1 for e in log if e[0] == "tag")}')
    for entry in bad:
        print('NOT FOUND:', entry[1], '|', entry[2], '|', entry[4])


if __name__ == '__main__':
    if len(sys.argv) not in (3, 4):
        sys.exit('usage: gen_main_text.py OUT_MD CLAIMS_OUT [TEMPLATE]')
    main(*sys.argv[1:])
