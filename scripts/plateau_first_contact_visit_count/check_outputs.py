"""The checker of the focused plateau first-contact-visit-count driver (scripts/plateau_first_contact_visit_count).

Python 3, standard library only, run as `python3 -I scripts/plateau_first_contact_visit_count/check_outputs.py ...`. It starts
no process and writes no file: it reads its inputs and prints. It does not import, source, call or read
scripts/verify_parity.sh; W1 to W6 re-implement that verifier's terminal-sliding checks V1 to V6 for the tag
plateau_first_contact_visit_count.

scan --module FILE... --driver FILE...
    Every file is named on the command line with its role (no role is guessed from a path) and read as UTF-8 text.
    A Lean MODULE must not match \\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\\b, nor any of #eval,
    #reduce, #compile, run_cmd, run_elab, run_meta, builtin_initialize and set_option (plain substrings), anywhere in
    its text, comments included. In addition, three tests read its text OUTSIDE comments and string literals
    (/- ... -/ blocks, nested ones included, -- line comments and "..." literals are blanked out first, line breaks
    kept):
    (i)   none of the declaration and command words instance, attribute, notation, macro, syntax, elab, opaque,
          partial, initialize, export, def, abbrev, structure, inductive, class, macro_rules, elab_rules,
          declare_syntax_cat, deriving, infix, infixl, infixr, prefix, postfix occurs ANYWHERE as a whole word, not
          only at the start of a line (Lean needs no line break between two commands);
    (ii)  every occurrence of the whole word theorem stands at the start of a line, after optional white space and
          at most the one modifier private, and is followed on that line by white space and a name; the name runs up
          to white space, (, {, [, : or the end of the line (so a dotted name is one name and fails); with private it
          must match [A-Za-z][A-Za-z0-9_']*, without it it must be one of the eight target short names; a line holds
          at most one theorem;
    (iii) the two characters @[ do not occur (no attribute).
    So the two modules declare theorems only, and no public theorem other than the eight targets. The stripper does
    not recognise character literals: a double quote inside one would be read as the start of a string literal, and
    the text up to the next double quote would be blanked out (the two modules hold no character literal). The scan
    is a lexical test against these lists, not a Lean parser: a command that is on none of them is not recognised by
    it. A constant declared by such a command would still be audited by defining module and would have to fit W9's
    shapes.
    A DRIVER must not match \\b(sorry|admit|native_decide|unsafe|implemented_by)\\b nor #eval|#reduce, and only a
    driver named KernelAudit.lean may hold the word axiom (it names that kind of declaration in order to reject it).
    The first hit of each file is printed on standard error (file, line, token) and the exit status is 1. Without a
    hit it prints `Proof-source scan passed for M plateau first-contact-visit-count Lean modules and D driver files.`

check DIR MODULE_SOURCE_DIR
    Reads DIR/plateau_first_contact_visit_count_kernel_identities.txt (the stream), DIR/plateau_first_contact_visit_count_kernel_axiom_audit.txt
    (the transcript), DIR/plateau_first_contact_visit_count_kernel_declarations.txt (the table) and
    DIR/plateau_first_contact_visit_count_theorem_statements.txt (the signatures) as bytes, the file NAMES *.lean of
    MODULE_SOURCE_DIR, and expected_theorem_statements.txt beside this script as bytes (W11). In the stream a name is
    k followed by its k components, root first, each /s: and the lower-case
    hex of the UTF-8 bytes of a string or /n: and the decimal of a number; an identity is the decoded tuple of typed
    components. No name is ever read out of display text.
    W1 The stream is well formed and complete: printable ASCII and LF only, LF-terminated, no empty line; the header
       `turmite-lean-kernel-identities 1 plateau_first_contact_visit_count N` with N >= 1; N records `D i NAME d DEP_1 ... DEP_d
       TEXT` with i = 0 ... N-1 in order and d + 5 fields; every field fully matching its grammar (decimals without
       leading zeros, lower-case hex of whole bytes that is valid UTF-8, exactly k components); the trailer
       `end N SUM_d SUM_TEXT_BYTES` with the true totals, nothing after it.
    W2 The declaration identities are pairwise different.
    W3 Every dependency is exactly one of the foundation identities propext, Classical.choice and Quot.sound, none
       twice in a record.
    W4 Each required target, the identity of the string components TurmiteLean, Highways, PlateauFirstContactVisitCount and
       one of firstContact_later_visits_pos, firstContact_later_visits_mod_four,
       firstContact_four_le_later_visits_of_not_exchanged, firstContact_exchanged_of_gap_three,
       firstContact_later_counts_of_gap_four_of_not_exchanged, topRight_cell_shares_iff_onGamma_succ,
       topRight_cell_not_shares_iff_onGamma_succ_succ, topRight_cell_onGamma_succ_xor_succ_succ, is a record's identity.
    W5 The transcript's bytes are exactly the records' texts in stream order, each followed by one LF.
    W6 Each record's text is EXACTLY a quote, the rendering of the record's identity, and the status that its
       dependency fields determine (`' does not depend on any axioms` or `' depends on axioms: [...]`). The rendering
       joins the identity's components with `.`, a numeric component in decimal, a string component as it is; every
       string component must match [A-Za-z_][A-Za-z0-9_']* (a name that would need escaping is not expected among
       these declarations and is not accepted silently).
    W7 The table is well formed with the strictness of W1 (printable ASCII and LF only, LF-terminated, no empty line;
       the header `turmite-lean-kernel-declarations 1 plateau_first_contact_visit_count N` with the stream's N; N rows `I i KIND
       MODULE NAME`, exactly five fields, i in order, KIND one of thm, def, opaque, quot, inductive, ctor, rec, MODULE
       and NAME fully matching the name grammar; the last line `end N`), and row i carries the identity of record i.
    W8 Every MODULE is TurmiteLean.Highways.PlateauFirstContactVisitCount.<M> with <M>.lean a file name of MODULE_SOURCE_DIR,
       and every *.lean file name there is the module of at least one row.
    W9 The surface: every record is exactly one of (a) a required target, with kind thm; (b) a private declaration of
       the namespace: _private, the components of its defining module, the numeric component 0, then TurmiteLean,
       Highways, PlateauFirstContactVisitCount and one string short name, with kind thm or def (a def is reported); (c) a
       generated auxiliary: an identity that extends the identity of an (a) or (b) record by EXACTLY ONE component, a
       string matching _proof_[0-9]+_[0-9]+, with kind thm. Anything else fails. W9 tests the SHAPE of the names
       only: that a constant of shape (c) was generated by Lean and not written by hand follows from the module scan
       (rule (ii): every hand-written theorem has an undotted name that begins with a letter; rule (i): nothing but
       theorems is declared), not from W9.
    W10 The signatures file is UTF-8, LF-terminated, without empty lines, and holds exactly eight signature blocks,
       one per required target in the order of TheoremStatements.lean. A block starts at a line that does not begin
       with white space (Lean indents every continuation line of a #check message); such a line must begin with the
       target's full name, with or without a leading @, followed by ` :` and then a space or the end of the line, and
       the first line of the file must be the start of the first block.
    W11 The signatures file equals, byte for byte, the file expected_theorem_statements.txt that lies beside this
       script (found through the script's own path, not through the working directory); a missing expected file
       fails W11.
    Each failure prints a labelled diagnostic on standard error and exits with status 1. Success prints:
      Kernel dependency audit passed for N plateau first-contact-visit-count declarations: 8 public theorems, P private
      declarations, A generated auxiliaries.   (one line; a line `Definitions among them: ...` follows it only when a
      record has kind def)
      Declarations by defining module: ShortestGap n1, VisitCount n2.
      Only standard Lean foundations occur; no project-specific or proof-placeholder axioms.
      Signatures captured for 8 public theorems; they equal the expected statements byte for byte.

A usage error exits with status 2.
"""

import os
import re
import sys

NS = (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauFirstContactVisitCount'))
TARGET_NAMES = ('firstContact_later_visits_pos', 'firstContact_later_visits_mod_four',
                'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three',
                'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ',
                'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ')
TARGETS = tuple(NS + (('s', name),) for name in TARGET_NAMES)
KINDS = ('thm', 'def', 'opaque', 'quot', 'inductive', 'ctor', 'rec')
FOUNDATION = {(('s', 'propext'),): 'propext', (('s', 'Classical'), ('s', 'choice')): 'Classical.choice',
              (('s', 'Quot'), ('s', 'sound')): 'Quot.sound'}
STREAM = 'plateau_first_contact_visit_count_kernel_identities.txt'
TRANSCRIPT = 'plateau_first_contact_visit_count_kernel_axiom_audit.txt'
TABLE = 'plateau_first_contact_visit_count_kernel_declarations.txt'
SIGNATURES = 'plateau_first_contact_visit_count_theorem_statements.txt'

MODULE_TOKENS = re.compile(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b'
                           r'|#eval|#reduce|#compile|run_cmd|run_elab|run_meta|builtin_initialize|set_option')
DRIVER_TOKENS = re.compile(r'\b(?:sorry|admit|native_decide|unsafe|implemented_by)\b|#eval|#reduce')
KIND_WORD = re.compile(r'\baxiom\b')
DECLARATION_WORD = re.compile(
    r'\b(instance|attribute|notation|macro_rules|macro|syntax|elab_rules|elab|opaque|partial|initialize|export|def'
    r'|abbrev|structure|inductive|class|declare_syntax_cat|deriving|infixl|infixr|infix|prefix|postfix)\b')
THEOREM_WORD = re.compile(r'\btheorem\b')
THEOREM_HEAD = re.compile(r'[ \t]*(private[ \t]+)?theorem[ \t]+')
THEOREM_NAME = re.compile(r'[^ \t({\[:]*')
PRIVATE_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_']*")
NAME_COMPONENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
AUXILIARY_COMPONENT = re.compile(r'_proof_[0-9]+_[0-9]+')
EXPECTED = 'expected_theorem_statements.txt'


class CheckFailure(Exception):
    pass


def fail(message):
    raise CheckFailure(message)


# ---------------------------------------------------------------------------------------------------------------
# scan

def strip_comments_and_strings(text):
    """The text with every character of a comment or of a string literal replaced by a space, line breaks kept.
    Character literals are not recognised (see the module docstring)."""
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


def first_hit(path, role):
    try:
        with open(path, encoding='utf-8') as handle:
            text = handle.read()
    except (OSError, UnicodeDecodeError) as error:
        return 0, 'unreadable file (' + str(error) + ')'
    raw_lines = text.split('\n')
    code_lines = strip_comments_and_strings(text).split('\n') if role == 'module' else None
    may_name_kind = role == 'driver' and os.path.basename(path) == 'KernelAudit.lean'
    for number, line in enumerate(raw_lines, 1):
        if role == 'module':
            match = MODULE_TOKENS.search(line)
            if match:
                return number, match.group(0)
            code = code_lines[number - 1]
            match = DECLARATION_WORD.search(code)  # rule (i)
            if match:
                return number, match.group(1)
            if '@[' in code:  # rule (iii)
                return number, '@['
            occurrences = THEOREM_WORD.findall(code)  # rule (ii)
            if occurrences:
                head = THEOREM_HEAD.match(code)
                if len(occurrences) != 1 or not head:
                    return number, 'theorem (not at the start of a line after at most private, or twice on a line)'
                name = THEOREM_NAME.match(code, head.end()).group(0)
                if head.group(1):
                    if not PRIVATE_NAME.fullmatch(name):
                        return number, 'private theorem ' + name
                elif name not in TARGET_NAMES:
                    return number, 'theorem ' + name
        else:
            match = DRIVER_TOKENS.search(line)
            if match:
                return number, match.group(0)
            if not may_name_kind:
                match = KIND_WORD.search(line)
                if match:
                    return number, match.group(0)
    return None


def scan(arguments):
    role = None
    files = []
    for argument in arguments:
        if argument == '--module':
            role = 'module'
        elif argument == '--driver':
            role = 'driver'
        elif role is None:
            usage('scan: every file must follow --module or --driver: ' + argument)
        else:
            files.append((argument, role))
    if not files:
        usage('scan: no file given')
    hits = 0
    for path, file_role in files:
        hit = first_hit(path, file_role)
        if hit is not None:
            hits += 1
            print(f'scan: {path}:{hit[0]}: forbidden token {hit[1]!r} in a {file_role} file', file=sys.stderr)
    if hits:
        return 1
    modules = sum(1 for _, file_role in files if file_role == 'module')
    drivers = len(files) - modules
    print(f'Proof-source scan passed for {modules} plateau first-contact-visit-count Lean modules and {drivers} driver files.')
    return 0


# ---------------------------------------------------------------------------------------------------------------
# check

def count(field, label, what):
    if not re.fullmatch(r'0|[1-9][0-9]{0,17}', field):
        fail(f'{label}: {what} is not a decimal without leading zeros: {field!r}')
    return int(field)


def hex_text(field, label, what, nonempty=False):
    if not re.fullmatch(r'(?:[0-9a-f]{2})+' if nonempty else r'(?:[0-9a-f]{2})*', field):
        fail(f'{label}: {what} is not lower-case hexadecimal of whole bytes: {field!r}')
    try:
        return bytes.fromhex(field).decode('utf-8')
    except UnicodeDecodeError:
        fail(f'{label}: {what} is not valid UTF-8: {field!r}')


def identity(field, label, what):
    parts = field.split('/')
    k = count(parts[0], label, f'the component count of {what}')
    if len(parts) != k + 1:
        fail(f'{label}: {what} does not hold exactly its {k} components: {field!r}')
    components = []
    for part in parts[1:]:
        if part.startswith('s:'):
            components.append(('s', hex_text(part[2:], label, f'a string component of {what}')))
        elif part.startswith('n:') and re.fullmatch(r'0|[1-9][0-9]*', part[2:]):
            components.append(('n', part[2:]))
        else:
            fail(f'{label}: {what} holds a component that is neither s:HEX nor n:DECIMAL: {part!r}')
    return tuple(components)


def dotted(ident):
    return '.'.join(component for _, component in ident)


def rendering(ident, label, what):
    """The display form of an identity: the components joined by `.`, a number in decimal, a string as it is; a
    string component that is not a plain identifier fails."""
    for kind, component in ident:
        if kind == 's' and not NAME_COMPONENT.fullmatch(component):
            fail(f'{label}: {what} holds a string component that is not a plain identifier '
                 f"([A-Za-z_][A-Za-z0-9_']*): {component!r}")
    return dotted(ident)


def read_bytes(path, label, what):
    if not os.path.isfile(path):
        fail(f'{label}: {what} {path} was not written')
    with open(path, 'rb') as handle:
        return handle.read()


def ascii_lines(data, label, what):
    if not re.fullmatch(rb'[ -~\n]*', data):
        fail(f'{label}: {what} holds a byte that is not printable ASCII or LF')
    if not data.endswith(b'\n'):
        fail(f'{label}: {what} does not end with an LF')
    lines = data[:-1].decode('ascii').split('\n')
    if not all(lines):
        fail(f'{label}: {what} holds an empty line')
    return lines


def check(directory, source_dir):
    # W1: the identity stream.
    lines = ascii_lines(read_bytes(os.path.join(directory, STREAM), 'W1', 'the identity stream'), 'W1',
                        'the identity stream')
    header = re.fullmatch(r'turmite-lean-kernel-identities 1 plateau_first_contact_visit_count (\S+)', lines[0])
    if not header:
        fail(f'W1: not the header of a plateau first-contact-visit-count identity stream: {lines[0]!r}')
    n = count(header.group(1), 'W1', 'the record count of the header')
    if n < 1:
        fail('W1: empty plateau first-contact-visit-count kernel dependency audit: the stream holds no record')
    trailer = re.fullmatch(r'end (\S+) (\S+) (\S+)', lines[-1]) if len(lines) >= 2 else None
    if not trailer:
        fail(f'W1: the last line of the identity stream is not its trailer: {lines[-1]!r}')
    if len(lines) != n + 2:
        fail(f'W1: the stream holds {len(lines) - 2} lines between header and trailer, not N = {n}')
    records = []
    for i, line in enumerate(lines[1:-1]):
        fields = line.split(' ')
        if len(fields) < 5 or fields[0] != 'D':
            fail(f'W1: not a record line: {line!r}')
        if count(fields[1], 'W1', 'a record index') != i:
            fail(f'W1: record {i} carries the index {fields[1]!r}: {line!r}')
        declared = identity(fields[2], 'W1', f'the name of record {i}')
        d = count(fields[3], 'W1', f'the dependency count of record {i}')
        if len(fields) != d + 5:
            fail(f'W1: record {i} holds {len(fields)} fields, not d + 5 = {d + 5}: {line!r}')
        used = [identity(field, 'W1', f'dependency {j + 1} of record {i}') for j, field in enumerate(fields[4:4 + d])]
        records.append((declared, used, hex_text(fields[-1], 'W1', f'the text of record {i}', nonempty=True)))
    if not (count(trailer.group(1), 'W1', 'the record count of the trailer') == n
            and count(trailer.group(2), 'W1', 'the dependency total of the trailer')
            == sum(len(used) for _, used, _ in records)
            and count(trailer.group(3), 'W1', 'the text total of the trailer')
            == sum(len(text.encode('utf-8')) for _, _, text in records)):
        fail(f'W1: the trailer does not hold the true totals: {lines[-1]!r}')

    # W2: pairwise different declaration identities.
    seen = set()
    for i, (declared, _, text) in enumerate(records):
        if declared in seen:
            fail(f'W2: the declaration identity of record {i} occurs in an earlier record: {text!r}')
        seen.add(declared)

    # W3: only the three foundations, none twice.
    for i, (_, used, text) in enumerate(records):
        if not all(u in FOUNDATION for u in used):
            fail(f'W3: record {i} depends on an identity outside propext, Classical.choice and Quot.sound: {text!r}')
        if len(set(used)) != len(used):
            fail(f'W3: record {i} lists a dependency twice: {text!r}')

    # W4: the required targets.
    for target in TARGETS:
        if target not in seen:
            fail(f'W4: required target missing from the audit: {dotted(target)}')

    # W5: the transcript, byte for byte.
    transcript = read_bytes(os.path.join(directory, TRANSCRIPT), 'W5', 'the transcript')
    rendered = b''.join(text.encode('utf-8') + b'\n' for _, _, text in records)
    if transcript != rendered:
        offset = next((k for k, (x, y) in enumerate(zip(transcript, rendered)) if x != y),
                      min(len(transcript), len(rendered)))
        fail(f"W5: the transcript is not, byte for byte, the records' texts each followed by one LF: "
             f'{len(transcript)} bytes against {len(rendered)}, first difference at byte {offset}')

    # W6: each text is exactly a quote, the rendering of the record's identity and the status that its dependency
    # fields determine.
    for i, (declared, used, text) in enumerate(records):
        status = ("' does not depend on any axioms" if not used
                  else "' depends on axioms: [" + ', '.join(FOUNDATION[u] for u in used) + ']')
        expected = "'" + rendering(declared, 'W6', f'the identity of record {i}') + status
        if text != expected:
            fail(f'W6: the text of record {i} is not the quoted rendering of its identity followed by the status that '
                 f'its dependency fields determine: {text!r}, expected {expected!r}')

    # W7: the declarations table.
    table_lines = ascii_lines(read_bytes(os.path.join(directory, TABLE), 'W7', 'the declarations table'), 'W7',
                              'the declarations table')
    table_header = re.fullmatch(r'turmite-lean-kernel-declarations 1 plateau_first_contact_visit_count (\S+)', table_lines[0])
    if not table_header:
        fail(f'W7: not the header of a plateau first-contact-visit-count declarations table: {table_lines[0]!r}')
    table_n = count(table_header.group(1), 'W7', 'the row count of the header')
    if table_n != n:
        fail(f'W7: the table header holds N = {table_n}, the stream N = {n}')
    if len(table_lines) != table_n + 2:
        fail(f'W7: the table holds {len(table_lines) - 2} lines between header and last line, not N = {table_n}')
    table_end = re.fullmatch(r'end (\S+)', table_lines[-1])
    if not table_end or count(table_end.group(1), 'W7', 'the row count of the last line') != table_n:
        fail(f'W7: the last line of the table is not `end N` with N = {table_n}: {table_lines[-1]!r}')
    rows = []
    for i, line in enumerate(table_lines[1:-1]):
        fields = line.split(' ')
        if len(fields) != 5 or fields[0] != 'I':
            fail(f'W7: not a table row of five fields: {line!r}')
        if count(fields[1], 'W7', 'a row index') != i:
            fail(f'W7: row {i} carries the index {fields[1]!r}: {line!r}')
        if fields[2] not in KINDS:
            fail(f'W7: row {i} carries an unknown kind {fields[2]!r}: {line!r}')
        module = identity(fields[3], 'W7', f'the module of row {i}')
        name = identity(fields[4], 'W7', f'the name of row {i}')
        if name != records[i][0]:
            fail(f'W7: row {i} does not carry the identity of record {i} of the stream: {line!r}')
        rows.append((fields[2], module))

    # W8: the defining modules and the module files.
    try:
        file_names = sorted(entry for entry in os.listdir(source_dir) if entry.endswith('.lean'))
    except OSError as error:
        fail(f'W8: the module source directory cannot be listed: {source_dir}: {error}')
    stems = {name[:-len('.lean')] for name in file_names}
    per_module = {}
    for i, (_, module) in enumerate(rows):
        if not (len(module) == len(NS) + 1 and module[:len(NS)] == NS and module[-1][0] == 's'
                and module[-1][1] in stems):
            fail(f'W8: row {i} names a defining module that is not TurmiteLean.Highways.PlateauFirstContactVisitCount.<M> with '
                 f'<M>.lean in {source_dir}: {dotted(module)}: {records[i][2]!r}')
        per_module[module[-1][1]] = per_module.get(module[-1][1], 0) + 1
    for stem in sorted(stems):
        if stem not in per_module:
            fail(f'W8: the module file {stem}.lean of {source_dir} is the defining module of no audited declaration')

    # W9: the surface.
    classes = []
    primary = set()
    for (declared, _, _), (kind, module) in zip(records, rows):
        private_shape = ((('s', '_private'),) + module + (('n', '0'),) + NS)
        if declared in TARGETS:
            classes.append('public')
            primary.add(declared)
        elif (len(declared) == len(private_shape) + 1 and declared[:len(private_shape)] == private_shape
              and declared[-1][0] == 's'):
            classes.append('private')
            primary.add(declared)
        else:
            classes.append(None)
    definitions = []
    for i, ((declared, _, text), (kind, _)) in enumerate(zip(records, rows)):
        if classes[i] is None:
            if (len(declared) >= 2 and declared[:-1] in primary and declared[-1][0] == 's'
                    and AUXILIARY_COMPONENT.fullmatch(declared[-1][1])):
                classes[i] = 'auxiliary'
            else:
                fail(f'W9: record {i} is neither a required target, a private declaration of the namespace nor a '
                     f'generated auxiliary (one further component _proof_<i>_<j>) of one: {text!r}')
        if classes[i] == 'public' and kind != 'thm':
            fail(f'W9: record {i}, a required target, has kind {kind}, not thm: {text!r}')
        if classes[i] == 'auxiliary' and kind != 'thm':
            fail(f'W9: record {i}, a generated auxiliary, has kind {kind}, not thm: {text!r}')
        if kind not in ('thm', 'def'):
            fail(f'W9: record {i} has kind {kind}; only thm and def are admitted: {text!r}')
        if kind == 'def':
            definitions.append(i)

    # W10: the signatures.
    raw = read_bytes(os.path.join(directory, SIGNATURES), 'W10', 'the signatures file')
    try:
        signatures = raw.decode('utf-8')
    except UnicodeDecodeError:
        fail('W10: the signatures file is not valid UTF-8')
    if not signatures.endswith('\n'):
        fail('W10: the signatures file does not end with an LF')
    signature_lines = signatures[:-1].split('\n')
    if not all(signature_lines):
        fail('W10: the signatures file holds an empty line')
    starts = [(k, line) for k, line in enumerate(signature_lines) if not line[:1].isspace()]
    if not starts or starts[0][0] != 0:
        fail(f'W10: the signatures file does not begin with a signature block: {signature_lines[0]!r}')
    if len(starts) != len(TARGETS):
        fail(f'W10: the signatures file holds {len(starts)} signature blocks, not {len(TARGETS)}: '
             f'{[line[:80] for _, line in starts]!r}')
    for position, ((k, line), target) in enumerate(zip(starts, TARGETS)):
        if not re.match(r'@?' + re.escape(dotted(target)) + r' :(?: |$)', line):
            fail(f'W10: signature block {position + 1} (line {k + 1}) does not begin with {dotted(target)}: {line[:120]!r}')

    # W11: the signatures equal the expected statements kept beside this script.
    expected_path = os.path.join(os.path.dirname(os.path.realpath(__file__)), EXPECTED)
    if not os.path.isfile(expected_path):
        fail(f'W11: the expected statements file {expected_path} is missing')
    with open(expected_path, 'rb') as handle:
        expected_signatures = handle.read()
    if raw != expected_signatures:
        offset = next((k for k, (x, y) in enumerate(zip(raw, expected_signatures)) if x != y),
                      min(len(raw), len(expected_signatures)))
        fail(f'W11: the signatures file is not, byte for byte, the expected statements {expected_path}: '
             f'{len(raw)} bytes against {len(expected_signatures)}, first difference at byte {offset}')

    public = classes.count('public')
    print(f'Kernel dependency audit passed for {n} plateau first-contact-visit-count declarations: {public} public theorems, '
          f"{classes.count('private')} private declarations, {classes.count('auxiliary')} generated auxiliaries.")
    if definitions:
        print(f'Definitions among them: {len(definitions)} ('
              + ', '.join(dotted(records[i][0]) for i in definitions) + ').')
    print('Declarations by defining module: ' + ', '.join(f'{m} {per_module[m]}' for m in sorted(per_module)) + '.')
    print('Only standard Lean foundations occur; no project-specific or proof-placeholder axioms.')
    print(f'Signatures captured for {len(starts)} public theorems; they equal the expected statements byte for byte.')
    return 0


def usage(message):
    print('check_outputs.py: ' + message, file=sys.stderr)
    print('usage: check_outputs.py scan --module FILE... --driver FILE...', file=sys.stderr)
    print('       check_outputs.py check DIR MODULE_SOURCE_DIR', file=sys.stderr)
    sys.exit(2)


def main(argv):
    if len(argv) >= 2 and argv[1] == 'scan':
        return scan(argv[2:])
    if len(argv) == 4 and argv[1] == 'check':
        try:
            return check(argv[2], argv[3])
        except CheckFailure as failure:
            print(str(failure), file=sys.stderr)
            return 1
    usage('unknown subcommand or wrong number of arguments')


if __name__ == '__main__':
    sys.exit(main(sys.argv))
