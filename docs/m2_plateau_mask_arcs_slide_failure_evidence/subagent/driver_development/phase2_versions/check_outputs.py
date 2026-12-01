"""The checker of the focused plateau slide-failure driver (scripts/plateau_slide_failure).

Python 3, standard library only, run as `python3 -I scripts/plateau_slide_failure/check_outputs.py ...`. It starts
no process and writes no file: it reads its inputs and prints. It does not import, source, call or read
scripts/verify_parity.sh; W1 to W6 re-implement that verifier's terminal-sliding checks V1 to V6 for the tag
plateau_slide_failure.

scan --module FILE... --driver FILE...
    Every file is named on the command line with its role (no role is guessed from a path) and read as UTF-8 text.
    A Lean MODULE must not match \\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\\b, #eval, #reduce,
    run_cmd or set_option anywhere in its text, comments included. In addition, no line of its text OUTSIDE comments
    (/- ... -/ blocks, nested ones included, and -- line comments; string literals are skipped, so that a comment
    marker inside a string opens no comment) may start, after optional white space and optional modifiers (private,
    noncomputable, protected, local, scoped, nonrec, an @[...] attribute), with a declaration or command word:
    instance, attribute, notation, macro, syntax, elab, opaque, partial, initialize, export, def, abbrev, structure,
    inductive, class, and (stricter than the brief) macro_rules, elab_rules, declare_syntax_cat, deriving, infix,
    infixl, infixr, prefix, postfix. The two modules declare theorems only; a definition would widen the surface.
    A DRIVER must not match \\b(sorry|admit|native_decide|unsafe|implemented_by)\\b nor #eval|#reduce, and only a
    driver named KernelAudit.lean may hold the word axiom (it names that kind of declaration in order to reject it).
    The first hit of each file is printed on standard error (file, line, token) and the exit status is 1. Without a
    hit it prints `Proof-source scan passed for M plateau slide-failure Lean modules and D driver files.`

check DIR MODULE_SOURCE_DIR
    Reads DIR/plateau_slide_failure_kernel_identities.txt (the stream), DIR/plateau_slide_failure_kernel_axiom_audit.txt
    (the transcript), DIR/plateau_slide_failure_kernel_declarations.txt (the table) and
    DIR/plateau_slide_failure_theorem_statements.txt (the signatures) as bytes, and the file NAMES *.lean of
    MODULE_SOURCE_DIR. In the stream a name is k followed by its k components, root first, each /s: and the lower-case
    hex of the UTF-8 bytes of a string or /n: and the decimal of a number; an identity is the decoded tuple of typed
    components. No name is ever read out of display text.
    W1 The stream is well formed and complete: printable ASCII and LF only, LF-terminated, no empty line; the header
       `turmite-lean-kernel-identities 1 plateau_slide_failure N` with N >= 1; N records `D i NAME d DEP_1 ... DEP_d
       TEXT` with i = 0 ... N-1 in order and d + 5 fields; every field fully matching its grammar (decimals without
       leading zeros, lower-case hex of whole bytes that is valid UTF-8, exactly k components); the trailer
       `end N SUM_d SUM_TEXT_BYTES` with the true totals, nothing after it.
    W2 The declaration identities are pairwise different.
    W3 Every dependency is exactly one of the foundation identities propext, Classical.choice and Quot.sound, none
       twice in a record.
    W4 Each required target, the identity of the string components TurmiteLean, Highways, PlateauSlideFailure and one
       of returnMask_arcs_before_firstSinglePass, two_step_slide_fails_iff, two_step_slide_fails_iff_of_lt, is a
       record's identity.
    W5 The transcript's bytes are exactly the records' texts in stream order, each followed by one LF.
    W6 Each text begins with a quote and ends with the status that its dependency fields determine.
    W7 The table is well formed with the strictness of W1 (printable ASCII and LF only, LF-terminated, no empty line;
       the header `turmite-lean-kernel-declarations 1 plateau_slide_failure N` with the stream's N; N rows `I i KIND
       MODULE NAME`, exactly five fields, i in order, KIND one of thm, def, opaque, quot, inductive, ctor, rec, MODULE
       and NAME fully matching the name grammar; the last line `end N`), and row i carries the identity of record i.
    W8 Every MODULE is TurmiteLean.Highways.PlateauSlideFailure.<M> with <M>.lean a file name of MODULE_SOURCE_DIR,
       and every *.lean file name there is the module of at least one row.
    W9 The surface: every record is exactly one of (a) a required target, with kind thm; (b) a private declaration of
       the namespace: _private, the components of its defining module, the numeric component 0, then TurmiteLean,
       Highways, PlateauSlideFailure and one string short name; (c) a generated auxiliary: an identity that extends
       the identity of an (a) or (b) record by one or more components. Kinds thm or def only; a def is reported.
    W10 The signatures file is UTF-8, LF-terminated, without empty lines, and holds exactly three signature blocks,
       one per required target in the order of TheoremStatements.lean. A block starts at a line that does not begin
       with white space (Lean indents every continuation line of a #check message); such a line must begin with the
       target's full name, with or without a leading @, followed by ` :` and then a space or the end of the line, and
       the first line of the file must be the start of the first block.
    Each failure prints a labelled diagnostic on standard error and exits with status 1. Success prints:
      Kernel dependency audit passed for N plateau slide-failure declarations: 3 public theorems, P private
      declarations, A generated auxiliaries.   (one line; a line `Definitions among them: ...` follows it only when a
      record has kind def)
      Declarations by defining module: MaskArcs n1, SlideFailure n2.
      Only standard Lean foundations occur; no project-specific or proof-placeholder axioms.
      Signatures captured for 3 public theorems.

A usage error exits with status 2.
"""

import os
import re
import sys

NS = (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauSlideFailure'))
TARGET_NAMES = ('returnMask_arcs_before_firstSinglePass', 'two_step_slide_fails_iff', 'two_step_slide_fails_iff_of_lt')
TARGETS = tuple(NS + (('s', name),) for name in TARGET_NAMES)
KINDS = ('thm', 'def', 'opaque', 'quot', 'inductive', 'ctor', 'rec')
FOUNDATION = {(('s', 'propext'),): 'propext', (('s', 'Classical'), ('s', 'choice')): 'Classical.choice',
              (('s', 'Quot'), ('s', 'sound')): 'Quot.sound'}
STREAM = 'plateau_slide_failure_kernel_identities.txt'
TRANSCRIPT = 'plateau_slide_failure_kernel_axiom_audit.txt'
TABLE = 'plateau_slide_failure_kernel_declarations.txt'
SIGNATURES = 'plateau_slide_failure_theorem_statements.txt'

MODULE_TOKENS = re.compile(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b|#eval|#reduce|run_cmd|set_option')
DRIVER_TOKENS = re.compile(r'\b(?:sorry|admit|native_decide|unsafe|implemented_by)\b|#eval|#reduce')
KIND_WORD = re.compile(r'\baxiom\b')
DECLARATION_START = re.compile(
    r'[ \t]*(?:(?:@\[[^\]\n]*\]|private|noncomputable|protected|local|scoped|nonrec)[ \t]+)*'
    r'(instance|attribute|notation|macro_rules|macro|syntax|elab_rules|elab|opaque|partial|initialize|export|def'
    r'|abbrev|structure|inductive|class|declare_syntax_cat|deriving|infixl|infixr|infix|prefix|postfix)\b')


class CheckFailure(Exception):
    pass


def fail(message):
    raise CheckFailure(message)


# ---------------------------------------------------------------------------------------------------------------
# scan

def strip_comments(text):
    """The text with every comment character replaced by a space; newlines and string literals are kept."""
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
            out.append(text[i:j])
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
    code_lines = strip_comments(text).split('\n') if role == 'module' else None
    may_name_kind = role == 'driver' and os.path.basename(path) == 'KernelAudit.lean'
    for number, line in enumerate(raw_lines, 1):
        if role == 'module':
            match = MODULE_TOKENS.search(line)
            if match:
                return number, match.group(0)
            match = DECLARATION_START.match(code_lines[number - 1])
            if match:
                return number, match.group(1)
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
    print(f'Proof-source scan passed for {modules} plateau slide-failure Lean modules and {drivers} driver files.')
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
    header = re.fullmatch(r'turmite-lean-kernel-identities 1 plateau_slide_failure (\S+)', lines[0])
    if not header:
        fail(f'W1: not the header of a plateau slide-failure identity stream: {lines[0]!r}')
    n = count(header.group(1), 'W1', 'the record count of the header')
    if n < 1:
        fail('W1: empty plateau slide-failure kernel dependency audit: the stream holds no record')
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

    # W6: each text ends with the status that its dependency fields determine.
    for i, (_, used, text) in enumerate(records):
        status = ("' does not depend on any axioms" if not used
                  else "' depends on axioms: [" + ', '.join(FOUNDATION[u] for u in used) + ']')
        if not (text.startswith("'") and text.endswith(status) and len(text) >= len(status) + 2):
            fail(f'W6: the text of record {i} does not end with the status that its dependency fields determine: {text!r}')

    # W7: the declarations table.
    table_lines = ascii_lines(read_bytes(os.path.join(directory, TABLE), 'W7', 'the declarations table'), 'W7',
                              'the declarations table')
    table_header = re.fullmatch(r'turmite-lean-kernel-declarations 1 plateau_slide_failure (\S+)', table_lines[0])
    if not table_header:
        fail(f'W7: not the header of a plateau slide-failure declarations table: {table_lines[0]!r}')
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
            fail(f'W8: row {i} names a defining module that is not TurmiteLean.Highways.PlateauSlideFailure.<M> with '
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
            if any(len(declared) > len(p) and declared[:len(p)] == p for p in primary):
                classes[i] = 'auxiliary'
            else:
                fail(f'W9: record {i} is neither a required target, a private declaration of the namespace nor a '
                     f'generated auxiliary of one: {text!r}')
        if classes[i] == 'public' and kind != 'thm':
            fail(f'W9: record {i}, a required target, has kind {kind}, not thm: {text!r}')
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

    public = classes.count('public')
    print(f'Kernel dependency audit passed for {n} plateau slide-failure declarations: {public} public theorems, '
          f"{classes.count('private')} private declarations, {classes.count('auxiliary')} generated auxiliaries.")
    if definitions:
        print(f'Definitions among them: {len(definitions)} ('
              + ', '.join(dotted(records[i][0]) for i in definitions) + ').')
    print('Declarations by defining module: ' + ', '.join(f'{m} {per_module[m]}' for m in sorted(per_module)) + '.')
    print('Only standard Lean foundations occur; no project-specific or proof-placeholder axioms.')
    print(f'Signatures captured for {len(starts)} public theorems.')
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
