"""make_repaired_v1.py -- step 4 of the Phase 1 brief (kie). Builds, from the parent files in kie_inputs_open/,
  A/verify_parity_repaired_v1.sh   (from verify_parity_06fc1f00.sh)
  A/KernelAudit_repaired_v1.lean   (from KernelAudit_06fc1f00.lean)
by exact line-range replacements: each edit names the 1-based line range it replaces and the exact text of its first
and last line; it is applied once, after checking that the range's text occurs exactly once in the parent. Edits are
applied from the bottom up so that every range refers to the parent's own numbering. Then it writes the unified diffs
A/verifier_diff_v1.txt and A/kernelaudit_diff_v1.txt (diff -u) and checks that every added line is ASCII except the
arrow U+2190 that the parent inventory already uses (built here from its code point). Every output is opened with
mode 'x' (never overwritten). This script is ASCII.
"""
import hashlib, os, subprocess, sys

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
OPEN = os.path.join(os.path.dirname(A), 'kie_inputs_open')
V = 'v1'
ARROW = chr(0x2190)


def apply(parent_text, edits):
    lines = parent_text.split('\n')
    assert lines[-1] == '', 'the parent does not end with LF'
    for first, last, first_text, last_text, new in sorted(edits, key=lambda e: -e[0]):
        assert lines[first - 1] == first_text, (first, lines[first - 1])
        assert lines[last - 1] == last_text, (last, lines[last - 1])
        block = '\n'.join(lines[first - 1:last]) + '\n'
        assert parent_text.count(block) == 1, (first, last, parent_text.count(block))
        # a replacement ending with LF ends with an empty line (the KernelAudit edit of lines 2-3 keeps line 3 blank)
        lines[first - 1:last] = new.split('\n')
    return '\n'.join(lines)


# ------------------------------------------------------------------------------------------- the verifier
VERIFIER_EDITS = []

VERIFIER_EDITS.append((70, 79,
    '# A path at or beneath docs/F, F being the component of the resolved destination directly beneath docs/, is also',
    '# protected in its own right once a run has written into it (R3; R2 too if its name ends in _evidence in any case).',
    """# A path at or beneath docs/F, F being the component of the resolved destination directly beneath docs/, is also
# refused when F differs in spelling from a reserved name docs/N but F and N would name the same entry of docs/ (name
# equivalence in the directory where the name is looked up). If docs/F or docs/N exists, the file system decides: the
# same entry exactly when both lookups, made without following a final link, succeed with the same device and inode.
# If neither exists, the case mode of docs/ decides, established by read-only queries alone (no entry is created):
# (E1) on Darwin, pathconf of the resolved docs/ with _PC_CASE_SENSITIVE (the key os.pathconf_names['PC_CASE_SENSITIVE']
# where the host Python has it, else 11, the value in the SDK's sys/unistd.h): a result > 0 means case-sensitive,
# exactly 0 case-insensitive, and an error, a negative or any other result does not establish the mode (another
# platform makes no such query: 11 means something else there); (E2) otherwise, the documented read-only fallback: the
# first entry of docs/ (sorted) whose name holds an ASCII letter is looked up with those letters in the other case, the
# same entry meaning case-insensitive and any other answer case-sensitive, while a docs/ that cannot be listed or holds
# no such entry leaves the mode unknown; (E3) case-sensitive: F and N are different names; case-insensitive: they are
# equivalent exactly when they agree after Unicode case folding applied after canonical decomposition; unknown: that
# same comparison decides, so an ambiguous spelling of a reserved name is refused, and the refusal says that the case
# mode of docs/ could not be established. So on a case-insensitive volume an equivalent spelling of a reserved name,
# and every path beneath it, is refused even where the reserved directory is absent; on a case-sensitive volume a
# fresh case-distinct sibling is a different name, protected in its own right once a run has written into it (R3; R2
# too if its name ends in _evidence in any case); an unrelated fresh destination is accepted in every mode."""))

VERIFIER_EDITS.append((103, 103,
    '# plateau_terminal_sliding_theorem_statements.txt); the scan and the audit checks cover them as well.',
    '# plateau_terminal_sliding_theorem_statements.txt); the scan and the audit checks cover them as well.',
    """# plateau_terminal_sliding_theorem_statements.txt); the scan and the audit checks cover them as well.
# The same traversal of that audit writes, to the path that TURMITE_LEAN_KERNEL_IDENTITIES passes to it, the identity
# stream plateau_terminal_sliding_kernel_identities.txt (a new file, distinct from the thirteen historical outputs):
# every audited declaration and every dependency as its Lean.Name components, with the text of each record. The
# stage's audit checks read identities, never display text: the stream complete and well framed, the declarations
# distinct, every dependency one of propext, Classical.choice and Quot.sound, the 28 required targets present, and the
# transcript byte for byte the records' texts."""))

VERIFIER_EDITS.append((196, 238,
    '# Name equivalence in docs/, the directory where F, the component of the resolved destination directly beneath docs/,',
    "               'byte-for-byte')",
    """# Name equivalence in docs/, the directory where F, the component of the resolved destination directly beneath docs/,
# is looked up: a reserved name docs/N spelled differently from F reserves docs/F and every path beneath it when F and
# N would name the same entry of docs/. If docs/F or docs/N exists (lstat: no final link followed), the file system
# answers: the same entry exactly when both lookups succeed with the same device and inode. If neither exists, the case
# mode of docs/ answers, established once and by read-only queries only: (E1) on Darwin, os.pathconf of the resolved
# docs/ with _PC_CASE_SENSITIVE (os.pathconf_names['PC_CASE_SENSITIVE'] where the host Python has the key, otherwise
# 11, its value in the SDK's sys/unistd.h): > 0 is case-sensitive, exactly 0 case-insensitive; an OSError, a negative
# or any other result establishes nothing (no such query on any other platform, where 11 means something else).
# (E2) The documented read-only fallback: the first entry of docs/ (sorted) whose name holds an ASCII letter is looked
# up with the case of those letters swapped; the same entry means case-insensitive, any other answer case-sensitive; a
# docs/ that cannot be listed or holds no such entry leaves the mode unknown. (E3) Case-sensitive: F and N are
# different names. Case-insensitive: they are the same entry exactly when they agree after canonical decomposition
# (NFD) followed by Unicode case folding (casefold), a comparison that can only over-protect. Unknown: the same
# comparison protects -- F is refused exactly when it agrees with N after NFD and casefold, and the refusal says that
# the case mode of docs/ could not be established -- while unrelated fresh destinations stay accepted. Only lookups and
# queries are made (pathconf, lstat, listdir); no probe entry is created.
import unicodedata
first = os.path.relpath(resolved, docs).split(os.sep)[0]
def entry(name):
    try:
        st = os.lstat(os.path.join(docs, name))
    except OSError:
        return None
    return (st.st_dev, st.st_ino)
def docs_case_mode():
    if sys.platform == 'darwin':
        try:
            answer = os.pathconf(os.path.realpath(docs), os.pathconf_names.get('PC_CASE_SENSITIVE', 11))
        except (OSError, ValueError, TypeError, AttributeError):
            answer = None
        if type(answer) is int and answer > 0:
            return 'sensitive'
        if type(answer) is int and answer == 0:
            return 'insensitive'
    try:
        listed = sorted(os.listdir(docs))
    except OSError:
        return 'unknown'
    for name in listed:
        probe = ''.join(c.lower() if 'A' <= c <= 'Z' else c.upper() if 'a' <= c <= 'z' else c for c in name)
        if probe != name and entry(name) is not None:
            return 'insensitive' if entry(probe) == entry(name) else 'sensitive'
    return 'unknown'
here, mode = entry(first), None
for name in historical:
    other = name[len('docs/'):]
    if other == first:
        continue
    there = entry(other)
    unknown = False
    if here is not None or there is not None:
        same = here is not None and here == there
    else:
        mode = docs_case_mode() if mode is None else mode
        unknown = mode == 'unknown'
        same = mode != 'sensitive' and (unicodedata.normalize('NFD', first).casefold()
                                         == unicodedata.normalize('NFD', other).casefold())
    if same and unknown:
        refuse(f'{dest!r} resolves to {resolved}, at or beneath docs/{first}, which may name the same entry of docs/ as '
               f'the reserved archive name {name} (name equivalence in docs/: the case mode of docs/ could not be '
               'established, and the two spellings agree after case folding); these archives are preserved '
               'byte-for-byte')
    if same:
        refuse(f'{dest!r} resolves to {resolved}, at or beneath docs/{first}, which would name the same entry of docs/ '
               f'as the reserved archive name {name} (name equivalence in docs/); these archives are preserved '
               'byte-for-byte')"""))

VERIFIER_EDITS.append((295, 295,
    'lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > "$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt"',
    'lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > "$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt"',
    'TURMITE_LEAN_KERNEL_IDENTITIES="$EVIDENCE/plateau_terminal_sliding_kernel_identities.txt" lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > "$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt"'))

VERIFIER_EDITS.append((428, 463,
    "taudit = Path(os.environ['EVIDENCE'] + '/plateau_terminal_sliding_kernel_axiom_audit.txt').read_text().splitlines()",
    "print(f'Kernel dependency audit passed for {len(taudit)} plateau terminal-sliding declarations.')",
    """# The inventory (scripts/plateau_terminal_sliding/KernelAudit.lean) alone decides WHICH constants are audited: every
# constant whose defining module lies under TurmiteLean/Highways/PlateauTerminalSliding, private and generated ones
# included; no test of a name's spelling decides membership. Its one traversal prints the transcript and writes the
# identity stream plateau_terminal_sliding_kernel_identities.txt; both are read here as bytes, and no name is ever read
# out of display text. In the stream a name is k followed by its k components, root first, each /s: and the lower-case
# hex of the UTF-8 bytes of a string or /n: and the decimal of a number; an identity is the decoded tuple of typed
# components. (V1) The stream is well formed and complete: printable ASCII and LF only, LF-terminated, no empty line;
# the header with N >= 1; N records `D i NAME d DEP_1 ... DEP_d TEXT` with i = 0 ... N-1 in order and d + 5 fields;
# every field fully matching its grammar (decimals without leading zeros, lower-case hex of whole bytes that is valid
# UTF-8, exactly k components); the trailer `end N SUM_d SUM_TEXT_BYTES` with the true totals, nothing after it.
# (V2) The declaration identities are pairwise different. (V3) Every dependency is exactly one of the foundation
# identities propext, Classical.choice and Quot.sound, none twice in a record. (V4) Each required target, the identity
# of the string components TurmiteLean, Highways, PlateauTerminalSliding and its short name, is a record's identity.
# (V5) The transcript's bytes are exactly the records' texts in stream order, each followed by one LF (lean prints an
# information message bare and appends an LF to a text that does not end with one, as no text that passes V6 does).
# (V6) Each text begins with a quote and ends with the status that its dependency fields determine.
tstream_path = os.environ['EVIDENCE'] + '/plateau_terminal_sliding_kernel_identities.txt'
assert os.path.isfile(tstream_path), f'V1: the identity stream {tstream_path} was not written'
tstream = Path(tstream_path).read_bytes()
ttranscript = Path(os.environ['EVIDENCE'] + '/plateau_terminal_sliding_kernel_axiom_audit.txt').read_bytes()
def tcount(field, what):
    assert re.fullmatch(r'0|[1-9][0-9]{0,17}', field), f'V1: {what} is not a decimal without leading zeros: {field!r}'
    return int(field)
def ttext(field, what, nonempty=False):
    assert re.fullmatch(r'(?:[0-9a-f]{2})+' if nonempty else r'(?:[0-9a-f]{2})*', field), \\
        f'V1: {what} is not lower-case hexadecimal of whole bytes: {field!r}'
    try:
        return bytes.fromhex(field).decode('utf-8')
    except UnicodeDecodeError:
        raise AssertionError(f'V1: {what} is not valid UTF-8: {field!r}')
def tidentity(field, what):
    parts = field.split('/')
    k = tcount(parts[0], f'the component count of {what}')
    assert len(parts) == k + 1, f'V1: {what} does not hold exactly its {k} components: {field!r}'
    identity = []
    for part in parts[1:]:
        if part.startswith('s:'):
            identity.append(('s', ttext(part[2:], f'a string component of {what}')))
        else:
            assert part.startswith('n:') and re.fullmatch(r'0|[1-9][0-9]*', part[2:]), \\
                f'V1: {what} holds a component that is neither s:HEX nor n:DECIMAL: {part!r}'
            identity.append(('n', part[2:]))
    return tuple(identity)
assert re.fullmatch(rb'[ -~\\n]*', tstream), 'V1: the identity stream holds a byte that is not printable ASCII or LF'
assert tstream.endswith(b'\\n'), 'V1: the identity stream does not end with an LF'
tlines = tstream[:-1].decode('ascii').split('\\n')
assert all(tlines), 'V1: the identity stream holds an empty line'
theader = re.fullmatch(r'turmite-lean-kernel-identities 1 plateau_terminal_sliding (\\S+)', tlines[0])
assert theader, f'V1: not the header of a terminal-sliding identity stream: {tlines[0]!r}'
tn = tcount(theader.group(1), 'the record count of the header')
assert tn >= 1, 'V1: Empty plateau terminal-sliding kernel dependency audit: the stream holds no record'
ttrailer = re.fullmatch(r'end (\\S+) (\\S+) (\\S+)', tlines[-1])
assert len(tlines) >= 2 and ttrailer, f'V1: the last line of the identity stream is not its trailer: {tlines[-1]!r}'
assert len(tlines) == tn + 2, f'V1: the stream holds {len(tlines) - 2} lines between header and trailer, not N = {tn}'
trecords = []
for i, line in enumerate(tlines[1:-1]):
    fields = line.split(' ')
    assert len(fields) >= 5 and fields[0] == 'D', f'V1: not a record line: {line!r}'
    assert tcount(fields[1], 'a record index') == i, f'V1: record {i} carries the index {fields[1]!r}: {line!r}'
    declared = tidentity(fields[2], f'the name of record {i}')
    d = tcount(fields[3], f'the dependency count of record {i}')
    assert len(fields) == d + 5, f'V1: record {i} holds {len(fields)} fields, not d + 5 = {d + 5}: {line!r}'
    used = [tidentity(f, f'dependency {j + 1} of record {i}') for j, f in enumerate(fields[4:4 + d])]
    trecords.append((declared, used, ttext(fields[-1], f'the text of record {i}', nonempty=True)))
assert (tcount(ttrailer.group(1), 'the record count of the trailer') == tn
        and tcount(ttrailer.group(2), 'the dependency total of the trailer') == sum(len(u) for _, u, _ in trecords)
        and tcount(ttrailer.group(3), 'the text total of the trailer')
        == sum(len(t.encode('utf-8')) for _, _, t in trecords)), f'V1: the trailer does not hold the true totals: {tlines[-1]!r}'
tseen = set()
for i, (declared, used, text) in enumerate(trecords):
    assert declared not in tseen, f'V2: the declaration identity of record {i} occurs in an earlier record: {text!r}'
    tseen.add(declared)
tfoundation = {(('s', 'propext'),): 'propext', (('s', 'Classical'), ('s', 'choice')): 'Classical.choice',
               (('s', 'Quot'), ('s', 'sound')): 'Quot.sound'}
for i, (declared, used, text) in enumerate(trecords):
    assert all(u in tfoundation for u in used), \\
        f'V3: record {i} depends on an identity outside propext, Classical.choice and Quot.sound: {text!r}'
    assert len(set(used)) == len(used), f'V3: record {i} lists a dependency twice: {text!r}'
for n in ('shifted_data_iff_record', 'shifted_record_iff',
        'shifted_data_iff', 'mask_avoids_K2_iff', 'shifted_data_iff_K2', 'mask_companion_in_piDom',
        'original_mask_avoids_K2', 'contact_cell_on_companion', 'pi_witness', 'avoidance_fails_at_tau_minus_two',
        'exchange_decisions_opposite', 'F1_witness', 'F0_witness', 'shifted_data_ne_at_tau_minus_two',
        'shifted_data_ne_at_tau_minus_one', 'shifted_data_ne_at_tau', 'shifted_data_ne_at_tau_plus_one',
        'four_differences', 'three_record_differences', 'two_step_slide_iff', 'slide_requires_five',
        'returnMask_shift', 'firstSinglePass_shift', 'firstSinglePass_shift_two', 'slide_package',
        'terminal_alternatives', 'terminal_chain_of_first', 'terminal_sliding'):
    assert (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauTerminalSliding'), ('s', n)) in tseen, \\
        f'V4: required target missing from the audit: TurmiteLean.Highways.PlateauTerminalSliding.{n}'
trendered = b''.join(text.encode('utf-8') + b'\\n' for _, _, text in trecords)
toffset = next((k for k, (x, y) in enumerate(zip(ttranscript, trendered)) if x != y), min(len(ttranscript), len(trendered)))
assert ttranscript == trendered, (f'V5: the transcript is not, byte for byte, the records\\' texts each followed by one '
                                  f'LF: {len(ttranscript)} bytes against {len(trendered)}, first difference at byte {toffset}')
for i, (declared, used, text) in enumerate(trecords):
    status = ("' does not depend on any axioms" if not used
              else "' depends on axioms: [" + ', '.join(tfoundation[u] for u in used) + ']')
    assert text.startswith("'") and text.endswith(status) and len(text) >= len(status) + 2, \\
        f'V6: the text of record {i} does not end with the status that its dependency fields determine: {text!r}'
print(f'Proof-source scan passed for {len(sliding)} plateau terminal-sliding Lean files.')
print(f'Kernel dependency audit passed for {tn} plateau terminal-sliding declarations.')"""))

# ------------------------------------------------------------------------------------------- the inventory
KA_EDITS = []
KA_EDITS.append((2, 3, 'import Lean', '', """import Lean

-- The encoding of the identity stream written below: a name is the number of its components followed, root first, by
-- `/s:` and the lower-case hexadecimal of the UTF-8 bytes of each string component or `/n:` and the decimal of each
-- numeric one (`0` alone is the anonymous name), so that no character of a name can reach a separator of the stream.
def kernelIdentityHex (s : String) : String :=
  String.join (s.toUTF8.data.toList.map fun b =>
    String.ofList (if b.toNat < 16 then '0' :: Nat.toDigits 16 b.toNat else Nat.toDigits 16 b.toNat))

def kernelIdentityComponents : Lean.Name -> List String
  | .anonymous => []
  | .str p s => kernelIdentityComponents p ++ ["s:" ++ kernelIdentityHex s]
  | .num p n => kernelIdentityComponents p ++ ["n:" ++ toString n]

def kernelIdentity (n : Lean.Name) : String :=
  String.intercalate "/" (toString (kernelIdentityComponents n).length :: kernelIdentityComponents n)
"""))
KA_EDITS.append((6, 6, '-- declaration in those modules aborts the audit.', '-- declaration in those modules aborts the audit.',
    """-- declaration in those modules aborts the audit.
-- One traversal, in the order of Name.toString with Name.lt deciding between different names that print alike, builds
-- each record's text once and logs exactly that text (the human-readable transcript: lean prints it with one LF) and,
-- when TURMITE_LEAN_KERNEL_IDENTITIES names a file, writes there the identity stream that scripts/verify_parity.sh
-- checks: `turmite-lean-kernel-identities 1 plateau_terminal_sliding N`, then for i = 0 ... N-1 the record
-- `D i NAME d DEP_1 ... DEP_d TEXT` (the declaration, its d dependencies in the order Name.lt as collectAxioms found
-- them, and the hexadecimal of the record's text), then `end N SUM_d SUM_TEXT_BYTES`. Beyond the abort above, this
-- script judges nothing: the verifier checks the stream, every identity and the transcript's bytes."""))
KA_EDITS.append((15, 15,
    '  let names := names.toArray.qsort (fun a b => a.toString < b.toString)',
    '  let names := names.toArray.qsort (fun a b => a.toString < b.toString)',
    """  let names := names.toArray.qsort (fun a b => decide (a.toString < b.toString) || (a.toString == b.toString && Name.lt a b))
  let mut records : Array String := #[]
  let mut dependencyTotal := 0
  let mut textTotal := 0"""))
KA_EDITS.append((20, 24,
    '    if used.isEmpty then',
    '      logInfo m!"\'{name}\' depends on axioms: [{dependencies}]"',
    """    let used := used.qsort Name.lt
    let text := if used.isEmpty then "'" ++ name.toString ++ "' does not depend on any axioms"
      else "'" ++ name.toString ++ "' depends on axioms: [" ++ String.intercalate ", " (used.map Name.toString).toList ++ "]"
    logInfo text
    records := records.push (String.intercalate " " (["D", toString records.size, kernelIdentity name,
      toString used.size] ++ (used.map kernelIdentity).toList ++ [kernelIdentityHex text]))
    dependencyTotal := dependencyTotal + used.size
    textTotal := textTotal + text.toUTF8.size
  if let some path """ + ARROW + """ IO.getEnv "TURMITE_LEAN_KERNEL_IDENTITIES" then
    IO.FS.writeFile path (String.intercalate "\\n" ([s!"turmite-lean-kernel-identities 1 plateau_terminal_sliding {records.size}"]
      ++ records.toList ++ [s!"end {records.size} {dependencyTotal} {textTotal}"]) ++ "\\n")"""))


def build(parent_name, out_name, diff_name, edits, label):
    parent_path = os.path.join(OPEN, parent_name)
    parent = open(parent_path, 'rb').read().decode('utf-8')
    new = apply(parent, edits)
    out_path = os.path.join(A, out_name)
    with open(out_path, 'xb') as f:
        f.write(new.encode('utf-8'))
    r = subprocess.run(['diff', '-u', '--label', f'parent/{parent_name}', '--label', f'repaired/{out_name}', parent_path,
                        out_path], capture_output=True)
    assert r.returncode == 1, r
    with open(os.path.join(A, diff_name), 'xb') as f:
        f.write(r.stdout)
    body = r.stdout.decode('utf-8').split('\n')
    added = [l[1:] for l in body if l.startswith('+') and not l.startswith('+++')]
    removed = [l[1:] for l in body if l.startswith('-') and not l.startswith('---')]
    bad = [l for l in added if any(ord(c) > 0x7e or (ord(c) < 0x20) for c in l.replace(ARROW, ''))]
    hunks = sum(1 for l in body if l.startswith('@@'))
    data = new.encode('utf-8')
    print(f'{label}: {out_path}  sha256 {hashlib.sha256(data).hexdigest()}  lines {data.count(b"\n")}  '
          f'bytes {len(data)}')
    print(f'  diff {os.path.join(A, diff_name)}: {hunks} hunks, {len(added)} lines added, {len(removed)} removed; '
          f'added lines with a character outside printable ASCII (U+2190 excepted): {len(bad)}; '
          f'U+2190 in added lines: {sum(l.count(ARROW) for l in added)}')
    non_ascii_lines = [i + 1 for i, l in enumerate(new.split('\n')) if any(ord(c) > 0x7e for c in l)]
    print(f'  lines holding a non-ASCII character in the result: {non_ascii_lines}')
    return bad


bad = build('verify_parity_06fc1f00.sh', f'verify_parity_repaired_{V}.sh', f'verifier_diff_{V}.txt', VERIFIER_EDITS,
            'verifier')
bad += build('KernelAudit_06fc1f00.lean', f'KernelAudit_repaired_{V}.lean', f'kernelaudit_diff_{V}.txt', KA_EDITS,
             'inventory')
sys.exit(1 if bad else 0)
