"""make_repaired_v1.py -- step 2: make A/verify_parity_repaired_v1.sh from OPEN/verify_parity_6a1e91bf.sh by four
exact replacements (each must apply exactly once), write the unified diff to A/verifier_diff_v1.txt, compile both
Python here-documents of the result, and sanity-check the new record and name patterns on the 96 reference records,
the two records Lean printed in the step-5 observation, and a few malformed lines (a quick check, not a control).
Written AFTER the observation of step 5 (runs/observe, 18:00:20-18:00:35 UTC). Frozen once run.

Usage: python3 -I make_repaired_v1.py SOURCE_SH OUT_SH OUT_DIFF REFERENCE_AUDIT
"""
import difflib, hashlib, os, re, sys

SRC, OUT, DIFF, REF = sys.argv[1:5]
assert not os.path.lexists(OUT) and not os.path.lexists(DIFF), 'outputs exist already'
src = open(SRC, encoding='utf-8').read()

OLD_HEADER = r'''# A reserved name is refused in any letter case (on a case-insensitive volume another spelling is the same name).
'''
NEW_HEADER = r'''# A path at or beneath docs/F, F being the component of the resolved destination directly beneath docs/, is also
# refused when F differs in spelling from a reserved name docs/N but F and N would name the same entry of docs/ (name
# equivalence in the directory where the name is looked up): if docs/F or docs/N exists, the file system decides (the
# same entry exactly when both lookups, made without following a final link, succeed with the same device and inode);
# if neither exists, a lookup of an existing entry of docs/ with its ASCII letters in the other case shows whether
# docs/ folds letter case (a docs/ without such an entry counts as folding), and F and N are then equivalent exactly
# when docs/ folds and they agree after Unicode case folding applied after canonical decomposition. So on a
# case-insensitive volume an equivalent spelling of a reserved name, and every path beneath it, is refused even where
# the reserved directory is absent; on a case-sensitive volume a fresh case-distinct sibling is a different name,
# protected in its own right once a run has written into it (R3; R2 too if its name ends in _evidence in any case).
'''
OLD_GUARD = r'''# A reserved name is refused in any letter case: on a case-insensitive volume another spelling is the same name,
# and where the reserved directory does not exist neither the comparison by spelling above nor R1 recognises it.
folded = os.path.relpath(resolved, root).casefold()
for name in historical:
    if folded == name.casefold() or folded.startswith(name.casefold() + os.sep):
        refuse(f'{dest!r} resolves to {resolved}, the reserved archive name {name} in another letter case or a '
               'path beneath it; these archives are preserved byte-for-byte')
'''
NEW_GUARD = r'''# Name equivalence in docs/, the directory where F, the component of the resolved destination directly beneath docs/,
# is looked up: a reserved name docs/N spelled differently from F reserves docs/F and every path beneath it when F and
# N would name the same entry of docs/. If docs/F or docs/N exists (lstat: no final link followed), the file system
# answers: the same entry exactly when both lookups succeed with the same device and inode. If neither exists, docs/ is
# probed once: the first entry of docs/ (sorted) whose name holds an ASCII letter is looked up with the case of those
# letters swapped, and docs/ folds letter case exactly when that lookup finds the same entry; a docs/ holding no such
# entry (or that cannot be listed) is treated as folding, which protects. On a folding docs/ F and N are equivalent
# exactly when they agree after canonical decomposition (NFD) followed by Unicode case folding (casefold), a comparison
# that can only over-protect; on a non-folding docs/ they are different names. Only lookups are made (lstat, listdir).
import unicodedata
first = os.path.relpath(resolved, docs).split(os.sep)[0]
def entry(name):
    try:
        st = os.lstat(os.path.join(docs, name))
    except OSError:
        return None
    return (st.st_dev, st.st_ino)
def docs_folds():
    try:
        listed = sorted(os.listdir(docs))
    except OSError:
        return True
    for name in listed:
        probe = ''.join(c.lower() if 'A' <= c <= 'Z' else c.upper() if 'a' <= c <= 'z' else c for c in name)
        if probe != name and entry(name) is not None:
            return entry(probe) == entry(name)
    return True
here, folds = entry(first), None
for name in historical:
    other = name[len('docs/'):]
    if other == first:
        continue
    there = entry(other)
    if here is not None or there is not None:
        same = here is not None and here == there
    else:
        folds = docs_folds() if folds is None else folds
        same = folds and (unicodedata.normalize('NFD', first).casefold()
                          == unicodedata.normalize('NFD', other).casefold())
    if same:
        refuse(f'{dest!r} resolves to {resolved}, at or beneath docs/{first}, which would name the same entry of docs/ '
               f'as the reserved archive name {name} (name equivalence in docs/); these archives are preserved '
               'byte-for-byte')
'''
OLD_AUDIT = r'''# The inventory (scripts/plateau_terminal_sliding/KernelAudit.lean) decides WHICH constants are audited: every
# constant whose defining module lies under TurmiteLean/Highways/PlateauTerminalSliding, private and generated ones
# included. Here (V1) every line must be one complete record; (V2) its name has no space and is a public constant
# of the stage's namespace or a private constant of a stage module as Lean prints it, with no spelling imposed
# after Lean's separator; (V3) a payload is parsed completely and lists only propext, Classical.choice and
# Quot.sound, each at most once; (V4) no name occurs in two records; (V5) every required target is a record's name.
trecord = re.compile(r"'([^ ]+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])")
tname = re.compile(r"TurmiteLean\.Highways\.PlateauTerminalSliding\.[^ ]+"
                   r"|_private\.TurmiteLean\.Highways\.PlateauTerminalSliding\.[^ ]+\.0\.[^ ]+")
'''
NEW_AUDIT = r'''# The inventory (scripts/plateau_terminal_sliding/KernelAudit.lean) alone decides WHICH constants are audited: every
# constant whose defining module lies under TurmiteLean/Highways/PlateauTerminalSliding, private and generated ones
# included; no test of a name's spelling decides membership. Here, the inventory being not empty, (V1) every line must
# be one complete record, the whole line: a quote, the name, a quote, one space and a status, nothing before, between
# or after; (V2) the name is read in full as Lean prints it and is the record's identity: any characters, with white
# space only inside an escaped identifier (between the guillemets U+00AB and U+00BB), never empty; (V3) a payload is
# parsed completely and lists only propext, Classical.choice and Quot.sound, each at most once; (V4) no name occurs
# in two records; (V5) every required target is a record's name.
trecord = re.compile(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])")
tname = re.compile(r"(?:«[^»]*»|[^\s«])+")
'''
OLD_V2 = r'''    assert tname.fullmatch(record_name), f'V2: not a constant of the stage as Lean prints it: {line!r}'
'''
NEW_V2 = r'''    assert tname.fullmatch(record_name), f'V2: not a name as Lean prints it (white space only inside an escaped identifier): {line!r}'
'''

text = src
for label, old, new in (('header line 70', OLD_HEADER, NEW_HEADER), ('guard lines 187-193', OLD_GUARD, NEW_GUARD),
                        ('audit comment and patterns 385-393', OLD_AUDIT, NEW_AUDIT), ('V2 test line 399', OLD_V2, NEW_V2)):
    n = text.count(old)
    assert n == 1, f'{label}: the old text occurs {n} times'
    text = text.replace(old, new, 1)
    assert text.count(new) == 1, f'{label}: the new text occurs {text.count(new)} times'
    print(f'replacement applied exactly once: {label} ({old.count(chr(10))} lines -> {new.count(chr(10))} lines)')
with open(OUT, 'x', encoding='utf-8') as f:
    f.write(text)
a, b = src.splitlines(keepends=True), text.splitlines(keepends=True)
diff = list(difflib.unified_diff(a, b, 'a/scripts/verify_parity.sh (6a1e91bf)', 'b/scripts/verify_parity.sh (repaired v1)'))
with open(DIFF, 'x', encoding='utf-8') as f:
    f.writelines(diff)
added = sum(1 for l in diff if l.startswith('+') and not l.startswith('+++'))
removed = sum(1 for l in diff if l.startswith('-') and not l.startswith('---'))
print(f'{OUT}: {len(b)} lines, sha256 {hashlib.sha256(text.encode()).hexdigest()}')
print(f'{DIFF}: {added} lines added, {removed} removed')
nonascii = [i for i, l in enumerate(b, 1) if any(ord(c) > 127 for c in l)]
print(f'lines holding non-ASCII characters in the result: {nonascii} (the baseline: line 20 only)')

# both Python here-documents compile
lines = text.split('\n')
for opener in ('RESOLVED=$(python3 - "$ROOT" "$EVIDENCE" <<\'PY\'', 'EVIDENCE="$EVIDENCE" python3 - <<\'PY\''):
    starts = [i for i, l in enumerate(lines) if l == opener]
    assert len(starts) == 1, opener
    end = lines.index('PY', starts[0] + 1)
    compile('\n'.join(lines[starts[0] + 1:end]) + '\n', opener, 'exec')
    print(f'here-document compiles: {opener!r} (lines {starts[0] + 2}-{end})')

# quick sanity check of the new patterns (NOT a control; the controls run the real entry point and blocks)
trecord = re.compile(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])")
tname = re.compile(r"(?:«[^»]*»|[^\s«])+")
observed = ["'PaperReview.ordinaryName' does not depend on any axioms",
            "'_private.TurmiteLean.Highways.PlateauTerminalSliding.Terminal.0.TurmiteLean.Highways.PlateauTerminalSliding."
            "«review anchor»' does not depend on any axioms"]
ref = open(REF, encoding='utf-8').read().splitlines()


def accepted(line):
    m = trecord.fullmatch(line)
    return bool(m and tname.fullmatch(m.group(1)))


assert len(ref) == 96 and all(accepted(l) for l in ref + observed)
names = [trecord.fullmatch(l).group(1) for l in observed]
assert names == ['PaperReview.ordinaryName', '_private.TurmiteLean.Highways.PlateauTerminalSliding.Terminal.0.'
                 'TurmiteLean.Highways.PlateauTerminalSliding.«review anchor»'], names
bad = [observed[1] + ' trailing', observed[1][:observed[1].index("' ") + 1], observed[1].replace('«', '').replace('»', ''),
       "'PaperReview.ordinary Name' does not depend on any axioms", '', "'' does not depend on any axioms",
       " 'PaperReview.ordinaryName' does not depend on any axioms", "'PaperReview.ordinaryName'  does not depend on any axioms"]
assert not any(accepted(l) for l in bad), [l for l in bad if accepted(l)]
print(f'pattern sanity check: the 96 reference records and the 2 observed records accepted (names read in full); '
      f'{len(bad)} malformed lines rejected')
