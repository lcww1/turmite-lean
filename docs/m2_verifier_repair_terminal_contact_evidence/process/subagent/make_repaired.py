"""make_repaired.py -- Phase 1, step 2: build the repaired verifier IN SCRATCH from the baseline by exact replacements.

Usage: python3 -I make_repaired.py <baseline verify_parity.sh> <output script> <output diff>
Each replacement must apply exactly once (asserted). The outputs must not exist yet (opened with mode 'x').
Prints the line counts of the unified diff and the sha256 of the output. Writes nothing else.
Replacements:
  H  header comment: line 59 ("beneath one, and must not exist yet ... Every check runs before any") becomes the
     documented rule (reservations closed at 80; R1-R3 and why; later archives protected by R2/R3).
  G  guard: the ancestor check, inserted after the loop over the reservations, before the "already exists" check.
  V1 final block: the record loop of the terminal-sliding audit validation (baseline lines 345-349).
  V2 final block: the required-target assertion (baseline line 358); the list of lines 350-357 is untouched.
"""
import difflib, hashlib, os, sys

baseline_path, out_path, diff_path = sys.argv[1:4]
text = open(baseline_path, encoding='utf-8').read()

H_OLD = ("# docs/m2_plateau_first_single_pass_evidence) or a path\n"
         "# beneath one, and must not exist yet as a file, directory or symlink. Every check runs before any\n"
         "# directory is created, anything is built or regenerated, or any evidence is written; a refusal exits 2.\n")
H_NEW = ("# docs/m2_plateau_first_single_pass_evidence) or a path\n"
         "# beneath one (these 80 reserved names stay refused even where the directory does not exist; the list is closed\n"
         "# and is not extended), must not lie at any depth beneath any other existing evidence archive, and must not exist\n"
         "# yet as a file, directory or symlink. An existing directory P strictly between docs/ and the resolved destination\n"
         "# is an existing evidence archive when (R1) it is the same directory as an existing reserved one, compared by\n"
         "# file-system identity rather than by spelling (so a spelling that differs only in letter case on a\n"
         "# case-insensitive volume is caught); (R2) its own name ends in _evidence, ignoring letter case (the naming rule\n"
         "# docs/<milestone>_evidence of every milestone archive); or (R3) it directly holds an entry named toolchain.txt\n"
         "# (the first file this script writes into every destination it accepts, so a directory that has once been a\n"
         "# destination is recognised whatever its name, whether or not its run completed). Archives completed after the\n"
         "# list was closed are protected by R2 and R3 without any edit of this script. Every check runs before any\n"
         "# directory is created, anything is built or regenerated, or any evidence is written; a refusal exits 2.\n")

G_OLD = ("               'these archives are preserved byte-for-byte')\n"
         "if os.path.lexists(joined) or os.path.lexists(resolved):\n")
G_NEW = ("               'these archives are preserved byte-for-byte')\n"
         "# Nothing is accepted beneath an existing evidence archive. The reserved names above stay refused even where the\n"
         "# directory does not exist (the list is closed at 80 entries). In addition every existing directory P strictly\n"
         "# between docs/ and the resolved destination, from the one directly under docs/ downwards, is an archive when\n"
         "# (R1) it is the same directory as an existing reserved one (file-system identity, not spelling: a letter-case\n"
         "# alias is caught), (R2) its name ends in _evidence, ignoring case (every milestone archive is\n"
         "# docs/<milestone>_evidence), or (R3) it directly holds toolchain.txt (the first file written below into every\n"
         "# accepted destination, so an earlier destination is recognised whatever its name and whether or not its run\n"
         "# completed). R2 and R3 protect archives completed after the list was closed, with no edit of the list.\n"
         "reserved = [(name, os.path.join(root, name)) for name in historical if os.path.isdir(os.path.join(root, name))]\n"
         "parts = os.path.relpath(resolved, docs).split(os.sep)\n"
         "for depth in range(1, len(parts)):\n"
         "    parent = os.path.join(docs, *parts[:depth])\n"
         "    if not os.path.isdir(parent):\n"
         "        continue\n"
         "    found = [f'R1 (the same directory as {name})' for name, path in reserved if os.path.samefile(parent, path)]\n"
         "    if parts[depth - 1].casefold().endswith('_evidence'):\n"
         "        found.append('R2 (its name ends in _evidence)')\n"
         "    if os.path.lexists(os.path.join(parent, 'toolchain.txt')):\n"
         "        found.append('R3 (it holds toolchain.txt)')\n"
         "    if found:\n"
         "        refuse(f'{dest!r} resolves to {resolved}, beneath the existing evidence archive '\n"
         "               f'{os.path.relpath(parent, root)} (recognised by {\"; \".join(found)}); '\n"
         "               'these archives are preserved byte-for-byte')\n"
         "if os.path.lexists(joined) or os.path.lexists(resolved):\n")

V1_OLD = ("for line in taudit:\n"
          "    assert re.match(r\"^'TurmiteLean\\.Highways\\.PlateauTerminalSliding\\.[^ ]+' (does not depend on any axioms|depends on axioms: \\[.*\\])$\", line), line\n"
          "    if 'depends on axioms:' in line:\n"
          "        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))\n"
          "        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line\n"
          "for name in tuple('TurmiteLean.Highways.PlateauTerminalSliding.' + n for n in ('shifted_data_iff_record', 'shifted_record_iff',\n")
V1_NEW = ("# The inventory (scripts/plateau_terminal_sliding/KernelAudit.lean) decides WHICH constants are audited: every\n"
          "# constant whose defining module lies under TurmiteLean/Highways/PlateauTerminalSliding, private and generated ones\n"
          "# included. Here (V1) every line must be one complete record; (V2) its name has no space and is a public constant\n"
          "# of the stage's namespace or a private constant of a stage module as Lean prints it, with no spelling imposed\n"
          "# after Lean's separator; (V3) a payload is parsed completely and lists only propext, Classical.choice and\n"
          "# Quot.sound, each at most once; (V4) no name occurs in two records; (V5) every required target is a record's name.\n"
          "trecord = re.compile(r\"'([^ ]+)' (?:does not depend on any axioms|depends on axioms: \\[(.*)\\])\")\n"
          "tname = re.compile(r\"TurmiteLean\\.Highways\\.PlateauTerminalSliding\\.[^ ]+\"\n"
          "                   r\"|_private\\.TurmiteLean\\.Highways\\.PlateauTerminalSliding\\.[^ ]+\\.0\\.[^ ]+\")\n"
          "tnames = set()\n"
          "for line in taudit:\n"
          "    record = trecord.fullmatch(line)\n"
          "    assert record, f'V1: not one complete audit record: {line!r}'\n"
          "    record_name, payload = record.group(1), record.group(2)\n"
          "    assert tname.fullmatch(record_name), f'V2: not a constant of the stage as Lean prints it: {line!r}'\n"
          "    if payload is not None:\n"
          "        used = payload.split(', ')\n"
          "        assert '[' not in payload and ']' not in payload, f'V3: bracket inside the payload: {line!r}'\n"
          "        assert len(used) == len(set(used)), f'V3: repeated item in the payload: {line!r}'\n"
          "        assert set(used) <= {'propext', 'Classical.choice', 'Quot.sound'}, f'V3: empty item or item outside the allowlist: {line!r}'\n"
          "    assert record_name not in tnames, f'V4: name in two records: {line!r}'\n"
          "    tnames.add(record_name)\n"
          "for name in tuple('TurmiteLean.Highways.PlateauTerminalSliding.' + n for n in ('shifted_data_iff_record', 'shifted_record_iff',\n")

V2_OLD = ("        'terminal_alternatives', 'terminal_chain_of_first', 'terminal_sliding')):\n"
          "    assert any(line.startswith(\"'\" + name + \"' \") for line in taudit), name\n"
          "print(f'Proof-source scan passed for {len(sliding)} plateau terminal-sliding Lean files.')\n")
V2_NEW = ("        'terminal_alternatives', 'terminal_chain_of_first', 'terminal_sliding')):\n"
          "    assert name in tnames, f'V5: required target missing from the audit: {name}'\n"
          "print(f'Proof-source scan passed for {len(sliding)} plateau terminal-sliding Lean files.')\n")

new = text
for label, old, rep in (('H', H_OLD, H_NEW), ('G', G_OLD, G_NEW), ('V1', V1_OLD, V1_NEW), ('V2', V2_OLD, V2_NEW)):
    count = new.count(old)
    assert count == 1, (label, count)
    new = new.replace(old, rep)
    print(f'replacement {label}: applied exactly once')

with open(out_path, 'x', encoding='utf-8') as f:
    f.write(new)
os.chmod(out_path, os.stat(baseline_path).st_mode & 0o777)
diff = list(difflib.unified_diff(text.splitlines(keepends=True), new.splitlines(keepends=True),
                                 fromfile='a/scripts/verify_parity.sh', tofile='b/scripts/verify_parity.sh'))
with open(diff_path, 'x', encoding='utf-8') as f:
    f.writelines(diff)
added = sum(1 for l in diff if l.startswith('+') and not l.startswith('+++'))
removed = sum(1 for l in diff if l.startswith('-') and not l.startswith('---'))
hunks = sum(1 for l in diff if l.startswith('@@'))
print(f'baseline: {len(text.splitlines())} lines; repaired: {len(new.splitlines())} lines')
print(f'diff: {hunks} hunks, {added} lines added, {removed} lines removed')
print('sha256 repaired:', hashlib.sha256(new.encode('utf-8')).hexdigest())
