# pretest_generator_parse.py — M2 plateau terminal-sliding milestone, Phase 2, step 1(b) pre-test (writes nothing,
# starts no process). After docs/m2_plateau_first_single_pass_evidence/pretest_generator_parse.py (a read-only model).
# Applies the staged generator's declaration regex and scope parsing, copied verbatim from
# A/staging/generate_plateau_terminal_sliding_statement_checks.py (the copy is asserted to be the staged text), to the
# four FINAL modules, and compares the names with the Phase 1 list of public declarations (A/conform_manifest.txt) and
# with the Phase 1 inventory's non-generated names (A/inventory_out_final.txt). Run: python3 -I pretest_generator_parse.py
from pathlib import Path
import re

A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/pts"
root = Path("/Users/liamwelsh/Claude/turmite-lean")
P = "TurmiteLean.Highways.PlateauTerminalSliding."

staged = open(A + "/staging/generate_plateau_terminal_sliding_statement_checks.py", encoding="utf-8").read()
regex_block = (
    'declaration = re.compile(\n'
    '    r"^(?:@\\[[^\\]]*\\]\\s*)?(?:noncomputable\\s+)?"\n'
    '    r"(?:def|theorem|abbrev|structure|inductive|instance)\\s+([\\w.\']+)"\n'
    ')\n'
)
assert regex_block in staged, "the regex block below is not the staged one"
scope_block = (
    '        namespace = re.match(r"^namespace\\s+([\\w.]+)\\s*$", line)\n'
    '        section = re.match(r"^section(?:\\s+([\\w.]+))?\\s*$", line)\n'
    '        ending = re.match(r"^end(?:\\s+[\\w.]+)?\\s*$", line)\n'
)
assert scope_block in staged, "the scope regexes below are not the staged ones"
declaration = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?"
    r"(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)"
)
names = []
per_module = {}
for path in sorted((root / "TurmiteLean/Highways/PlateauTerminalSliding").glob("*.lean")):
    scopes = []
    count = 0
    for line in path.read_text().splitlines():
        namespace = re.match(r"^namespace\s+([\w.]+)\s*$", line)
        section = re.match(r"^section(?:\s+([\w.]+))?\s*$", line)
        ending = re.match(r"^end(?:\s+[\w.]+)?\s*$", line)
        if namespace:
            scopes.append(("namespace", namespace.group(1)))
        elif section:
            scopes.append(("section", section.group(1)))
        elif ending:
            assert scopes, (path, line)
            scopes.pop()
        elif match := declaration.match(line):
            namespaces = [name for kind, name in scopes if kind == "namespace"]
            names.append(".".join([*namespaces, match.group(1)]))
            count += 1
    assert not scopes, path
    per_module[path.name] = count
assert len(names) == len(set(names))
phase1 = []
for line in open(A + "/conform_manifest.txt", encoding="utf-8"):
    m = re.match(r"^module (\w+): (\d+) declarations: (.*)$", line.strip())
    if m:
        decls = [d.split(" ")[-1] for d in m.group(3).split(", ")]
        assert len(decls) == int(m.group(2))
        phase1 += [P + d for d in decls]
inv = [l.split(" | ")[1] for l in open(A + "/inventory_out_final.txt", encoding="utf-8") if l.startswith("const | ")]
inv_named = [n for n in inv if "._" not in n]
print("generator parse:", len(names), "names; per module:", per_module)
print("Phase 1 list (conform_manifest.txt):", len(phase1), "names; Phase 1 inventory without generated names:",
      len(inv_named))
print("equal as sets (parse vs Phase 1 list):", set(names) == set(phase1))
print("equal as sets (parse vs inventory without generated names):", set(names) == set(inv_named))
print("only in the generator parse:", sorted(set(names) - set(phase1)))
print("only in the Phase 1 list:", sorted(set(phase1) - set(names)))
print("private declarations in the modules (lines beginning 'private '):",
      sum(1 for p in (root / "TurmiteLean/Highways/PlateauTerminalSliding").glob("*.lean")
          for l in p.read_text().splitlines() if l.startswith("private ")))
