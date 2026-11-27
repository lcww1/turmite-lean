# Pre-test (writes nothing): apply the staged generator's declaration regex and scope parsing, copied verbatim from
# A/staging/generate_plateau_first_contact_statement_checks.py, to the four final modules, and compare the names with
# the Phase 1 list of public declarations (A/decls_public3.txt, parsed outside comments).
from pathlib import Path
import re

A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/fsp"
root = Path("/Users/liamwelsh/Claude/turmite-lean")

staged = open(A + "/staging/generate_plateau_first_contact_statement_checks.py", encoding="utf-8").read()
regex_block = (
    'declaration = re.compile(\n'
    '    r"^(?:@\\[[^\\]]*\\]\\s*)?(?:noncomputable\\s+)?"\n'
    '    r"(?:def|theorem|abbrev|structure|inductive|instance)\\s+([\\w.\']+)"\n'
    ')\n'
)
assert regex_block in staged, "the regex block below is not the staged one"
declaration = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?"
    r"(?:def|theorem|abbrev|structure|inductive|instance)\s+([\w.']+)"
)
names = []
for path in sorted((root / "TurmiteLean/Highways/PlateauFirstContact").glob("*.lean")):
    scopes = []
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
    assert not scopes, path
assert len(names) == len(set(names))
phase1 = ["TurmiteLean.Highways.PlateauFirstContact." + l.split("\t")[3].strip()
          for l in open(A + "/decls_public3.txt", encoding="utf-8") if l.strip()]
print("generator parse:", len(names), "names; Phase 1 list:", len(phase1), "names")
print("equal as sets:", set(names) == set(phase1))
print("only in the generator parse:", sorted(set(names) - set(phase1)))
print("only in the Phase 1 list:", sorted(set(phase1) - set(names)))
