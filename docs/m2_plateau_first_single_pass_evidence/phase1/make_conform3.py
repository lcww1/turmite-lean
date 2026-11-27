# Version 3 of the conformance generator: version 2 with new output names (conform3.lean, decls_public3.txt), for the final sources.
# Generates A/conform3.lean from OPEN/targets_fixed.lean (propositions copied verbatim) and the four new modules
# (public declaration names, parsed OUTSIDE comments). Reads only: the targets file and the four new modules.
# Writes only: A/conform3.lean, A/decls_public3.txt.
import re

SP = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad"
A = SP + "/fsp"
TARGETS = SP + "/fsp_inputs_open/targets_fixed.lean"
MODDIR = "/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauFirstContact/"
MODULES = ["LocalLaws", "Contact", "StoppedShadow", "Bounds"]

with open(TARGETS, encoding="utf-8") as f:
    lines = f.read().split("\n")

blocks = []
i = 0
while i < len(lines):
    line = lines[i]
    if line.startswith("#check ("):
        m = re.match(r"^-- (\S+) (\S+)$", lines[i - 1])
        assert m, ("no id comment before #check at line", i + 1)
        tid, name = m.group(1), m.group(2)
        block = [line]
        j = i
        while not lines[j].rstrip().endswith(": Prop)"):
            j += 1
            block.append(lines[j])
        blocks.append((tid, name, block))
        i = j + 1
    else:
        i += 1

expected_ids = ["L1", "L2", "L3", "C1", "C2", "C3", "C4", "C5", "C6", "C7",
                "S1", "S2", "S3", "S4", "S5", "S6", "S7", "S8", "S9", "S10", "S11",
                "B1", "B2", "B3", "B4", "B5", "B6", "B7", "B8", "B9"]
assert [b[0] for b in blocks] == expected_ids, [b[0] for b in blocks]


def code_lines(path):
    """Yield (line number, line) for the lines outside block comments and with line comments removed."""
    depth = 0
    with open(path, encoding="utf-8") as f:
        for n, raw in enumerate(f, 1):
            out = []
            k = 0
            s = raw.rstrip("\n")
            while k < len(s):
                if s.startswith("/-", k):
                    depth += 1
                    k += 2
                elif depth > 0 and s.startswith("-/", k):
                    depth -= 1
                    k += 2
                elif depth == 0 and s.startswith("--", k):
                    break
                else:
                    if depth == 0:
                        out.append(s[k])
                    k += 1
            yield n, "".join(out)


decl_pat = re.compile(r"^(theorem|def|noncomputable def|abbrev|lemma|instance|structure|inductive)\s+(\S+)")
decls = []
for mod in MODULES:
    for n, l in code_lines(MODDIR + mod + ".lean"):
        m = decl_pat.match(l)
        if m:
            decls.append((mod, m.group(1), m.group(2), n))

out = []
out.append("import TurmiteLean.Highways.PlateauFirstContact.Bounds")
out.append("")
out.append("/-! Conformance check (scratch, not a repository file): every fixed target of the brief, copied verbatim")
out.append("from targets_fixed.lean, is the type of the named declaration; the two definitions are the reference forms. -/")
out.append("")
out.append("namespace TurmiteLean.Highways.PlateauFirstContact")
out.append("open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Plateau PlateauSeparation")
out.append("")
out.append("-- Def1, Def2: the reference forms (definitional unfolding at variable arguments)")
out.append("example (i j k : Nat) (x : Cell) :")
out.append("    SinglePass i j k x = (returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1) := rfl")
out.append("example (i j τ : Nat) :")
out.append("    FirstSinglePass i j τ = ((∃ x, SinglePass i j τ x) ∧ ∀ k, k < τ → ∀ x, ¬ SinglePass i j k x) := rfl")
out.append("")
for tid, name, block in blocks:
    out.append(f"-- {tid} {name}")
    first = block[0].replace("#check (", "example : (", 1)
    body = [first] + block[1:]
    body[-1] = body[-1] + f" := @{name}"
    out.extend(body)
    out.append("")
out.append("-- every public declaration of the four modules (definitions and helpers included)")
for mod, kind, name, n in decls:
    out.append(f"#check @{name}")
for mod, kind, name, n in decls:
    out.append(f"#print axioms {name}")
out.append("")
out.append("end TurmiteLean.Highways.PlateauFirstContact")
out.append("")

with open(A + "/conform3.lean", "w", encoding="utf-8") as f:
    f.write("\n".join(out))
with open(A + "/decls_public3.txt", "w", encoding="utf-8") as f:
    for mod, kind, name, n in decls:
        f.write(f"{mod}\t{n}\t{kind}\t{name}\n")
print("targets:", len(blocks), "examples written;", "public declarations:", len(decls))
for mod in MODULES:
    print(mod, sum(1 for d in decls if d[0] == mod))
