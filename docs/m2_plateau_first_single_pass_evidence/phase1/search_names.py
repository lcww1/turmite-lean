# Search the named (non-closed) Lean files for declarations whose name equals one of the planned new names.
# Reads file names one by one from OPEN/lean_files_no_replay.txt (rule 7); the repository is the working directory.
import re
import sys

LIST = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/fsp_inputs_open/lean_files_no_replay.txt"
REPO = "/Users/liamwelsh/Claude/turmite-lean/"

names = sys.argv[1:]
with open(LIST) as f:
    files = [line.strip() for line in f if line.strip()]

pat = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s(:{\[]+)")
hits = 0
for rel in files:
    with open(REPO + rel, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            m = pat.match(line)
            if not m:
                continue
            decl = m.group(2)
            last = decl.split(".")[-1]
            for name in names:
                if decl == name or last == name:
                    print(f"{rel}:{n}: {line.rstrip()}")
                    hits += 1
print(f"files searched: {len(files)}; hits: {hits}")
