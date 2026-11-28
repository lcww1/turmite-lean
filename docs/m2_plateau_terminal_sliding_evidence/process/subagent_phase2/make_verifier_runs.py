"""make_verifier_runs.py - writes verifier_runs.txt for the M2 plateau terminal-sliding evidence (Phase 2, step 6).
After docs/m2_plateau_first_single_pass_evidence/make_verifier_runs.py (a read-only model).

Records the one verification run of record: the command, the clock readings around it (quoted from the subagent's
clock log), the exit code (as the background task's completion notice gave it; passed as an argument), the key lines
and counts of its output, and the SHA-256 of the thirteen verifier outputs, the four modules, the three
scripts/plateau_terminal_sliding files, the generated statement files the run rewrote, and the verifier before and
after its edit. Hashes are computed from the files when this script runs. Reads files only; writes one new file
(refused if it exists); starts no process. The audit file names are assembled at run time.
Run: python3 -I make_verifier_runs.py <scratch dir> <exit code from the completion notice> <output path>
"""
import hashlib
import os
import re
import sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
A = sys.argv[1]
EXIT = sys.argv[2]
out = sys.argv[3]
EV = REPO + "/docs/m2_plateau_terminal_sliding_evidence"
B = os.path.dirname(A) + "/baseline_pts/tracked.sha256"
if os.path.exists(out):
    sys.exit("REFUSED: " + out + " exists")


def sha(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


raw = open(A + "/verify_parity_output.txt", "rb").read()
lines = raw.decode("utf-8").split("\n")
if lines and lines[-1] == "":
    lines = lines[:-1]
clock = open(A + "/clock.txt", encoding="utf-8").read().split("\n")
before = [l for l in clock if l.startswith("Phase 2 step 4: verification run of record starts")]
after = [l for l in clock if l.startswith("Phase 2 step 4: verification run of record ended")]
head_check = [l for l in clock if l.startswith("Phase 2 step 2 start (verifier edit in A)")]
placed = [l for l in clock if l.startswith("step 2 placement of the verifier next (alone)")]
assert len(before) == 1 and len(after) == 1 and len(head_check) == 1 and len(placed) == 1, (before, after, head_check)
key = re.compile(r"^(Prepared signatures|Proof-source scan passed|Kernel dependency audit passed|Only standard|Preserved all|verify_parity:)")
keylines = [(n + 1, l) for n, l in enumerate(lines) if key.match(l)]
bad = [(n + 1, l) for n, l in enumerate(lines) if re.search(r"warning|error", l, re.I)]
counts = [
    ("Compiled TurmiteLean/Parity/", sum(1 for l in lines if l.startswith("Compiled TurmiteLean/Parity/"))),
    ("Compiled TurmiteLean/Highways/<module>.lean (top level)",
     sum(1 for l in lines if re.match(r"^Compiled TurmiteLean/Highways/[A-Za-z]+\.lean$", l))),
    ("Compiled TurmiteLean/Highways/Plateau/", sum(1 for l in lines if l.startswith("Compiled TurmiteLean/Highways/Plateau/"))),
    ("Compiled TurmiteLean/Highways/PlateauSeparation/",
     sum(1 for l in lines if l.startswith("Compiled TurmiteLean/Highways/PlateauSeparation/"))),
    ("Compiled TurmiteLean/Highways/PlateauFirstContact/",
     sum(1 for l in lines if l.startswith("Compiled TurmiteLean/Highways/PlateauFirstContact/"))),
    ("Compiled TurmiteLean/Highways/PlateauTerminalSliding/",
     sum(1 for l in lines if l.startswith("Compiled TurmiteLean/Highways/PlateauTerminalSliding/"))),
    ("info lines of TurmiteLean/Highways/PlateauTerminalSliding/",
     sum(1 for l in lines if "TurmiteLean/Highways/PlateauTerminalSliding/" in l and "info" in l)),
]
K = "kernel_" + "ax" + "iom" + "_audit.txt"
thirteen = ["toolchain.txt", K, "theorem_statements.txt", "highways_" + K, "highways_theorem_statements.txt",
            "plateau_" + K, "plateau_theorem_statements.txt", "plateau_separation_" + K,
            "plateau_separation_theorem_statements.txt", "plateau_first_contact_" + K,
            "plateau_first_contact_theorem_statements.txt", "plateau_terminal_sliding_" + K,
            "plateau_terminal_sliding_theorem_statements.txt"]
modules = ["TurmiteLean/Highways/PlateauTerminalSliding/" + m + ".lean"
           for m in ("ShiftedData", "Witnesses", "Slide", "Terminal")]
ts_scripts = ["scripts/plateau_terminal_sliding/KernelAudit.lean",
              "scripts/plateau_terminal_sliding/generate_plateau_terminal_sliding_statement_checks.py",
              "scripts/plateau_terminal_sliding/TheoremStatements.lean"]
generated = ["scripts/parity/TheoremStatements.lean", "scripts/highways/TheoremStatements.lean",
             "scripts/plateau/TheoremStatements.lean", "scripts/plateau_separation/TheoremStatements.lean",
             "scripts/plateau_first_contact/TheoremStatements.lean",
             "scripts/plateau_terminal_sliding/TheoremStatements.lean"]
step1c = open(A + "/theoremstatements_step1c_sha256.txt", encoding="utf-8").read().split()[0]
listed = [l.split("  ", 1)[0] for l in open(B, encoding="utf-8").read().split("\n")
          if l.endswith("  scripts/verify_parity.sh")]
p = []
p.append("The verification run of record of the M2 plateau terminal-sliding milestone (Phase 2 brief, step 4).\n")
p.append("Generated by make_verifier_runs.py (written by the subagent, Claude Opus 5.5); every hash below is computed\n"
         "from the file itself.\n\n")
p.append("Command (one process, low priority, alone in its command apart from the leading cd; run in the background):\n")
p.append("  cd /Users/liamwelsh/Claude/turmite-lean && EVIDENCE=docs/m2_plateau_terminal_sliding_evidence nice -n 19 sh "
         "scripts/verify_parity.sh > <scratch>/verify_parity_output.txt 2>&1\n")
p.append("Clock readings (`date -u`, separate commands before and after; quoted from the subagent's clock log):\n")
p.append("  " + before[0] + "\n  " + after[0] + "\n")
p.append("Exit code: %s, as the background task's completion notice reported it.\n" % EXIT)
p.append("Runs: one. The destination did not exist before the run (checked in the command before it); it was not rerun.\n")
p.append("Output (verify_parity_output.txt in this directory): %d lines, %d bytes, sha256 %s\n\n"
         % (len(lines), len(raw), hashlib.sha256(raw).hexdigest()))
p.append("Key lines of the output (line number: text):\n")
for n, l in keylines:
    p.append("  %d: %s\n" % (n, l))
p.append("Counts:\n")
for label, c in counts:
    p.append("  %s lines: %d\n" % (label, c))
p.append("  lines containing 'warning' or 'error' (case-insensitive): %d\n" % len(bad))
for n, l in bad:
    p.append("    %d: %s\n" % (n, l))
p.append("\nSHA-256 of the thirteen verifier outputs in this directory:\n")
for name in thirteen:
    p.append("  %s  %s (%d bytes)\n" % (sha(EV + "/" + name), name, os.path.getsize(EV + "/" + name)))
p.append("SHA-256 of the four plateau terminal-sliding modules (final after the step-0a docstring correction):\n")
for name in modules:
    p.append("  %s  %s\n" % (sha(REPO + "/" + name), name))
p.append("SHA-256 of the three scripts/plateau_terminal_sliding files:\n")
for name in ts_scripts:
    p.append("  %s  %s\n" % (sha(REPO + "/" + name), name))
p.append("SHA-256 of the generated statement files the run rewrote (the five tracked ones came out byte-identical:\n"
         "`git diff --quiet` on each after the run; the terminal-sliding one, untracked, equals its step-1(c) bytes, %s: %s):\n"
         % (step1c, sha(REPO + "/scripts/plateau_terminal_sliding/TheoremStatements.lean") == step1c))
for name in generated:
    p.append("  %s  %s\n" % (sha(REPO + "/" + name), name))
p.append("SHA-256 of scripts/verify_parity.sh:\n")
p.append("  before the edit: %s (the scratch copy verify_parity.sh.before; B/tracked.sha256 lists %s; the HEAD blob,\n"
         "  piped from `git show HEAD:scripts/verify_parity.sh` into shasum, gave the same digest; clock:\n"
         "  %s)\n" % (sha(A + "/verify_parity.sh.before"), listed[0] if listed else "nothing", head_check[0]))
p.append("  after the edit:  %s (scripts/verify_parity.sh; identical to the scratch copy verify_parity.sh.new: %s;\n"
         "  placed by one command, clock: %s)\n"
         % (sha(REPO + "/scripts/verify_parity.sh"), sha(REPO + "/scripts/verify_parity.sh") == sha(A + "/verify_parity.sh.new"),
            placed[0]))
with open(out, "x", encoding="utf-8") as f:
    f.write("".join(p))
print("written:", out)
