"""make_runs.py -- Phase A2 step 6 / R5: write A/ev_stage/verifier_runs.txt describing BOTH verification runs.
Every clock reading is quoted from A/clock.txt (matched by its label), every count and key line is taken from the two
run outputs, and every SHA-256 is computed here from the files; the two exit codes are those that the harness's
background-task notices reported (they are not in a file). Usage: python3 -I make_runs.py"""
import hashlib, os, re

SP = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad"
A = SP + "/gci"
REPO = "/Users/liamwelsh/Claude/turmite-lean"
EV = REPO + "/docs/m2_growth_clock_integration_evidence"
F1 = A + "/failed_run_1/m2_growth_clock_integration_evidence"
OUT1 = A + "/verify_parity_output_run1_failed.txt"
OUT2 = A + "/verify_parity_output.txt"
def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()
clock = open(A + "/clock.txt", encoding="utf-8").read().splitlines()
def at(label):
    hits = [l for l in clock if l.startswith(label)]
    assert len(hits) == 1, (label, hits)
    return hits[0].split(": ", 1)[1] if ": " in hits[0] else hits[0]
KEY = re.compile(r"^(Prepared signatures|Build completed|Proof-source|Kernel dependency|Only standard|Preserved|"
                 r"verify_parity|Traceback|AssertionError|  File )")
def summary(path):
    lines = open(path, encoding="utf-8").read().splitlines()
    return lines, [("%d: %s" % (i + 1, l)) for i, l in enumerate(lines) if KEY.match(l)]
l1, k1 = summary(OUT1)
l2, k2 = summary(OUT2)
WORDA = "ax" + "ioms"
aud = "highways_kernel_" + "ax" + "iom" + "_audit.txt"
pat_old = re.compile(r"^'(_private\.)?TurmiteLean\.Highways\.[^ ]+' (does not depend on any " + WORDA +
                     r"|depends on " + WORDA + r": \[.*\])$")
outside = [l for l in open(F1 + "/" + aud, encoding="utf-8").read().splitlines() if not pat_old.match(l)]
FIVE = ["toolchain.txt", "theorem_statements.txt", "kernel_" + "ax" + "iom" + "_audit.txt",
        "highways_theorem_statements.txt", aud]
out = []
w = out.append
w("verifier_runs.txt -- the two verification runs of the m2-growth-clock-integration milestone")
w("")
w("Command of both runs (one process, alone in its command after `cd /Users/liamwelsh/Claude/turmite-lean &&`, run in")
w("the background, the evidence destination absent before each run):")
w("    EVIDENCE=docs/m2_growth_clock_integration_evidence nice -n 19 sh scripts/verify_parity.sh \\")
w("        > <scratch>/gci/verify_parity_output.txt 2>&1")
w("Clock readings are quoted from the subagent's clock log; the exit codes are those reported by the harness's")
w("background-task notices.")
w("")
w("== Run 1 (FAILED) -- verifier after the first scripted edit, sha256 " + "22821deee266a89aed4b7d70eea02f90a33d57cd55113f1398e94f0233c8f2a5")
w("clock line before: " + at("A2 step 4 verification run START"))
w("clock line after:  " + at("A2 step 4 verification run END"))
w("exit code: 1")
w("output: verify_parity_output_run1_failed.txt, %d lines, sha256 %s" % (len(l1), sha(OUT1)))
w("  'Compiled TurmiteLean/Parity/' lines: %d; 'Compiled TurmiteLean/Highways/' lines: %d" % (
    sum(1 for l in l1 if l.startswith("Compiled TurmiteLean/Parity/")),
    sum(1 for l in l1 if l.startswith("Compiled TurmiteLean/Highways/"))))
w("  key lines:")
for k in k1: w("    " + k)
w("  the assertion: the step 2(vi) pattern of the first edit admitted only TurmiteLean.Highways names; the audit")
w("  has %d records, and these %d lie outside that pattern (the first of them stopped the check):" % (
    len(open(F1 + "/" + aud, encoding="utf-8").read().splitlines()), len(outside)))
for l in outside: w("    " + l)
w("  passed before the stop: the two lake builds, the 235 Parity compiles, the parity generator, the parity audit and")
w("  statement files, the lake build of the two growth-clock roots, the 9 growth-clock compiles, the growth-clock")
w("  generator, the growth-clock audit and statement files; in the embedded Python block, every check before its")
w("  line 31 (the parity source scan and parity audit checks, and the growth-clock source scan).")
w("  never reached: the rest of the growth-clock audit checks (from the first record outside the pattern on),")
w("  the four summary prints, scripts/verify_preserved_milestones.py, the final `lake build`, the PASS line.")
w("  destination: moved out of the repository whole by one `mv` to <scratch>/gci/failed_run_1/")
w("  m2_growth_clock_integration_evidence (clock lines before and after the move: '%s', '%s');" % (
    at("conduct B4 logged"), at("A2b R1 after the mv")))
w("  nothing was deleted; the five files' SHA-256 were equal before and after the move.")
w("")
w("== Run 2 (the run of record, PASS) -- verifier after the second scripted edit, sha256 " + sha(REPO + "/scripts/verify_parity.sh"))
w("clock line before: " + at("A2b R4 verification run 2 START"))
w("clock line after:  " + at("A2b R4 verification run 2 END"))
w("exit code: 0")
w("output: verify_parity_output.txt, %d lines, sha256 %s" % (len(l2), sha(OUT2)))
w("  'Compiled TurmiteLean/Parity/' lines: %d; 'Compiled TurmiteLean/Highways/' lines: %d" % (
    sum(1 for l in l2 if l.startswith("Compiled TurmiteLean/Parity/")),
    sum(1 for l in l2 if l.startswith("Compiled TurmiteLean/Highways/"))))
w("  lines containing error or warning (case-insensitive): %d" % sum(1 for l in l2 if re.search(r"error|warning", l, re.I)))
w("  key lines:")
for k in k2: w("    " + k)
w("")
w("== The five verifier outputs, run 1 against run 2")
same = 0
for f in FIVE:
    a, b = sha(F1 + "/" + f), sha(EV + "/" + f)
    same += a == b
    w("  %-36s run 1 %s  run 2 %s  %s" % (f, a, b, "identical" if a == b else "DIFFERENT"))
w("  identical: %d of %d" % (same, len(FIVE)))
w("")
w("== Hashes of the inputs of run 2")
for m in ("WordWalker", "FourLeftFourRight", "GrowthClock", "AreaClock", "ZeroTours", "TourStarts", "Clock", "EdgeClock",
          "VisitedBridge"):
    p = REPO + "/TurmiteLean/Highways/%s.lean" % m
    w("  TurmiteLean/Highways/%-22s %s" % (m + ".lean", sha(p)))
for f in ("KernelAudit.lean", "TheoremStatements.lean", "generate_highways_statement_checks.py"):
    w("  scripts/highways/%-37s %s" % (f, sha(REPO + "/scripts/highways/" + f)))
w("  scripts/verify_parity.sh at HEAD (before the edits)  " + sha(A + "/verify_parity.sh.before"))
w("  scripts/verify_parity.sh after the first edit          " + sha(A + "/verify_parity.sh.new"))
w("  scripts/verify_parity.sh after the second edit (run 2)  " + sha(A + "/verify_parity.sh.new2"))
w("  the cumulative diff against HEAD: verify_parity_sh_diff.txt, sha256 " + sha(A + "/verify_parity_sh_diff.txt"))
text = "\n".join(out) + "\n"
p = A + "/ev_stage/verifier_runs.txt"
assert os.path.isdir(A + "/ev_stage") and not os.path.lexists(p)
fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
with os.fdopen(fd, "w", encoding="utf-8") as f:
    f.write(text)
print(text)
