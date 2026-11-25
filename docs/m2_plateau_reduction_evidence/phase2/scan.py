"""scan.py - Phase 2, step 5: scans of the three new modules (named files). Read-only; prints to stdout.

1. The verifier's patterns over the WHOLE text (code, comments and docstrings):
   \b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b and #eval|#reduce; and set_option.
2. Every occurrence of the tactics/terms decide, rfl, simp, omega (code only; comment and docstring text is reported
   separately), with module, line and the line itself.
3. Every line mentioning a NUMERAL index of T, L, fast, slow, tour, H4, H8, Z, zeroGap (or of area, sites, orbit, hit
   after a word argument), code and comments separately.
4. If an annotation file is given: it is checked to annotate exactly the occurrences of part 2, and is printed.
Run: python3 -I scan.py [annotations.txt]
"""
import re
import sys

PLATEAU = "/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/Plateau"
MODULES = ["Geometry", "Exponential", "Polynomial"]
FORBID = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b|#eval|#reduce")
SETOPT = re.compile(r"set_option")
TACTIC = re.compile(r"\b(decide|rfl|simp|omega)\b")
NUMIDX = re.compile(r"\b(T|L|fast|slow|tour|H4|H8|Z|zeroGap)\s+\(?\s*\d|\b(area|sites|orbit|hit)\s+\w+\s+\(?\s*\d")


def classify(lines):
    """Return per line: 'code' or 'comment' text segments (block comments /- -/ and line comments --)."""
    out = []
    depth = 0
    for ln in lines:
        code, comm = [], []
        i = 0
        while i < len(ln):
            if depth > 0:
                if ln.startswith("-/", i):
                    depth -= 1
                    i += 2
                    continue
                if ln.startswith("/-", i):
                    depth += 1
                    i += 2
                    continue
                comm.append(ln[i])
                i += 1
            else:
                if ln.startswith("/-", i):
                    depth += 1
                    i += 2
                    continue
                if ln.startswith("--", i):
                    comm.append(ln[i:])
                    break
                code.append(ln[i])
                i += 1
        out.append(("".join(code), "".join(comm)))
    return out


fails = 0
occurrences = []
for mod in MODULES:
    path = PLATEAU + "/" + mod + ".lean"
    text = open(path, encoding="utf-8").read()
    lines = text.split("\n")
    segs = classify(lines)
    print("=" * 110)
    print("%s.lean: %d lines" % (mod, len(lines) - (1 if text.endswith("\n") else 0)))
    hits = [(n + 1, ln) for n, ln in enumerate(lines) if FORBID.search(ln)]
    print("  verifier pattern \\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\\b|#eval|#reduce, whole text: "
          + ("NONE" if not hits else "%d HIT(S)" % len(hits)))
    for n, ln in hits:
        print("    L%d: %s" % (n, ln))
        fails += 1
    sh = [(n + 1, ln) for n, ln in enumerate(lines) if SETOPT.search(ln)]
    print("  set_option, whole text: " + ("NONE" if not sh else "%d HIT(S)" % len(sh)))
    for n, ln in sh:
        print("    L%d: %s" % (n, ln))
        fails += 1
    print("  decide / rfl / simp / omega in code:")
    for n, (code, comm) in enumerate(segs, start=1):
        for m in TACTIC.finditer(code):
            occurrences.append((mod, n, m.group(1)))
            print("    %s:%d %-6s | %s" % (mod, n, m.group(1), lines[n - 1].strip()))
    cm = [(n, comm) for n, (code, comm) in enumerate(segs, start=1) if TACTIC.search(comm)]
    print("  decide / rfl / simp / omega in comments and docstrings: " + ("none" if not cm else str(len(cm))))
    for n, comm in cm:
        print("    L%d: %s" % (n, comm.strip()))
    print("  numeral indices in code:")
    for n, (code, comm) in enumerate(segs, start=1):
        if NUMIDX.search(code):
            print("    %s:%d | %s" % (mod, n, lines[n - 1].strip()))
    print("  numeral indices in comments and docstrings:")
    for n, (code, comm) in enumerate(segs, start=1):
        if NUMIDX.search(comm):
            print("    %s:%d | %s" % (mod, n, comm.strip()[:150]))

print("=" * 110)
print("total decide/rfl/simp/omega occurrences in code: %d" % len(occurrences))
if len(sys.argv) > 1:
    ann = [l for l in open(sys.argv[1], encoding="utf-8").read().split("\n") if re.match(r"^(Geometry|Exponential|Polynomial):\d+ ", l)]
    keys = []
    for l in ann:
        m = re.match(r"^(Geometry|Exponential|Polynomial):(\d+) (decide|rfl|simp|omega)\b", l)
        if not m:
            print("ANNOTATION LINE NOT PARSED: " + l)
            fails += 1
            continue
        keys.append((m.group(1), int(m.group(2)), m.group(3)))
    check = sorted(keys) == sorted(occurrences)
    print("annotations: %d lines; they cover exactly the %d occurrences: %s" % (len(keys), len(occurrences),
                                                                              "YES" if check else "NO"))
    if not check:
        fails += 1
        print("  missing:", sorted(set(occurrences) - set(keys)))
        print("  extra:", sorted(set(keys) - set(occurrences)))
    print("=" * 110)
    print(open(sys.argv[1], encoding="utf-8").read(), end="")
print("=" * 110)
print("RESULT: " + ("no forbidden word, no set_option" + ("" if len(sys.argv) < 2 else ", annotations complete")
                    if fails == 0 else "%d PROBLEM(S)" % fails))
