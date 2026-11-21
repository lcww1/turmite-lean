#!/usr/bin/env python3
"""Verdict-only check that blankCore, blankRing and blankLap10Trace are LITERAL lists (so that `decide` on the three
membership goals reduces a literal list and no trajectory). It opens exactly two named files and prints, per list: the
file, the declaring line (from the index), the header up to ':=' (type only), whether an attribute precedes the def,
whether the right-hand side is one bracketed list, and the SET of identifier tokens inside it (no counts, no numerals,
no cell is printed). Exit 0 iff all three are literal lists whose only identifiers are side names / field names."""
import re
import sys

ROOT = "/Users/liamwelsh/Claude/turmite-lean/"
TARGETS = [
    ("blankCore", "TurmiteLean/Parity/BlankEarlyStages.lean", 37),
    ("blankRing", "TurmiteLean/Parity/BlankEarlyStages.lean", 40),
    ("blankLap10Trace", "TurmiteLean/Parity/BlankStage1011.lean", 46),
]
ALLOWED_IDENTS = {"north", "south", "east", "west", "Side", "cell", "side"}
OPENED = []
ok = True
cache = {}
for name, rel, line in TARGETS:
    path = ROOT + rel
    if path not in cache:
        OPENED.append(path)
        with open(path, encoding="utf-8") as fh:
            cache[path] = fh.read().split("\n")
    lines = cache[path]
    i = line - 1
    head = lines[i]
    m = re.match(r"^(noncomputable\s+)?def\s+" + re.escape(name) + r"\b(.*)$", head)
    if not m:
        print(name, ": declaring line does not start with 'def", name + "' -> FAIL")
        ok = False
        continue
    # attribute on the previous non-docstring line?
    j = i - 1
    prev = lines[j].strip() if j >= 0 else ""
    attr = prev.startswith("@[")
    text = "\n".join(lines[i:])
    k = text.index(":=")
    header = text[:k].strip()
    rest = text[k + 2:]
    rest_stripped = rest.lstrip()
    starts_bracket = rest_stripped.startswith("[")
    depth, end = 0, None
    for pos, ch in enumerate(rest_stripped):
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                end = pos
                break
    body = rest_stripped[: end + 1] if end is not None else ""
    after = rest_stripped[end + 1:].split("\n", 1)[0].strip() if end is not None else "?"
    idents = set(re.findall(r"[A-Za-z_][A-Za-z_0-9']*", body))
    others = set(re.sub(r"[A-Za-z_][A-Za-z_0-9']*", "", body)) - set("0123456789-()[],.⟨⟩{}:= \n\t")
    lit = starts_bracket and end is not None and idents <= ALLOWED_IDENTS and not others and after == "" and not attr
    ok &= lit
    print("%s  (%s:%d)" % (name, rel, line))
    print("   header (up to ':='):", header.replace("\n", " "))
    print("   attribute on the preceding line:", attr)
    print("   right-hand side is one bracketed list:", starts_bracket and end is not None,
          "; text after the closing bracket on its line:", repr(after))
    print("   identifier tokens inside the list (set):", sorted(idents))
    print("   other non-numeric characters inside the list:", sorted(others))
    print("   LITERAL LIST:", lit)
print("files opened (%d):" % len(OPENED))
for p in OPENED:
    print("  " + p)
print("RESULT:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
