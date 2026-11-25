"""blocks.py -- shared parser: split a Lean source file (bytes) into top-level blocks by line ranges.

A block starts at a column-0 line that opens a command or declaration; a `/--` doc comment opens a block
that continues through the declaration it documents. Continuation lines (indented lines, column-0
`termination_by`, comment continuation lines) stay in the block. Trailing blank lines are trimmed.
parse(data) returns (lines_as_bytes, blocks); each block is a dict with start, end (1-based, inclusive),
decl_line, kind, name, full, private, first.
"""
import re

START_RE = re.compile(r"^(/--|/-!|@\[|private\b|protected\b|noncomputable\b|theorem\b|lemma\b|def\b|abbrev\b|"
                      r"structure\b|inductive\b|instance\b|class\b|namespace\b|end\b|open\b|import\b|#print\b|"
                      r"#check\b|section\b|variable\b|set_option\b|attribute\b|example\b|universe\b)")
DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)*((?:(?:private|protected|noncomputable|partial|unsafe)\s+)*)"
                     r"(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque|axiom|example)\b\s*"
                     r"([^\s:({\[]*)")


def _comment_close(text, i):
    """Index of the line holding the `-/` that closes the comment opened at line i (3-char opener)."""
    j = i
    while "-/" not in (text[j][3:] if j == i else text[j]):
        j += 1
    return j


def _decl_after_doc(text, i):
    """Line index of the declaration documented by the `/--` comment opened at line i."""
    j = _comment_close(text, i)
    seg = text[j][3:] if j == i else text[j]
    after = seg.split("-/", 1)[1]
    if after.strip():
        return j
    k = j + 1
    while text[k].strip() == "":
        k += 1
    return k


def parse(data):
    lines = data.split(b"\n")
    if lines and lines[-1] == b"":
        lines = lines[:-1]
    text = [l.decode("utf-8") for l in lines]
    n = len(text)
    starts = []
    i = 0
    while i < n:
        line = text[i]
        if START_RE.match(line):
            starts.append(i)
            if line.startswith("/--"):
                i = _decl_after_doc(text, i) + 1
                continue
            if line.startswith("/-!"):
                i = _comment_close(text, i) + 1
                continue
        i += 1
    blocks = []
    stack = []
    for idx, s in enumerate(starts):
        e = (starts[idx + 1] - 1) if idx + 1 < len(starts) else n - 1
        while e > s and text[e].strip() == "":
            e -= 1
        dl = _decl_after_doc(text, s) if text[s].startswith("/--") else s
        line = text[dl]
        if text[s].startswith("/--") and dl == _comment_close(text, s):
            line = (text[dl][3:] if dl == s else text[dl]).split("-/", 1)[1].strip()
        kind, name, priv = "", "", False
        if line.startswith("/-!"):
            kind = "moddoc"
        elif re.match(r"^namespace\b", line):
            kind = "namespace"; name = line.split()[1]
        elif re.match(r"^section\b", line):
            kind = "section"; name = line[7:].strip()
        elif re.match(r"^end\b", line):
            kind = "end"; name = line[3:].strip()
        elif re.match(r"^open\b", line):
            kind = "open"; name = line[4:].strip()
        elif re.match(r"^import\b", line):
            kind = "import"; name = line[6:].strip()
        elif re.match(r"^#print\b", line):
            kind = "print"; name = line.split()[-1]
        else:
            m = DECL_RE.match(line)
            if m:
                mods, kind, name = m.group(1), m.group(2), m.group(3)
                priv = "private" in mods
                if "noncomputable" in mods:
                    kind = "noncomputable " + kind
            else:
                kind = "other"
        prefix = ".".join(x for t, x in stack if t == "ns")
        if kind in ("theorem", "lemma", "def", "abbrev", "structure", "inductive", "instance", "class",
                    "noncomputable def", "noncomputable abbrev", "noncomputable instance", "opaque", "axiom"):
            full = (prefix + "." + name) if (prefix and name) else name
        else:
            full = name
        blocks.append({"start": s + 1, "end": e + 1, "decl_line": dl + 1, "kind": kind, "name": name,
                       "full": full, "private": priv, "first": line.strip()})
        if kind == "namespace":
            stack.append(("ns", name))
        elif kind == "section":
            stack.append(("sec", name))
        elif kind == "end" and stack:
            stack.pop()
    return lines, blocks
