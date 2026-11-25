"""Citation check for A/paper_audit_blind.md (Phase D pass 1).

Every tag [M5:<path>:<line>], [M2:<path>:<line>] or [CM:<file>:<line>] is resolved:
  M5 -> fetched copies under SP/gci_sources/m5/research/<path>
        (<path> is relative to /Volumes/TurmiteData/Research)
  M2 -> the repository working tree /Users/liamwelsh/Claude/turmite-lean/<path>
  CM -> the commission copy SP/gci_inputs_open/<file>
The file must exist and the line must be in range. When a backticked span stands immediately
before the tag (at most one space between), the span, whitespace-normalised, must be a substring
of that line, whitespace-normalised. Read-only: the script writes only its own output file.
Run with: python3 -I cite_check.py
"""
import hashlib
import os
import re
import sys

SP = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad"
A = SP + "/gci"
# Optional overrides (used only for the negative control): argv[1] = audit file, argv[2] = output file.
AUDIT = sys.argv[1] if len(sys.argv) > 1 else A + "/paper_audit_blind.md"
OUT = sys.argv[2] if len(sys.argv) > 2 else A + "/cite_check_out.txt"
ROOTS = {
    "M5": SP + "/gci_sources/m5/research",
    "M2": "/Users/liamwelsh/Claude/turmite-lean",
    "CM": SP + "/gci_inputs_open",
}

TAG = re.compile(r"\[(M5|M2|CM):([^\]\s:]+):(\d+)\]")
QUOTED_TAG = re.compile(r"`([^`]+)` ?\[(M5|M2|CM):([^\]\s:]+):(\d+)\]")


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def resolve(kind, path):
    if path.startswith("/") or ".." in path.split("/"):
        return None, "unsafe path"
    if kind == "M2" and "Replay" in path:
        return None, "forbidden source (Replay module)"
    root = os.path.realpath(ROOTS[kind])
    full = os.path.realpath(os.path.join(root, path))
    if not (full == root or full.startswith(root + os.sep)):
        return None, "path escapes its root"
    if not os.path.isfile(full):
        return None, "file not found"
    return full, None


def main():
    with open(AUDIT, "rb") as fh:
        raw = fh.read()
    text = raw.decode("utf-8")
    sha = hashlib.sha256(raw).hexdigest()

    quoted_at = {}
    for m in QUOTED_TAG.finditer(text):
        tag_start = m.start(2) - 1  # position of '['
        quoted_at[tag_start] = m.group(1)

    cache = {}
    results = []
    failures = 0
    kinds = {"M5": 0, "M2": 0, "CM": 0}
    files = set()
    nquoted = 0
    for m in TAG.finditer(text):
        kind, path, line = m.group(1), m.group(2), int(m.group(3))
        kinds[kind] += 1
        doc_line = text.count("\n", 0, m.start()) + 1
        quote = quoted_at.get(m.start())
        if quote is not None:
            nquoted += 1
        full, err = resolve(kind, path)
        status, reason = "OK", ""
        if err:
            status, reason = "FAIL", err
        else:
            files.add((kind, path))
            if full not in cache:
                with open(full, "r", encoding="utf-8") as fh:
                    content = fh.read()
                # A final newline ends the last line; it does not start another one.
                cache[full] = content[:-1].split("\n") if content.endswith("\n") else content.split("\n")
            lines = cache[full]
            if not (1 <= line <= len(lines)):
                status, reason = "FAIL", "line %d out of range (file has %d lines)" % (line, len(lines))
            elif quote is not None and norm(quote) not in norm(lines[line - 1]):
                status, reason = "FAIL", "quoted text not found at that line"
        if status == "FAIL":
            failures += 1
        results.append((status, kind, path, line, doc_line, quote, reason))

    out = []
    out.append("cite_check: %s" % AUDIT)
    out.append("audit sha256: %s" % sha)
    out.append("tags: %d (M5: %d, M2: %d, CM: %d)" % (sum(kinds.values()), kinds["M5"], kinds["M2"], kinds["CM"]))
    out.append("tags with a verbatim quotation: %d; tags without: %d" % (nquoted, sum(kinds.values()) - nquoted))
    out.append("distinct cited files: %d" % len(files))
    out.append("failures: %d" % failures)
    out.append("--- per tag (status, source, line in audit, quoted?) ---")
    for status, kind, path, line, doc_line, quote, reason in results:
        q = "quoted" if quote is not None else "tag only"
        row = "%s %s:%s:%d (audit line %d, %s)" % (status, kind, path, line, doc_line, q)
        if reason:
            row += " -- " + reason
            if quote is not None:
                row += " -- quote: " + norm(quote)[:160]
        out.append(row)
    out.append("--- distinct cited files ---")
    for kind, path in sorted(files):
        out.append("%s:%s" % (kind, path))
    report = "\n".join(out) + "\n"
    with open(OUT, "w", encoding="utf-8") as fh:
        fh.write(report)
    print("\n".join(out[:6]))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
