# cite_check_blind.py — citation check of the blind pass (reads named files; writes under A only).
# usage: python3 -I cite_check_blind.py DRAFT OUT
# For every tag [M2:path:n] or [M2:path:n-m], the backtick quotation immediately before it (single or double
# backticks, at most one space between) must be a substring of line n of path, or of lines n..m each stripped of
# indentation and joined by single spaces. A path under TurmiteLean/ must be named in the no-Replay list.
# This checks citations only; it does not check any proof.
import os, re, sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pfc"
OPEN = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pfc_inputs_open"
NOREPLAY = OPEN + "/lean_files_no_replay.txt"
MAP = {"docs/m2_plateau_first_contact_evidence/codex_review_RESULT.json": OPEN + "/codex_review_RESULT.json"}

draft_path, out_path = sys.argv[1], sys.argv[2]
assert os.path.realpath(out_path).startswith(os.path.realpath(A) + os.sep)
with open(NOREPLAY, encoding="utf-8") as f:
    noreplay = set(l.strip() for l in f if l.strip())
cache = {}
def lines_of(rel):
    if rel not in cache:
        if rel.startswith("TurmiteLean/"):
            assert "Replay" not in rel and rel in noreplay, rel
        full = MAP.get(rel, os.path.join(REPO, rel))
        with open(full, encoding="utf-8") as f:
            cache[rel] = f.read().split("\n")
    return cache[rel]

with open(draft_path, encoding="utf-8") as f:
    draft = f.read()
res, fails, n = [], 0, 0
for m in re.finditer(r"\[M2:([^:\]]+):(\d+)(?:-(\d+))?\]", draft):
    n += 1
    rel, a, b = m.group(1), int(m.group(2)), int(m.group(3) or m.group(2))
    bs = draft[:m.start()]
    if bs.endswith(" "):
        bs = bs[:-1]
    q = None
    if bs.endswith("``"):
        k = bs.rfind("``", 0, len(bs) - 2)
        if k >= 0:
            q = bs[k + 2:len(bs) - 2].strip(" ")
    elif bs.endswith("`"):
        k = bs.rfind("`", 0, len(bs) - 1)
        if k >= 0:
            q = bs[k + 1:len(bs) - 1]
    line_no = draft[:m.start()].count("\n") + 1
    if q is None:
        fails += 1
        res.append(f"FAIL  draft line {line_no}: {m.group(0)} has no quotation immediately before it")
        continue
    L = lines_of(rel)
    if b > len(L) or a < 1 or b < a:
        fails += 1
        res.append(f"FAIL  draft line {line_no}: {m.group(0)} out of range ({len(L)} lines)")
        continue
    target = " ".join(x.strip() for x in L[a - 1:b])
    ok = q in target
    if not ok:
        fails += 1
    res.append(f"{'PASS' if ok else 'FAIL'}  draft line {line_no}: {m.group(0)} {'FULL' if q == target else 'substring'} :: "
               f"{q[:80]}{'...' if len(q) > 80 else ''}")
res.append(f"SUMMARY  {n} tags, {fails} failure(s); files cited: {len(cache)}")
with open(out_path, "w", encoding="utf-8") as f:
    f.write("\n".join(res) + "\n")
print("\n".join(r for r in res if not r.startswith("PASS")))
print(res[-1] if res and res[-1].startswith("SUMMARY") is False else "")
