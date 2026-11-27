# make_main_v7.py — apply changes_main_v6_to_v7.txt to pfc_main_v6.md (each OLD exactly once) and write pfc_main_v7.md;
# print each NEW in its context for the pass over the changed sentences. Reads and writes under A only.
import re, hashlib
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pfc/"
s = open(A + "pfc_main_v6.md", encoding="utf-8").read()
assert hashlib.sha256(s.encode("utf-8")).hexdigest() == "75ff52d21862a83cc5a382eaadf5638d9dd460cecc616a8be7b8aa23d19756f7"
spec = open(A + "changes_main_v6_to_v7.txt", encoding="utf-8").read()
pairs = re.findall(r"<<<OLD\n(.*?)\n===\n(.*?)\n>>>END", spec, flags=re.S)
print("replacements:", len(pairs))
for old, new in pairs:
    c = s.count(old)
    assert c == 1, (c, old[:60])
    s = s.replace(old, new)
open(A + "pfc_main_v7.md", "w", encoding="utf-8").write(s)
for old, new in pairs:
    if new.strip() in ("", "."):
        print("--- (deletion of)", repr(old))
        continue
    k = s.index(new)
    a = s.rfind("\n", 0, k) + 1
    b = s.find("\n", k + len(new))
    print("--- context of:", repr(new[:50]))
    print(s[max(a, k - 300):min(b if b > 0 else len(s), k + len(new) + 150)])
