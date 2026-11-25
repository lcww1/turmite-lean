"""patch_docs.py -- Phase B step B1.2: patch two evidence documents, each anchor asserted to occur exactly once.
 1. theorem_correspondence.md, last line: "`INTEGRATION_MANIFEST.md`, §6" becomes "`INTEGRATION_MANIFEST.md`, §4"
    (the four library-named auxiliary lemmas are described in the manifest's section 4).
 2. INTEGRATION_MANIFEST.md:
    (i)  section 7: the sentence "The focused nanoda audit is a later phase." is replaced by the orchestrating
         session's sentence on the audit that was run afterwards;
    (ii) section 9: the item "**Not done in this phase:** ... These are later phases." becomes one item
         "**Done after this manifest was written** (Phase A2): ...", with the session's wording.
    The section-9 item about the dyadic packages is not touched. The new text is wrapped to the file's line width;
    the words are the session's, as given in its Phase B brief (step B1.2).
Reads the placed files in the evidence directory (read-only); writes the patched copies to A/b1_replaced/ and the
unified diffs to A/b1_patch_docs_diff.txt; keeps the unpatched copies as A/superseded/*_v2.
Usage: python3 -I patch_docs.py"""
import difflib, os, shutil

REPO = "/Users/liamwelsh/Claude/turmite-lean"
EV = REPO + "/docs/m2_growth_clock_integration_evidence"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/gci"
OUT = A + "/b1_replaced"

def patch(text, old, new, label):
    n = text.count(old)
    assert n == 1, "%s: anchor occurs %d times" % (label, n)
    return text.replace(old, new)

# 1. theorem_correspondence.md
tc_old = open(EV + "/theorem_correspondence.md", encoding="utf-8").read()
last = tc_old.rstrip("\n").split("\n")[-1]
assert "`INTEGRATION_MANIFEST.md`, §6" in last, last
tc_new = patch(tc_old, "`INTEGRATION_MANIFEST.md`, §6", "`INTEGRATION_MANIFEST.md`, §4", "theorem_correspondence.md")

# 2. INTEGRATION_MANIFEST.md
im_old = open(EV + "/INTEGRATION_MANIFEST.md", encoding="utf-8").read()
s7_old = ("and again in verification run 2. The focused nanoda audit is a later phase.\n")
s7_new = ("and again in verification run 2. The focused nanoda audit of the new roots was run afterwards by the orchestrating\n"
          "session: `nanoda/README.md` (3,766 declarations checked, no errors).\n")
s9_old = ("- **Not done in this phase:**\n"
          "  - the focused nanoda audit of the new roots;\n"
          "  - the paper audit (commission §4–§5);\n"
          "  - the final local commit.\n"
          "  These are later phases.\n")
s9_new = ("- **Done after this manifest was written** (Phase A2): the focused nanoda audit (`nanoda/`), the paper audit\n"
          "  (report sections 3 and 4; `paper_audit/`) and the final local commit. At assembly this manifest was changed in\n"
          "  these two places only (`phase_b/patch_docs.py`).\n")
dyadic = "  - the dyadic packages' Lean files fetched for the paper audit.\n"
assert im_old.count(dyadic) == 1
im_new = patch(im_old, s7_old, s7_new, "INTEGRATION_MANIFEST.md section 7")
im_new = patch(im_new, s9_old, s9_new, "INTEGRATION_MANIFEST.md section 9")
assert im_new.count(dyadic) == 1

os.makedirs(OUT, exist_ok=True)
for name, old, new in (("theorem_correspondence.md", tc_old, tc_new), ("INTEGRATION_MANIFEST.md", im_old, im_new)):
    sup = A + "/superseded/" + name.replace(".md", "_v2.md")
    if not os.path.exists(sup):
        shutil.copyfile(EV + "/" + name, sup)
    with open(OUT + "/" + name, "w", encoding="utf-8") as f:
        f.write(new)

diffs = []
for name, old, new in (("theorem_correspondence.md", tc_old, tc_new), ("INTEGRATION_MANIFEST.md", im_old, im_new)):
    diffs.extend(difflib.unified_diff(old.splitlines(keepends=True), new.splitlines(keepends=True),
                                      fromfile="EV/" + name, tofile="patched/" + name))
with open(A + "/b1_patch_docs_diff.txt", "w", encoding="utf-8") as f:
    f.writelines(diffs)
print("".join(diffs), end="")
