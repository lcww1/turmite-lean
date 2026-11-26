"""make_correspondence_v3.py - writes make_theorem_correspondence_v3.py from make_theorem_correspondence_v2.py by
once-only replacements: the conclusion after the hypotheses is rebuilt with a comma after a binder group (so that the
quantifiers column finds the binders of S3-S10, I1, I3 and I5); an empty quantifiers cell reads "(none)"; the kind
of `firstReturn m ≤ lastReturn m` is "nonempty plateau"; the 'used in' sentence of part 4 and the tactics sentence say
exactly what they list; the docstring records the version. Reads one file, writes one new file (refused if it exists);
starts no process. Run: python3 -I make_correspondence_v3.py <scripts dir>"""
import sys

D = sys.argv[1]
src = open(D + "/make_theorem_correspondence_v2.py", encoding="utf-8").read()
R = [
    ('    conclusion = " → ".join(tail + [rest]) if tail else rest\n',
     '    conclusion = "".join(x + (", " if x.startswith("∀ ") else " → ") for x in tail) + rest\n'),
    ('else "(none: the conclusion is a closed proposition)"', 'else "(none)"'),
    ('    if re.fullmatch(r"firstReturn m \\+ 3 ≤ lastReturn m", h) or h == "firstReturn m ≤ lastReturn m":\n'
     '        return "plateau length"\n',
     '    if h == "firstReturn m ≤ lastReturn m":\n'
     '        return "nonempty plateau"\n'
     '    if re.fullmatch(r"firstReturn m \\+ 3 ≤ lastReturn m", h):\n'
     '        return "plateau length"\n'),
    ('o.append("All of them are declarations at the baseline, unchanged; the column \'used in\' is computed from the module "\n'
     '         "sources.\\n\\n")\n',
     'o.append("All of them are declarations at the baseline, unchanged; the column \'used in\' lists the declarations of "\n'
     '         "the three modules whose source text (statement or proof) names them, computed from the sources.\\n\\n")\n'),
    ('o.append("\\nTactics used: `omega`', 'o.append("\\nTactics used include `omega`'),
    ('Run: python3 -I make_theorem_correspondence.py <evidence dir> <output path>\n',
     'Version 3 (version 2 kept in scratch, its output never placed): the conclusion after the hypotheses is rebuilt with\n'
     'a comma after a binder group, so that the quantifiers column lists the binders of every conclusion; "(none)" for\n'
     'an empty cell; the kind "nonempty plateau"; exact wording of two sentences.\n'
     'Run: python3 -I make_theorem_correspondence.py <evidence dir> <output path>\n'),
]
for old, new in R:
    assert src.count(old) == 1, old
    src = src.replace(old, new)
with open(D + "/make_theorem_correspondence_v3.py", "x", encoding="utf-8") as g:
    g.write(src)
print("make_theorem_correspondence_v3.py written; %d replacements" % len(R))
