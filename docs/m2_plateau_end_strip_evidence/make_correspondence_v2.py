"""make_correspondence_v2.py - writes make_theorem_correspondence_v2.py from make_theorem_correspondence.py (version 1,
which stopped on its own assertion before writing anything) by two once-only replacements: the "used in" search
accepts a qualified name (Footprint.discovery_tour_even), and the docstring records the version. Reads one file, writes
one new file (refused if it exists); starts no process. Run: python3 -I make_correspondence_v2.py <scripts dir>"""
import sys

D = sys.argv[1]
src = open(D + "/make_theorem_correspondence.py", encoding="utf-8").read()
OLD1 = "    rx = re.compile(r\"(?<![\\w'.])\" + re.escape(token) + r\"(?![\\w'])\")\n"
NEW1 = "    rx = re.compile(r\"(?<![\\w'])\" + re.escape(token) + r\"(?![\\w'])\")\n"
OLD2 = "Run: python3 -I make_theorem_correspondence.py <evidence dir> <output path>\n"
NEW2 = ("Version 2 of the scratch script (version 1, kept as make_theorem_correspondence_superseded_v1.py, stopped on its\n"
        "own assertion before writing anything): the \"used in\" search now accepts a qualified name such as\n"
        "Footprint.discovery_tour_even.\n"
        "Run: python3 -I make_theorem_correspondence.py <evidence dir> <output path>\n")
for old, new in ((OLD1, NEW1), (OLD2, NEW2)):
    assert src.count(old) == 1, old
    src = src.replace(old, new)
with open(D + "/make_theorem_correspondence_v2.py", "x", encoding="utf-8") as g:
    g.write(src)
print("make_theorem_correspondence_v2.py written; 2 replacements")
