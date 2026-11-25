"""per_target.py -- from A/deps_edges.tsv (precise edges only), list for every D3 target the declarations of
Footprint.lean, TourStarts.lean and Clock.lean in its transitive dependency set. Writes A/per_target.tsv."""
import os

A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/gci"
rows = [l.rstrip("\n").split("\t") for l in open(os.path.join(A, "deps_edges.tsv"))][1:]
mod_of, edges = {}, {}
for r in rows:
    mod, decl = r[0], r[5]
    refs = [x.strip() for x in r[6].split(",") if x.strip() and "(field-notation, loose)" not in x]
    if decl.startswith("#print axioms "):
        continue
    mod_of[decl] = mod
    edges[decl] = refs
H = "TurmiteLean.Highways."
targets = [H + "ofParity_step", H + "GrowthClock.fast_parity", H + "FourLeftFourRight.word"]
targets += [d for d, m in mod_of.items() if m in ("GrowthClock", "AreaClock", "ZeroTours", "EdgeClock")]
targets += [H + "PrefixClock.Z", H + "Footprint.R"]
with open(os.path.join(A, "per_target.tsv"), "w") as f:
    f.write("target\tmodule\tdeclarations of Footprint.lean / TourStarts.lean / Clock.lean in its transitive "
            "dependencies (precise resolution)\n")
    for t in targets:
        seen, todo = set(), [t]
        while todo:
            d = todo.pop()
            if d in seen:
                continue
            seen.add(d)
            todo.extend(x for x in edges.get(d, []) if x in mod_of)
        side = sorted(x.replace(H, "") + " [" + mod_of[x] + "]" for x in seen
                      if mod_of.get(x) in ("Footprint", "TourStarts", "Clock") and x != t)
        f.write("%s\t%s\t%s\n" % (t.replace(H, ""), mod_of[t], ", ".join(side) if side else "none"))
print(open(os.path.join(A, "per_target.tsv")).read())
