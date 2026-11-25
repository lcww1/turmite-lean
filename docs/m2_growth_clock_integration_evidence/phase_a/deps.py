"""deps.py -- dependency and name-resolution analysis of the 14 source modules (read-only on S, OPEN, A inputs).

1. Parses every source module into blocks (blocks.py) and records, for each declaration block, the namespace
   and the `open` commands in force (top-level opens accumulate until the namespace closes).
2. Resolves identifier tokens of each block against the growth-side declarations visible in the SOURCE
   environment (earlier modules of the chain plus the block's own module, privates only within it), using
   Lean 4's order: namespace prefixes from the innermost outward (first level with a match wins), then root,
   opened namespaces and `open X (a b)` aliases together. Field-notation suffixes are added as loose edges
   to declarations named `Type.field`.
3. Computes the transitive closure of the D3 targets and compares it with the planned kept sets.
4. Collision check: for every token of kept text, would any OMITTED declaration (or a declaration of the
   library modules Parity.Reflection / Parity.ReflectionLap, which the reduced chain no longer imports) have
   been a resolution candidate in the source environment? Precise hits must be zero.
5. Lists every kept line containing decide / rfl / +kernel / native_decide for manual classification.
Writes A/deps_edges.tsv, A/deps_closure.txt, A/collision_check.txt, A/kept_decide_rfl.txt.
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blocks
from survey import SOURCES, S, A

ORDER = [m for m, _ in SOURCES]
# source import chain: each module sees all earlier modules (the chain is linear, closure_modules.tsv)
KEEP = {
    "WordWalker": "ALL", "GrowthClock": "ALL", "AreaClock": "ALL", "ZeroTours": "ALL", "EdgeClock": "ALL",
    "FourLeftFourRight": {"word"},
    "TourStarts": {"R", "clock_mono", "index_unique", "discovery_tour_even", "physical_offset",
                   "print:discovery_tour_even"},
    "Clock": {"Z", "discoveries_plus_zero"},
    "PrefixCertificate": set(), "Recurrence": set(), "PairedReturns": set(), "Footprint": set(),
    "Triple": set(), "DebtGrowth": set(),
}
DECL_KINDS = {"theorem", "lemma", "def", "abbrev", "structure", "inductive", "instance", "class",
              "noncomputable def", "noncomputable abbrev", "noncomputable instance"}
TARGETS = [
    "TurmiteLean.Highways.ofParity_step", "TurmiteLean.Highways.GrowthClock.fast_parity",
    "TurmiteLean.Highways.Word", "TurmiteLean.Highways.State", "TurmiteLean.Highways.step",
    "TurmiteLean.Highways.orbit", "TurmiteLean.Highways.blank", "TurmiteLean.Highways.llrr",
    "TurmiteLean.Highways.ofParity", "TurmiteLean.Highways.FourLeftFourRight.word",
] + ["TurmiteLean.Highways.GrowthClock." + n for n in
     "T field circuit L model slow fast Follows aligned both_passes repeated_trace FirstAt first_clock "
     "tour_at Seen footprint_sandwich confined_prefix first_clock_error footprint_at_offset".split()] + [
    "TurmiteLean.Highways.PrefixClock.Z", "TurmiteLean.Highways.Footprint.R"]
WHOLE_TARGET_MODULES = ["AreaClock", "ZeroTours", "EdgeClock"]

TOKEN_RE = re.compile(r"[A-Za-z_À-῿⁰-₟][\w'!?.⁰-₟À-῿]*")


def is_decl(b):
    return b["kind"] in DECL_KINDS


def key(b):
    return ("print:" + b["name"]) if b["kind"] == "print" else b["name"]


def load():
    mods = {}
    for mod, rel in SOURCES:
        data = open(os.path.join(S, rel), "rb").read()
        lines, bl = blocks.parse(data)
        text = [l.decode("utf-8") for l in lines]
        # namespace / opens in force per block
        ns_stack, opens_stack = [], [[]]
        for b in bl:
            b["module"] = mod
            b["ns"] = ".".join(x for t, x in ns_stack if t == "ns")
            b["opens"] = [o for frame in opens_stack for o in frame]
            b["text"] = "\n".join(text[b["start"] - 1:b["end"]])
            if b["kind"] == "namespace":
                ns_stack.append(("ns", b["name"])); opens_stack.append([])
            elif b["kind"] == "section":
                ns_stack.append(("sec", b["name"])); opens_stack.append([])
            elif b["kind"] == "end":
                if ns_stack:
                    ns_stack.pop(); opens_stack.pop()
            elif b["kind"] == "open":
                opens_stack[-1].append(b["name"])
        mods[mod] = {"blocks": bl, "text": text}
    return mods


def parents(ns):
    out = []
    parts = ns.split(".") if ns else []
    for k in range(len(parts), -1, -1):
        out.append(".".join(parts[:k]))
    return out


def join(p, t):
    return (p + "." + t) if p else t


def resolve_opens(b):
    """Opened namespaces (resolved against the block namespace) and aliases {short: [targets]}."""
    opened, aliases = [], {}
    for o in b["opens"]:
        m = re.match(r"^(\S+)\s*\(([^)]*)\)\s*$", o)
        if m:
            base = m.group(1)
            names = m.group(2).split()
            aliases_base = base
            for nm in names:
                aliases.setdefault(nm, []).append((aliases_base, nm))
            continue
        for part in o.split():
            if part in ("in",):
                continue
            opened.append(part)
    return opened, aliases


def candidates_full(full_names, b, opened, aliases, tok):
    """Lean-style resolution of tok against a set of full names; returns (matches, where)."""
    for p in parents(b["ns"]):
        if not p:
            continue  # the root is collected together with the opens, as in Lean
        f = join(p, tok)
        if f in full_names:
            return [f], "level:" + p
    hit = [tok] if tok in full_names else []
    for o in opened:
        # an opened namespace is itself resolved relative to the block namespace
        for p in parents(b["ns"]):
            f = join(join(p, o), tok)
            if f in full_names:
                hit.append(f)
    head = tok.split(".")[0]
    for base, nm in aliases.get(head, []):
        for p in parents(b["ns"]):
            f = join(join(p, base), tok)
            if f in full_names:
                hit.append(f)
    return sorted(set(hit)), "opens"


def main():
    mods = load()
    alldecl = []  # (module, block)
    for mod in ORDER:
        for b in mods[mod]["blocks"]:
            if is_decl(b) and b["name"]:
                alldecl.append((mod, b))

    def visible(mod_b):
        idx = ORDER.index(mod_b)
        vis = {}
        for mod, b in alldecl:
            if ORDER.index(mod) < idx and not b["private"]:
                vis[b["full"]] = (mod, b)
            elif mod == mod_b:
                vis[b["full"]] = (mod, b)
        return vis

    field_decls = {}
    for mod, b in alldecl:
        parts = b["full"].split(".")
        if len(parts) >= 2 and parts[-2][:1].isupper():
            field_decls.setdefault(parts[-1], []).append(b["full"])

    edges = {}
    rows = []
    for mod in ORDER:
        vis = visible(mod)
        names = set(vis)
        for b in mods[mod]["blocks"]:
            if not (is_decl(b) or b["kind"] == "print"):
                continue
            opened, aliases = resolve_opens(b)
            refs = set()
            body = b["text"]
            # drop the declared name itself from the first declaration line
            for tok in set(TOKEN_RE.findall(body)):
                tok = tok.strip(".")
                if not tok or tok[0].isdigit():
                    continue
                hit, where = candidates_full(names, b, opened, aliases, tok)
                if not hit and "." in tok:
                    hit, where = candidates_full(names, b, opened, aliases, tok.split(".")[0])
                    for fld in tok.split(".")[1:]:
                        for f in field_decls.get(fld, []):
                            if f in names:
                                refs.add(f + " (field-notation, loose)")
                for f in hit:
                    if f != b["full"]:
                        refs.add(f)
                if not hit and "." not in tok:
                    for f in field_decls.get(tok, []):
                        if f in names and f != b["full"]:
                            refs.add(f + " (field-notation, loose)")
            if b["kind"] == "print":
                hit, _ = candidates_full(names, b, opened, aliases, b["name"])
                refs |= set(hit)
            k = (mod, key(b))
            edges[k] = sorted(refs)
            rows.append((mod, b["start"], b["end"], b["kind"], "private" if b["private"] else "",
                         b["full"] if b["kind"] != "print" else "#print axioms " + b["name"], ", ".join(sorted(refs))))
    with open(os.path.join(A, "deps_edges.tsv"), "w") as f:
        f.write("module\tstart\tend\tkind\tprivate\tdeclaration\treferences (growth-side, source environment)\n")
        for r in rows:
            f.write("\t".join(map(str, r)) + "\n")

    # closure of the targets
    full_to_key = {}
    for mod, b in alldecl:
        full_to_key[b["full"]] = (mod, key(b))
    todo = []
    for t in TARGETS:
        todo.append(full_to_key[t])
    for mod in WHOLE_TARGET_MODULES:
        for b in mods[mod]["blocks"]:
            if is_decl(b) or b["kind"] == "print":
                todo.append((mod, key(b)))
    need = set()
    while todo:
        k = todo.pop()
        if k in need:
            continue
        need.add(k)
        for r in edges.get(k, []):
            if r.endswith(" (field-notation, loose)"):
                continue  # loose edges are reported, not followed; compilation settles field notation
            if r in full_to_key:
                todo.append(full_to_key[r])
    kept = set()
    for mod in ORDER:
        for b in mods[mod]["blocks"]:
            if not (is_decl(b) or b["kind"] == "print"):
                continue
            ks = KEEP[mod]
            if ks == "ALL" or key(b) in ks:
                kept.add((mod, key(b)))
    with open(os.path.join(A, "deps_closure.txt"), "w") as f:
        f.write("needed by the D3 targets (transitive, by source-environment resolution), per module:\n")
        for mod in ORDER:
            ns = sorted(k[1] for k in need if k[0] == mod)
            f.write("  %s (%d): %s\n" % (mod, len(ns), ", ".join(ns)))
        miss = sorted(need - kept)
        extra = sorted(kept - need)
        f.write("\nneeded but NOT kept (must be empty): %d %s\n" % (len(miss), miss))
        f.write("kept but not needed by the targets (whole-file copies or kept #print lines): %d\n" % len(extra))
        for k in extra:
            f.write("  %s\n" % (k,))
        f.write("\nloose field-notation edges from KEPT declarations to NOT-kept declarations (not followed;\n"
                "a real one would be a compile error in the reduced chain):\n")
        nloose = 0
        for k in sorted(kept):
            for r in edges.get(k, []):
                if r.endswith(" (field-notation, loose)"):
                    f0 = r.replace(" (field-notation, loose)", "")
                    if f0 in full_to_key and full_to_key[f0] not in kept:
                        nloose += 1
                        f.write("  %s -> %s\n" % (k, f0))
        f.write("  total %d\n" % nloose)
    print("needed", len(need), "kept", len(kept), "needed-not-kept", len(need - kept), "kept-not-needed",
          len(kept - need))

    # collision check: kept text vs omitted declarations (and Reflection/ReflectionLap library names)
    omitted = {}
    for mod, b in alldecl:
        if (mod, key(b)) not in kept:
            omitted[b["full"]] = (mod, b)
    lib = []
    for line in open(os.path.join(A, "lib_decls.tsv")):
        p = line.rstrip("\n").split("\t")
        if p[0] in ("TurmiteLean.Parity.Reflection", "TurmiteLean.Parity.ReflectionLap") and p[4]:
            lib.append((p[0], p[4], p[2], "private" in p[3]))
    lib_public = {full: m for m, full, kind, priv in lib if not priv}
    out = []
    precise = 0
    loose = 0
    omitted_last = {}
    for full, (mod, b) in omitted.items():
        omitted_last.setdefault(full.split(".")[-1], []).append(full)
    for full in lib_public:
        omitted_last.setdefault(full.split(".")[-1], []).append(full + " [lib]")
    for mod in ORDER:
        if KEEP[mod] == set():
            continue
        idx = ORDER.index(mod)
        # omitted declarations visible from this module in the SOURCE environment
        vis = {}
        for full, (m2, b2) in omitted.items():
            if (ORDER.index(m2) < idx and not b2["private"]) or m2 == mod:
                vis[full] = m2
        if idx > ORDER.index("PairedReturns"):
            for full, m2 in lib_public.items():
                vis[full] = m2
        names = set(vis)
        for b in mods[mod]["blocks"]:
            if (mod, key(b)) not in kept:
                continue
            opened, aliases = resolve_opens(b)
            if mod == "Clock" and b["start"] > 144:
                aliases.setdefault("partitionDebt", []).append(("DebtGrowth", "partitionDebt"))
                aliases.setdefault("cost", []).append(("DebtGrowth", "cost"))
                aliases.setdefault("excess", []).append(("DebtGrowth", "excess"))
            for tok in sorted(set(TOKEN_RE.findall(b["text"]))):
                tok = tok.strip(".")
                if not tok or tok[0].isdigit():
                    continue
                for t in {tok, tok.split(".")[0]}:
                    hit, where = candidates_full(names, b, opened, aliases, t)
                    if hit:
                        precise += 1
                        out.append("PRECISE %s %s line %d token %s -> %s (%s)" % (mod, key(b), b["start"], t,
                                                                                  hit, where))
                for comp in tok.split("."):
                    for f in omitted_last.get(comp, []):
                        fl = f.replace(" [lib]", "")
                        if fl in names:
                            loose += 1
                            out.append("loose   %s %s line %d token %s ~ %s" % (mod, key(b), b["start"], tok, f))
    with open(os.path.join(A, "collision_check.txt"), "w") as f:
        f.write("precise hits: %d (must be 0)\nloose hits (same last name component; inspected by hand): %d\n\n"
                % (precise, loose))
        for line in out:
            f.write(line + "\n")
    print("collision precise", precise, "loose", loose)

    # decide / rfl / kernel scan of kept text
    with open(os.path.join(A, "kept_decide_rfl.txt"), "w") as f:
        for mod in ORDER:
            for b in mods[mod]["blocks"]:
                if (mod, key(b)) not in kept:
                    continue
                for off, line in enumerate(b["text"].split("\n")):
                    if re.search(r"\bdecide\b|\brfl\b|\+kernel|native_decide|#eval|#reduce", line):
                        f.write("%s\t%s\tline %d\t%s\n" % (mod, key(b), b["start"] + off, line.strip()))


if __name__ == "__main__":
    main()
