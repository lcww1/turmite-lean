# Phase 2 step 4, analysis: parse A/conform_out.txt; (1) the pretty-printed type of each of the 32 fixed theorems must
# equal, after whitespace normalisation, the corresponding proposition printed in OPEN/targets_fixed_out.txt; (2) every
# one of the 37 public declarations has a #check line and an axiom line using only propext, Classical.choice and
# Quot.sound. Reads named files; writes one new file under A. Starts no process.
import re
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes"
OPEN = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes_inputs_open"

def messages(text):
    msgs = []
    for line in text.split("\n"):
        if line == "":
            continue
        if line.startswith(" ") and msgs:
            msgs[-1] += "\n" + line
        else:
            msgs.append(line)
    return msgs

def norm(s):
    return re.sub(r"\s+", " ", s).strip()

out_text = open(A + "/conform_out.txt", encoding="utf-8").read()
tgt_text = open(OPEN + "/targets_fixed_out.txt", encoding="utf-8").read()
msgs = messages(out_text)
tgts = messages(tgt_text)
res = []
fails = []
def ok(c, m):
    res.append(("PASS  " if c else "FAIL  ") + m)
    if not c:
        fails.append(m)

ok(len(tgts) == 32, "targets_fixed_out.txt holds %d propositions" % len(tgts))
ok(all(t.endswith(" : Prop") for t in tgts), "every target ends with ' : Prop'")
targets = [norm(t[: -len(" : Prop")]) for t in tgts]

public = ["labelDifference", "returnMask", "labelDifference_admissible", "field_eq_toggle",
          "returnMask_visitCount_zero", "returnMask_visitCount_one_zero", "returnMask_not_companion",
          "returnMask_visitCount_two_zero", "returnMask_off_origin_curves", "field_shadow_step", "field_shadow",
          "visitCount_shadow", "visited_shadow_step", "visited_shadow",
          "same_plateau_visited_eq", "firstReturn_odd", "lastReturn_even", "firstReturn_ne_lastReturn",
          "nonempty_proper", "end_strip_records_ne", "collision_margin", "collision_margin_odd",
          "collision_margin_exists", "equal_visited_mem_plateau", "end_strip_isolated", "last_odd_return_mem",
          "last_odd_return_isolated", "third_last_odd_return_mem", "third_last_odd_return_isolated",
          "H4_lower", "H4_unbounded", "tour_H4_mono", "tour_H4_unbounded", "tour_H4_flat_of_no_increase",
          "tour_H4_strict_increase", "late_nonempty_plateau", "infinitely_many_isolated_odd_returns"]
d2 = ["labelDifference_admissible", "field_eq_toggle", "returnMask_visitCount_zero", "returnMask_visitCount_one_zero",
      "returnMask_not_companion", "returnMask_visitCount_two_zero", "returnMask_off_origin_curves", "field_shadow",
      "visitCount_shadow", "visited_shadow",
      "same_plateau_visited_eq", "firstReturn_odd", "lastReturn_even", "firstReturn_ne_lastReturn", "nonempty_proper",
      "end_strip_records_ne", "collision_margin", "collision_margin_odd", "collision_margin_exists",
      "equal_visited_mem_plateau", "end_strip_isolated", "last_odd_return_mem", "last_odd_return_isolated",
      "third_last_odd_return_mem", "third_last_odd_return_isolated",
      "H4_lower", "H4_unbounded", "tour_H4_mono", "tour_H4_unbounded", "tour_H4_strict_increase",
      "late_nonempty_plateau", "infinitely_many_isolated_odd_returns"]
ok(len(public) == 37 and len(d2) == 32, "37 public declarations, 32 fixed theorems")

checks = [m for m in msgs if not m.startswith("'")]
axioms = [m for m in msgs if m.startswith("'")]
ok(len(checks) == 37, "#check messages: %d" % len(checks))
ok(len(axioms) == 37, "axiom messages: %d" % len(axioms))
ok(len(msgs) == 74, "messages in total: %d" % len(msgs))

types = {}
for m in checks:
    name, _, ty = m.partition(" : ")
    types[name] = norm(ty)
ok([m.partition(" : ")[0] for m in checks] == public, "#check messages name the 37 public declarations in order")
for name, tgt in zip(d2, targets):
    ok(types.get(name) == tgt, "type of %s equals the fixed proposition (normalised)" % name)

allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for m in axioms:
    mm = re.match(r"^'TurmiteLean\.Highways\.PlateauSeparation\.([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])$",
                  norm(m))
    if not mm:
        ok(False, "unparsed axiom message: %r" % m[:120])
        continue
    seen.append(mm.group(1))
    used = set() if mm.group(3) is None else {a.strip() for a in mm.group(3).split(",")}
    ok(used <= allowed, "%s uses %s" % (mm.group(1), sorted(used)))
ok(seen == public, "axiom messages name the 37 public declarations in order")
res.append("")
res.append("RESULT: %d failure(s)" % len(fails))
with open(A + "/conform_check.txt", "x", encoding="utf-8") as g:
    g.write("\n".join(res) + "\n")
print("\n".join(res))
