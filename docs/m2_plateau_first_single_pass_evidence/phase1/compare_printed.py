# Compare, as text with whitespace collapsed, the printed type of each of the 30 target declarations
# (from "#check @name" in conform2_out.txt) with the orchestrator's printed target propositions
# (targets_fixed_out.txt, 30 entries in the order of the file). Reads only those two files and decls_public2.txt.
import re

SP = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad"
A = SP + "/fsp"

order = ["lapSymbols_toggleOn_iff", "rotorOf_lapSymbols_toggleOn_ne_iff", "no_double_pass_of_H1",
         "returnMask_nonempty", "mask_cell_single_pass", "single_pass_in_interval", "firstSinglePass_exists",
         "firstSinglePass_unique", "firstSinglePass_lt", "firstSinglePass_three_le",
         "zero_below", "field_shadow_upto", "visitCount_shadow_upto", "visited_shadow_upto", "mask_not_double_at",
         "mask_positive_iff_singlePass", "rotor_break", "no_toggle_after", "label_shadow_upto",
         "labelDifference_shift", "first_single_pass_shadow",
         "labelDifference_zero_on_gamma", "gap_bound", "gap_bound_parity", "gap_six", "margin_bound",
         "margin_bound_parity", "margin_five", "contact_bounds_exists", "first_single_pass_contact"]


def entries(path):
    out = []
    cur = None
    for line in open(path, encoding="utf-8").read().split("\n"):
        if line == "":
            continue
        if not line.startswith(" "):
            if cur is not None:
                out.append(cur)
            cur = line
        else:
            cur += " " + line
    if cur is not None:
        out.append(cur)
    return [re.sub(r"\s+", " ", e).strip() for e in out]


tgt = entries(SP + "/fsp_inputs_open/targets_fixed_out.txt")
assert len(tgt) == 30, len(tgt)
tgt = [t[: -len(" : Prop")] if t.endswith(" : Prop") else t for t in tgt]

mine = {}
for e in entries(A + "/conform2_out.txt"):
    m = re.match(r"^([A-Za-z_][A-Za-z_0-9']*) : (.*)$", e)
    if m:
        mine[m.group(1)] = m.group(2)

same = 0
for k, name in enumerate(order):
    a = mine.get(name)
    b = tgt[k]
    ok = (a == b)
    same += ok
    print(f"{k + 1:2d} {name}: {'IDENTICAL' if ok else 'DIFFERENT'}")
    if not ok:
        print("   mine  :", a)
        print("   target:", b)
print(f"identical printed statements: {same} of {len(order)}")
