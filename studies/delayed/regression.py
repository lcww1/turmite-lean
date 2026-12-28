"""Build literal equality checks independently of the Lean clock constructor."""
import csv
import itertools
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
NAMES = """chain_at labels_ok Code.cycle literal shifted_excluded
Window.reads_clock Window.site_clock Window.local_window Window.layer_finite
Window.beyond_le Window.upper Window.some_site_forever
Code.project_step Code.project_walk Code.lower Code.order
Code.initial Code.one_step Code.trajectory Code.radius_eq Code.lower_bound
recurrent_exclusion Code.growth finite_start from_blank Code.blank_home
Code.blank_upper Code.power_eq Code.power_start five_left reflect_step reflect_walk Code.opposite""".split()


def catalogue():
    literals = ['L' + ''.join(tail) for k in range(16) for tail in itertools.product('LR', repeat=k)]
    words = [w for w in literals if re.fullmatch(r'(?:L{3,}RR)+L*', w)]
    with (HERE.parent / "logarithmic/theorems.csv").open() as f:
        original = [row["word"] for row in csv.DictReader(f)]
    if len(words) != 167 or words != original or "LLRRL" in words:
        raise ValueError("Original logarithmic catalogue mismatch")
    # Long initial runs, unequal internal blocks, nonempty suffix and long wrap.
    return words + ["L"*37 + "RR", "LLLRR" + "L"*19 + "RRLL",
                    "LLLLLRRLLLRR" + "L"*41]


def instance(w, mirror):
    *runs, suffix = w.split("RR")
    extra = [len(block)-3 for block in runs]
    if not runs or min(extra) < 0 or set("".join([*runs, suffix])) != {"L"}:
        raise ValueError(w)
    b = "false" if mirror else "true"
    if mirror:
        w = w.translate(str.maketrans("LR", "RL"))
    turns = ",".join(".left" if a == "L" else ".right" for a in w)
    return f"""example (w : Word) (h : w.turns = [{turns}])
    (s : State) (v : Valid w s) (p : Painted s) : Growth w s :=
  finite_start {b} {extra[0]} {extra[1:]} {len(suffix)} w (h.trans (by decide +kernel)) s v p
"""


def generate():
    cases = [instance(w, b) for w in catalogue() for b in (False, True)]
    return """import Corollaries
import Reflection
namespace TurmiteLean.Highways.Delayed
open Memory
set_option maxRecDepth 4096
""" + "\n".join(cases) + "\nend TurmiteLean.Highways.Delayed\n"


def audit():
    prefix = "TurmiteLean.Highways.Delayed."
    names = [n if n.startswith("Window.") else prefix+n for n in NAMES]
    return names, "import Regression\n" + "".join(f"#print axioms {n}\n" for n in names)
