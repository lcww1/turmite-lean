"""Check Lean's three short-rule endpoint pairs using the local Turmite Golly bridge.

Run from the Lean project after building the theorem module. All generated rules,
requests, macrocell files and logs go into a new temporary directory. No history
statistics are compared.
"""

import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    bridge_path = Path(sys.argv[1]).resolve()
    sys.path.insert(0, str(bridge_path / "src"))
    import bridge

    for executable in (bridge.BGOLLY, bridge.CPU):
        if not Path(executable).is_file():
            raise FileNotFoundError(executable)
    output = Path(tempfile.mkdtemp(prefix="turmite-single-right-")).resolve()
    print("Writing independent endpoints to", output, flush=True)
    # The pinned CPU and bgolly executables were resolved on import. Only
    # the bridge's generated-file root (also used for relative logs) changes.
    bridge.ROOT = output
    script = Path(__file__).with_name("CheckAtlas.lean")
    data = subprocess.check_output(["lake", "env", "lean", "--run", script, "--seeds"], text=True)
    states = [bridge.normalise(json.loads(line)) for line in data.splitlines()]
    if len(states) != 6:
        raise ValueError("Expected exactly three pairs of physical states")
    for seed, expected in zip(states[::2], states[1::2]):
        target = expected["step"]
        case = output / (seed["rule"] + "-" + str(target))
        bridge.dump(case / "seed.json", seed)
        bridge.dump(case / "lean.json", expected)
        cpu, records = bridge.run_cpu(seed, [target], case)
        golly, actual = bridge.run_golly(seed, target, case)
        if cpu["status"] != "PASS" or golly["status"] != "PASS":
            raise RuntimeError((cpu, golly))
        bridge.dump(case / "golly.json", actual)
        for engine, result in [("CPU", records[0]["state"]), ("Golly", actual)]:
            diff = bridge.compare(expected, result)
            if diff["status"] != "PASS":
                raise ValueError((engine, diff))
        print(case.name, "Lean = CPU = Golly", expected["head"], bridge.digest(expected))


if __name__ == "__main__":
    main()
