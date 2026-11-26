# Print given lines of given named files. Arguments: path:first[-last] ... (paths relative to the repository).
# Refuses any path under TurmiteLean/ and any name containing Replay. Starts no process.
import sys, os
ROOT = "/Users/liamwelsh/Claude/turmite-lean"
for arg in sys.argv[1:]:
    path, rng = arg.rsplit(":", 1)
    if "Replay" in path or path.startswith("TurmiteLean/") or path.startswith("/"):
        raise SystemExit("refused path: %r" % path)
    if "-" in rng:
        a, b = (int(x) for x in rng.split("-"))
    else:
        a = b = int(rng)
    with open(os.path.join(ROOT, path), "rb") as f:
        lines = f.read().decode("utf-8", errors="replace").split("\n")
    for n in range(a, b + 1):
        print("%s:%d: %s" % (path, n, lines[n - 1] if n - 1 < len(lines) else "<no such line>"))
    print()
