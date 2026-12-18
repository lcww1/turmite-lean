"""Build the period-18 example or the full prefix atlas in an isolated checkout."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REVISION = "2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="audit the full prefix atlas")
    args = parser.parse_args()
    case = "Atlas" if args.all else "LLRLLR"
    with tempfile.TemporaryDirectory(prefix="turmite-prefix-") as directory:
        root = Path(directory)
        archive = root / "source.tar"
        subprocess.run(["git", "archive", "-o", str(archive), REVISION], cwd=HERE.parents[1], check=True)
        subprocess.run(["tar", "-xf", str(archive)], cwd=root, check=True)
        if (root / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.34.1":
            raise SystemExit("Unexpected toolchain in source archive")
        target = "TurmiteLean.Highways." + case
        subprocess.run(["lake", "build", target], cwd=root, check=True)
        source = (HERE / "PrefixAudit.lean").read_text()
        expected = (HERE / "prefix-axioms.txt").read_text()
        if not args.all:
            source = "import " + target + "\nopen TurmiteLean.Highways\n" + "\n".join(
                row for row in source.splitlines() if row.startswith("#print axioms LLRLLR."))
            expected = "\n".join(row for row in expected.splitlines()
                                 if row.startswith("'TurmiteLean.Highways.LLRLLR."))
        (root / "Audit.lean").write_text(source)
        result = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=root,
                                check=True, text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="")
        if result.stdout.split() != expected.split():
            raise SystemExit("Axiom output differs from the published audit")


if __name__ == "__main__":
    main()
