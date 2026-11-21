"""Reproduce the theorem-only count from the retained audit, using Python 3.
Run: python3 theorem_only_closure.py
The dependency index was built from the full export by scripts/index_export.py.
"""

import csv
import hashlib
import json
from pathlib import Path

AUDIT = Path(__file__).resolve().parent
COMMIT = "d16bdf037d935e47792cd69f7ad4be4d0413c998"


def verify_inputs():
    """Check the files against the SHA-256 values recorded by the original audit."""
    inputs = {
        "manifests/audit-material.sha256": [
            "coverage/source-declarations.ndjson",
            "coverage/compiler-helpers.tsv",
            "coverage/full-records.ndjson",
        ],
        "manifests/exports.sha256": ["exports/full.ndjson"],
    }
    hashes = {}
    for manifest, paths in inputs.items():
        entries = {}
        for line in (AUDIT / manifest).read_text().splitlines():
            digest, path = line.split("  ", 1)
            entries[path] = digest
        for path in paths:
            sha = hashlib.sha256()
            with (AUDIT / path).open("rb") as stream:
                for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                    sha.update(chunk)
            hashes[path] = sha.hexdigest()
            if hashes[path] != entries[path]:
                raise ValueError(f"SHA-256 mismatch for {path}")
    return hashes


def main():
    if (AUDIT / "manifests/baseline").read_text().splitlines()[0] != COMMIT:
        raise ValueError("Unexpected audit baseline")
    hashes = verify_inputs()
    with (AUDIT / "coverage/source-declarations.ndjson").open(encoding="utf-8") as stream:
        inventory = [json.loads(line) for line in stream]
    theorems = {name for name, module, kind, safety, deps in inventory if kind == "thm"}
    partials = {name for name, module, kind, safety, deps in inventory if safety != "safe"}
    with (AUDIT / "coverage/compiler-helpers.tsv").open(encoding="utf-8") as stream:
        helpers = {row["name"] for row in csv.DictReader(stream, delimiter="\t")}
    if partials != helpers:
        raise ValueError("Helper list differs from the non-safe project inventory")
    with (AUDIT / "coverage/full-records.ndjson").open(encoding="utf-8") as stream:
        records = {record["name"]: record for record in map(json.loads, stream)}
    for name in theorems:
        if name not in records or records[name]["kind"] != "thm" or records[name]["value"] is None:
            raise ValueError(f"Missing exported theorem or proof body for {name}")

    # Start at project theorems only. Include each root and follow every indexed
    # dependency (types, proof/definition bodies, recursor rules and kernel packages).
    pending = list(theorems)
    reached = set()
    unresolved = set()
    while pending:
        name = pending.pop()
        if name in reached:
            continue
        reached.add(name)
        if name in records:
            pending.extend(records[name]["dependencies"])
        else:
            unresolved.add(name)

    hits = sorted(reached & helpers)
    names_bytes = "".join(name + "\n" for name in sorted(reached)).encode("utf-8")
    result = {
        "commit": COMMIT,
        "verified_input_sha256": hashes,
        "project_theorem_roots": len(theorems),
        "full_export_declarations": len(records),
        "distinct_declarations_in_theorem_closure_including_roots": len(reached),
        "closure_names_sha256_sorted_utf8_one_name_per_line": hashlib.sha256(names_bytes).hexdigest(),
        "compiler_helpers_compared": len(helpers),
        "compiler_helpers_reached": len(hits),
        "reached_helper_names": hits,
        "unresolved_dependency_names": sorted(unresolved),
    }
    print(json.dumps(result, indent=2))
    if hits or unresolved:
        raise SystemExit("Dependency closure verification failed")
    if (len(theorems), len(reached), len(helpers)) != (9967, 17561, 93):
        raise SystemExit("Computed counts differ from the audited result")


if __name__ == "__main__":
    main()
