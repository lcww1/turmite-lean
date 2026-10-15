"""Non-destructive D5b.1 audit, using only Python's standard library.

Requires Git, POSIX shell and the pinned Lean/Lake toolchain. Run with
sh scripts/verify_phase3.sh [--out NEW_PROJECT_OUTPUT_DIRECTORY].
Exact statement/dependency inventories are deterministic; timing/build-cache
logs are run-specific. Frozen verifiers and evidence are read, never updated.
"""
import sys
sys.dont_write_bytecode = True
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import verify_phase2 as v

ARCHIVE = "e6121550c13ce1729e5210407831416f4d57f4ba"
V1_ARCHIVE = "c47a5eae91281790758b73ae1269d6a3f1386300"
BRANCH = "phase3-D5-attachments-spec"
PREFIX = "TurmiteLean.Phase3."
EVIDENCE = ROOT / "docs/phase3_D5b1_evidence"
BASELINE = ROOT / "docs/phase2_D4b_evidence/final"
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1", GIT_OPTIONAL_LOCKS="0")
for variable in ["LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH", "PYTHONHOME"]:
    ENV.pop(variable, None)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=ROOT, env=ENV)


def declarations(paths):
    result = []
    for path in paths:
        namespaces = []
        for number, line in enumerate(path.read_text().splitlines(), 1):
            namespace = re.fullmatch(r"namespace\s+([\w.]+)", line)
            ending = re.fullmatch(r"end(?:\s+[\w.]+)?", line)
            match = v.DECLARATION.match(line)
            if namespace:
                namespaces.append(namespace.group(1))
            elif ending:
                assert namespaces, (str(path), number)
                namespaces.pop()
            elif match:
                kind, name = match.groups()
                name = ".".join([*namespaces, name])
                assert name.startswith(PREFIX), "Declaration outside Phase III: " + name
                result.append({"name": name, "kind": kind,
                               "file": str(path.relative_to(ROOT)), "line": number})
            elif re.match(r"^(?:private|protected|opaque)\s+", line):
                raise AssertionError("Unsupported declaration modifier: " + line)
        assert not namespaces, str(path)
    names = [item["name"] for item in result]
    assert names and len(names) == len(set(names)), "Empty/duplicate declaration inventory"
    return result


def preserve(manifest, compare_blobs=False):
    assert manifest["HEAD"] == ARCHIVE
    assert git("rev-parse", "HEAD").strip().decode() == ARCHIVE
    assert git("branch", "--show-current").strip().decode() == BRANCH
    archived = git("ls-tree", "-r", "--name-only", "-z", ARCHIVE).decode().split("\0")[:-1]
    assert len(archived) == 871 and set(archived) <= set(manifest["frozen_sha256"])
    assert len(manifest["frozen_sha256"]) == 873
    assert set(manifest["frozen_sha256"]) - set(archived) == set(manifest["D5a_sha256"])
    for version, commit in [("v1", V1_ARCHIVE), ("v2", ARCHIVE)]:
        tag = "truchet-lean-v1.0-A-C2" if version == "v1" else "truchet-lean-v2.0-D1-D4b"
        assert git("cat-file", "-t", "refs/tags/" + tag).strip() == b"tag"
        assert git("rev-parse", "refs/tags/" + tag).strip().decode() == manifest[version + "_tag_object"]
        assert git("rev-parse", tag + "^{commit}").strip().decode() == commit
    index = Path(git("rev-parse", "--git-path", "index").strip().decode())
    if not index.is_absolute():
        index = ROOT / index
    assert sha(index) == manifest["index_sha256"], "Git index changed"
    assert not git("diff", "--name-only") and not git("diff", "--cached", "--name-only")
    for relative, expected in manifest["frozen_sha256"].items():
        assert sha(ROOT / relative) == expected, "Changed frozen input: " + relative
    for relative in archived if compare_blobs else []:
        assert (ROOT / relative).read_bytes() == git("show", ARCHIVE + ":" + relative), relative
    for path, entry in manifest["reference_hashes"].items():
        assert sha(Path(path)) == entry["sha256"], "Changed protected reference: " + path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=EVIDENCE / "final")
    args = parser.parse_args()
    out = args.out.resolve()
    assert out.is_relative_to(ROOT), "Audit output must remain in this project"
    assert out.is_relative_to(EVIDENCE) or out.is_relative_to(ROOT / ".lake/phase3_D5b1"), "Use a fresh D5b.1 output area"
    assert out != EVIDENCE, "Keep the frozen preservation manifest separate from generated outputs"
    manifest = json.loads((EVIDENCE / "preservation_manifest.json").read_text())
    assert not any((ROOT / path).is_relative_to(out) for path in manifest["frozen_sha256"])
    out.mkdir(parents=True, exist_ok=True)
    generated = ROOT / ".lake/phase3_D5b1/generated"
    generated.mkdir(parents=True, exist_ok=True)
    summary = {"status": "RUNNING", "commands": [], "historical_writer_wrappers_run": False}

    def save():
        v.write_json(out / "verification_summary.json", summary)

    def run(label, command):
        print("Running " + label, flush=True)
        started = datetime.now(timezone.utc).isoformat()
        timer = time.monotonic()
        result = subprocess.run(command, cwd=ROOT, env=ENV, capture_output=True)
        data = result.stdout + result.stderr
        path = out / (label + ".txt")
        path.write_bytes(data)
        summary["commands"].append({"label": label, "command": command, "exit_code": result.returncode,
            "started_utc": started, "finished_utc": datetime.now(timezone.utc).isoformat(),
            "seconds": round(time.monotonic() - timer, 3), "output_sha256": sha(path)})
        save()
        assert result.returncode == 0, label + ": " + data.decode()[-6000:]
        preserve(manifest)
        return data.decode()

    def probe(label, names):
        path = generated / (label + ".lean")
        path.write_text("import TurmiteLean.Phase3.All\nimport TurmiteLean.Phase2.All\n\n" +
                        "".join("#check @" + name + "\n" for name in names))
        v.scan([path])
        (out / path.name).write_bytes(path.read_bytes())
        return v.signatures(run(label, ["lake", "env", "lean", str(path.relative_to(ROOT))]))

    try:
        preserve(manifest, compare_blobs=True)
        sources = sorted((ROOT / "TurmiteLean/Phase3").rglob("*.lean"))
        assert {str(p.relative_to(ROOT)) for p in sources} == {
            "TurmiteLean/Phase3/LocalIncidence.lean", "TurmiteLean/Phase3/LocalIncidenceExamples.lean",
            "TurmiteLean/Phase3/All.lean"}, "Unexpected D5 stage/module"
        infrastructure = sorted((ROOT / "scripts/phase3").rglob("*.lean"))
        v.scan(sources + infrastructure)
        named = declarations(sources)
        v.write_json(out / "phase3_declarations.json", named)
        assert "version 4.34.1" in run("lean_version", ["lean", "--version"])
        run("lake_version", ["lake", "--version"])
        run("phase3_build", ["lake", "build", "TurmiteLean.Phase3.All"])
        run("lake_build", ["lake", "build"])
        for path in sources:
            run("compile_" + path.stem, ["lake", "env", "lean", str(path.relative_to(ROOT))])
        types = probe("Phase3StatementChecks", [item["name"] for item in named])
        assert set(types) == {item["name"] for item in named}
        theorems = [item for item in named if item["kind"] == "theorem"]
        (out / "phase3_theorem_statements.txt").write_text("\n".join(types[item["name"]] for item in theorems) + "\n")
        kernel = run("combined_kernel_audit", ["lake", "env", "lean", "scripts/phase3/KernelAudit.lean"])
        records = v.audit_records(kernel)
        old_records = v.audit_records((BASELINE / "combined_kernel_audit.txt").read_text())
        c2_records = v.audit_records((ROOT / "docs/closure_evidence/c2_kernel_axiom_audit.txt").read_text())
        assert len(old_records) == 2114 and len(c2_records) == 1552
        assert {name: value for name, value in records.items() if not name.startswith(PREFIX)} == old_records
        for name, value in c2_records.items():
            assert records.get(name) == value, "Changed A–C2 dependency: " + name
        added = {name: value for name, value in records.items() if name not in old_records}
        assert added and all(name.startswith(PREFIX) for name in added)
        assert set(types) <= set(added), "Named declarations omitted by aggregate"
        all_types = probe("Phase3AllConstantChecks", list(added))
        assert set(all_types) == set(added), "Generated constant coverage mismatch"
        for name, value in types.items():
            assert all_types[name] == value
        generated_names = sorted(set(added) - set(types))
        v.write_json(out / "phase3_generated_constants.json", generated_names)
        (out / "phase3_kernel_audit.txt").write_text("\n".join(added.values()) + "\n")
        for label, baseline_path, count in [
            ("PreservedPhase2StatementChecks", BASELINE / "Phase2StatementChecks.txt", 466),
            ("PreservedPhase2AllConstantChecks", BASELINE / "Phase2AllConstantChecks.txt", 562),
            ("PreservedArchiveStatementChecks", ROOT / "docs/closure_evidence/c2_theorem_statements.txt", 738),
        ]:
            frozen_types = v.signatures(baseline_path.read_text())
            assert len(frozen_types) == count
            assert probe(label, list(frozen_types)) == frozen_types, "Changed frozen type: " + label
            assert (out / (label + ".txt")).read_bytes() == baseline_path.read_bytes()
        # Run the archived mathematical verification separately, in its read-only form.
        run("archive_readonly_verification", ["python3", "docs/phase2_closure_evidence/audit_archive.py",
            "--root", ".", "--out", str((out / "archive_readonly").relative_to(ROOT))])
        old_summary = json.loads((out / "archive_readonly/verification_summary.json").read_text())
        assert old_summary["status"] == "PASS" and len(old_summary["commands"]) == 59
        v.scan(sources + infrastructure + sorted(generated.rglob("*.lean")))
        assert not json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
        controls = {
            "empty": ["empty_no_objects"],
            "blank_join": ["singleton_actual_arcs", "singleton_physical_old_pairs",
                           "singleton_blank_outgoing", "singleton_blank_flanks", "singleton_final_tables"],
            "shared_split_fixed": ["singleton_shared_outgoing", "singleton_shared_flanks",
                                   "singleton_final_tables", "shared_fixed_flanks_and_arcs"],
            "adjacent_empty_segment": ["adjacent_outgoing_table", "adjacent_old_start_table",
                                       "adjacent_flank_tables", "adjacent_empty_flanks"],
            "shared_cell_distinct_arcs": ["singleton_actual_arcs", "shared_fixed_flanks_and_arcs"],
        }
        results = {}
        for control, short_names in controls.items():
            names = [PREFIX + "LocalIncidenceExamples." + name for name in short_names]
            assert all(name in types and name in added for name in names)
            results[control] = {"status": "KERNEL_PASS", "theorems": names,
                                "exact_types": {name: types[name] for name in names}}
        v.write_json(out / "physical_example_results.json", results)
        preserve(manifest, compare_blobs=True)
        summary.update(status="PASS", phase3_named=len(named), phase3_theorems=len(theorems),
            phase3_constant_records=len(added), phase3_generated_constants=len(generated_names),
            combined_records=len(records), phase2_named_preserved=466, phase2_records_preserved=2114,
            phase2_additional_constant_types_preserved=562, archived_signatures_preserved=738,
            archived_records_preserved=1552, archived_files_preserved=871, approved_D5a_files_preserved=2,
            reference_hashes_preserved=len(manifest["reference_hashes"]),
            allowed_foundations=sorted(v.FOUNDATIONS), physical_control_groups=len(results),
            archived_readonly_commands=len(old_summary["commands"]),
            original_signatures_byte_identical=True, tag_objects_targets_index_unchanged=True,
            source_hashes={str(p.relative_to(ROOT)): sha(p) for p in sources + infrastructure},
            audit_script_sha256=sha(Path(__file__).resolve()), library_packages=[])
        save()
        v.write_json(out / "preservation_results.json", {"status": "PASS", "HEAD": ARCHIVE, "branch": BRANCH,
            "committed_files_blob_identical": 871, "frozen_files_hash_identical": 873,
            "D5a_sha256": manifest["D5a_sha256"], "v1_tag_object": manifest["v1_tag_object"],
            "v2_tag_object": manifest["v2_tag_object"], "index_sha256": manifest["index_sha256"]})
        v.write_json(out / "output_hashes.json", {str(p.relative_to(out)): sha(p)
            for p in sorted(out.rglob("*")) if p.is_file() and p.name != "output_hashes.json"})
        print("PASS: " + str(len(named)) + " Phase III names, " + str(len(added)) +
              " new constant records; all 871 archived files and frozen inventories preserved.")
    except Exception as error:
        summary.update(status="FAIL", error=str(error))
        save()
        raise


if __name__ == "__main__":
    main()
