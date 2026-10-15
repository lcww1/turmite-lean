"""Independent, non-overwriting D5b.3 audit of all nested Phase III modules.

Uses Python's standard library and the pinned Lean/Lake toolchain. Exact type and
dependency inventories are reproducible; timings/build-cache logs are run-specific.
The prior milestone verifiers, probes and historical outputs are read, never rewritten.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import base64
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts/phase3"))
import verify_phase2 as v
import verify_D5b1 as d1

EVIDENCE = ROOT / "docs/phase3_D5b3_evidence"
OLD = ROOT / "docs/phase3_D5b2_evidence/final"
PHASE2 = ROOT / "docs/phase2_D4b_evidence/final"
PREFIX = "TurmiteLean.Phase3."


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def preserve(manifest, compare_blobs=False):
    d1.preserve(manifest["D5b2_manifest"]["v2_baseline"], compare_blobs=compare_blobs)
    updates = manifest["authorised_updates"]
    assert set(updates) == {"TurmiteLean/Phase3/All.lean", "scripts/verify_phase3.sh"}
    for relative, expected in manifest["frozen_sha256"].items():
        if relative in updates:
            original = base64.b64decode(updates[relative]["original_bytes_base64"])
            assert hashlib.sha256(original).hexdigest() == expected == updates[relative]["original_sha256"]
            if relative.endswith("All.lean"):
                revised = original + b"import TurmiteLean.Phase3.InteractionBlocks\nimport TurmiteLean.Phase3.InteractionBlocksExamples\n"
            else:
                revised = original.replace(b"# D5b.2 audit:", b"# D5b.3 audit:").replace(b"verify_D5b2.py", b"verify_D5b3.py")
            assert (ROOT / relative).read_bytes() == revised, "Unexpected authorised-file change: " + relative
            expected = updates[relative]["updated_sha256"]
        assert sha(ROOT / relative) == expected, "Changed frozen input: " + relative
    assert len(manifest["frozen_sha256"]) == 1076


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=EVIDENCE / "final")
    args = parser.parse_args()
    out = args.out.resolve()
    assert out.is_relative_to(EVIDENCE) or out.is_relative_to(ROOT / ".lake/phase3_D5b3"), "Use a fresh D5b.3 output directory"
    assert out != EVIDENCE
    manifest = json.loads((EVIDENCE / "preservation_manifest.json").read_text())
    assert not any((ROOT / p).is_relative_to(out) for p in manifest["frozen_sha256"])
    out.mkdir(parents=True, exist_ok=True)
    generated = ROOT / ".lake/phase3_D5b3/generated"
    generated.mkdir(parents=True, exist_ok=True)
    summary = {"status": "RUNNING", "commands": [], "historical_writer_wrappers_run": False}

    def save():
        v.write_json(out / "verification_summary.json", summary)

    def run(label, command):
        print("Running " + label, flush=True)
        started = datetime.now(timezone.utc).isoformat()
        timer = time.monotonic()
        result = subprocess.run(command, cwd=ROOT, env=d1.ENV, capture_output=True)
        path = out / (label + ".txt")
        data = result.stdout + result.stderr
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
            "TurmiteLean/Phase3/RoutingHypergraph.lean", "TurmiteLean/Phase3/RoutingHypergraphExamples.lean",
            "TurmiteLean/Phase3/InteractionBlocks.lean", "TurmiteLean/Phase3/InteractionBlocksExamples.lean",
            "TurmiteLean/Phase3/All.lean"}, "Unexpected D5 stage/module"
        infrastructure = sorted((ROOT / "scripts/phase3").rglob("*.lean"))
        v.scan(sources + infrastructure)
        named = d1.declarations(sources)
        old_named = json.loads((OLD / "phase3_declarations.json").read_text())
        assert len(old_named) == 144
        old_names = {item["name"] for item in old_named}
        assert [item for item in named if item["name"] in old_names] == old_named
        new_named = [item for item in named if item["name"] not in old_names]
        assert {item["file"] for item in new_named} == {
            "TurmiteLean/Phase3/InteractionBlocks.lean", "TurmiteLean/Phase3/InteractionBlocksExamples.lean"}
        v.write_json(out / "phase3_declarations.json", named)
        v.write_json(out / "D5b3_declarations.json", new_named)
        assert "version 4.34.1" in run("lean_version", ["lean", "--version"])
        run("lake_version", ["lake", "--version"])
        run("phase3_build", ["lake", "build", "TurmiteLean.Phase3.All"])
        run("lake_build", ["lake", "build"])
        for path in sources:
            run("compile_" + path.stem, ["lake", "env", "lean", str(path.relative_to(ROOT))])
        types = probe("Phase3StatementChecks", [item["name"] for item in named])
        assert set(types) == {item["name"] for item in named}
        old_types = v.signatures((OLD / "Phase3StatementChecks.txt").read_text())
        assert len(old_types) == 144
        for name, value in old_types.items():
            assert types.get(name) == value, "Changed prior Phase III type: " + name
        new_theorems = [item for item in new_named if item["kind"] == "theorem"]
        (out / "D5b3_declaration_statements.txt").write_text("\n".join(types[item["name"]] for item in new_named) + "\n")
        (out / "D5b3_theorem_statements.txt").write_text("\n".join(types[item["name"]] for item in new_theorems) + "\n")
        kernel = run("combined_kernel_audit", ["lake", "env", "lean", "scripts/phase3/KernelAudit.lean"])
        records = v.audit_records(kernel)
        old_records = v.audit_records((OLD / "combined_kernel_audit.txt").read_text())
        old_phase_records = v.audit_records((OLD / "phase3_kernel_audit.txt").read_text())
        phase2_records = v.audit_records((PHASE2 / "combined_kernel_audit.txt").read_text())
        assert len(old_records) == 2282 and len(old_phase_records) == 168 and len(phase2_records) == 2114
        for name, value in old_records.items():
            assert records.get(name) == value, "Changed pre-D5b.3 dependency: " + name
        assert {name: value for name, value in records.items() if not name.startswith(PREFIX)} == phase2_records
        additions = {name: value for name, value in records.items() if name not in old_records}
        assert additions and all(name.startswith(PREFIX) for name in additions)
        assert {item["name"] for item in new_named} <= set(additions)
        phase_records = {name: value for name, value in records.items() if name.startswith(PREFIX)}
        all_types = probe("Phase3AllConstantChecks", list(phase_records))
        assert set(all_types) == set(phase_records)
        for name, value in types.items():
            assert all_types[name] == value
        old_all_types = v.signatures((OLD / "Phase3AllConstantChecks.txt").read_text())
        assert len(old_all_types) == 168
        for name, value in old_all_types.items():
            assert all_types.get(name) == value, "Changed prior Phase III generated/named constant type: " + name
        for stage, count, generated_count in [("D5b1",78,6),("D5b2",90,18)]:
            prior = ROOT / ("docs/phase3_" + stage + "_evidence/final")
            signature_file = "Phase3AllConstantChecks.txt" if stage == "D5b1" else "D5b2_all_constant_statements.txt"
            record_file = "phase3_kernel_audit.txt" if stage == "D5b1" else "D5b2_kernel_audit.txt"
            prior_types = v.signatures((prior / signature_file).read_text())
            prior_records = v.audit_records((prior / record_file).read_text())
            assert len(prior_types) == count and len(prior_records) == count
            for name,value in prior_types.items(): assert all_types.get(name) == value, stage + ": " + name
            for name,value in prior_records.items(): assert records.get(name) == value, stage + ": " + name
            generated_file = "phase3_generated_constants.json" if stage == "D5b1" else "D5b2_generated_constants.json"
            assert len(json.loads((prior / generated_file).read_text())) == generated_count
        old_generated = json.loads((OLD / "phase3_generated_constants.json").read_text())
        assert len(old_generated) == 24 and set(old_generated) <= set(all_types)
        new_generated = sorted(set(additions) - {item["name"] for item in new_named})
        v.write_json(out / "D5b3_generated_constants.json", new_generated)
        v.write_json(out / "phase3_generated_constants.json", sorted(set(phase_records) - set(types)))
        (out / "D5b3_all_constant_statements.txt").write_text("\n".join(all_types[name] for name in additions) + "\n")
        (out / "D5b3_kernel_audit.txt").write_text("\n".join(additions.values()) + "\n")
        (out / "phase3_kernel_audit.txt").write_text("\n".join(phase_records.values()) + "\n")
        for label, baseline_path, count in [
            ("PreservedPhase2StatementChecks", PHASE2 / "Phase2StatementChecks.txt", 466),
            ("PreservedPhase2AllConstantChecks", PHASE2 / "Phase2AllConstantChecks.txt", 562),
            ("PreservedArchiveStatementChecks", ROOT / "docs/closure_evidence/c2_theorem_statements.txt", 738),
        ]:
            frozen_types = v.signatures(baseline_path.read_text())
            assert len(frozen_types) == count
            assert probe(label, list(frozen_types)) == frozen_types, "Changed frozen type: " + label
            assert (out / (label + ".txt")).read_bytes() == baseline_path.read_bytes()
        c2_records = v.audit_records((ROOT / "docs/closure_evidence/c2_kernel_axiom_audit.txt").read_text())
        assert len(c2_records) == 1552
        assert all(records.get(name) == value for name, value in c2_records.items())
        run("archive_readonly_verification", ["python3", "docs/phase2_closure_evidence/audit_archive.py",
            "--root", ".", "--out", str((out / "archive_readonly").relative_to(ROOT))])
        archived = json.loads((out / "archive_readonly/verification_summary.json").read_text())
        assert archived["status"] == "PASS" and len(archived["commands"]) == 59
        v.scan(sources + infrastructure + sorted(generated.rglob("*.lean")) + sorted(out.rglob("*.lean")))
        assert not json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
        controls = {
            "empty_and_isolated": ["empty_no_components", "empty_selection_no_edges", "empty_selection_isolated"],
            "one_site_join_loop": ["single_join_loop_incidence"],
            "adjacent_empty_segment": ["adjacent_empty_interval_and_distinct_sites"],
            "physical_C1_certificate": ["c1_first_returns", "c1_terminates", "c1_extracted_matching", "c1_old_successor", "c1_final_successor", "c1_factor_tables"],
            "parallel_sites_two_final_orbits": ["c1_parallel_sites", "c1_one_interaction_component", "c1_two_old_and_final_orbits", "c1_final_orbit_map_not_injective", "c1_two_actual_final_curves"],
            "order_independence_negative": ["c1_orders_same_permutation_blocks", "orders_same_final_different_first_event"],
            "shared_cell_distinct_identities": ["shared_cell_identities_not_collapsed"],
        }
        physical = {}
        for control, short_names in controls.items():
            names = [PREFIX + "InteractionBlocksExamples." + name for name in short_names]
            assert all(name in types and name in additions for name in names)
            physical[control] = {"status": "KERNEL_PASS", "provenance": "actual archived Truchet frames plus newly kernel-certified D5a C1 first returns",
                                 "theorems": names, "exact_types": {name: types[name] for name in names}}
        v.write_json(out / "physical_example_results.json", physical)
        whitespace = []
        for path in [*sources, *infrastructure, Path(__file__).resolve(), ROOT / "scripts/verify_phase3.sh"]:
            result = subprocess.run(["git", "--no-optional-locks", "diff", "--no-index", "--check", "/dev/null", str(path.relative_to(ROOT))],
                                    cwd=ROOT, env=d1.ENV, capture_output=True)
            assert result.returncode in [0, 1] and not result.stdout and not result.stderr, str(path)
            whitespace.append(str(path.relative_to(ROOT)))
        v.write_json(out / "whitespace_checks.json", {"status": "PASS", "files": whitespace})
        preserve(manifest, compare_blobs=True)
        summary.update(status="PASS", phase3_named=len(named), phase3_theorems=sum(x["kind"] == "theorem" for x in named),
            D5b3_named=len(new_named), D5b3_theorems=len(new_theorems), D5b3_constant_records=len(additions),
            D5b3_generated_constants=len(new_generated), phase3_constant_records=len(phase_records),
            combined_records=len(records), D5b1_named_preserved=72, D5b1_theorems_preserved=55,
            D5b1_constant_types_records_preserved=78, D5b1_generated_types_preserved=6,
            D5b2_named_preserved=72, D5b2_theorems_preserved=51, D5b2_constant_types_records_preserved=90, D5b2_generated_types_preserved=18,
            phase2_named_preserved=466, phase2_records_preserved=2114, phase2_additional_types_preserved=562,
            archived_signatures_preserved=738, archived_records_preserved=1552,
            archived_files_preserved=871, pre_existing_files_preserved=len(manifest["frozen_sha256"])-2,
            authorised_existing_file_updates=list(manifest["authorised_updates"]),
            historical_evidence_hashes_unchanged=True, reference_hashes_preserved=6,
            physical_control_groups=7, abstract_control_groups=0, archived_readonly_commands=59,
            allowed_foundations=sorted(v.FOUNDATIONS), library_packages=[],
            tag_objects_targets_index_unchanged=True, whitespace_check="PASS",
            source_hashes={str(p.relative_to(ROOT)): sha(p) for p in sources + infrastructure},
            audit_script_sha256=sha(Path(__file__).resolve()))
        save()
        v.write_json(out / "preservation_results.json", {"status": "PASS", "archived_blobs_checked": 871,
            "pre_existing_files_byte_identical": 1074, "authorised_updates": manifest["authorised_updates"],
            "HEAD": d1.ARCHIVE, "branch": d1.BRANCH, "index_sha256": manifest["D5b2_manifest"]["v2_baseline"]["index_sha256"],
            "v1_tag_object": manifest["D5b2_manifest"]["v2_baseline"]["v1_tag_object"], "v2_tag_object": manifest["D5b2_manifest"]["v2_baseline"]["v2_tag_object"]})
        v.write_json(out / "output_hashes.json", {str(p.relative_to(out)): sha(p)
            for p in sorted(out.rglob("*")) if p.is_file() and p.name != "output_hashes.json"})
        print("PASS: " + str(len(new_named)) + " D5b.3 names, " + str(len(additions)) +
              " new records; archived, D5b.1 and D5b.2 baselines unchanged.")
    except Exception as error:
        summary.update(status="FAIL", error=str(error))
        save()
        raise


if __name__ == "__main__":
    main()
