"""Non-overwriting D5b.4c-b gate audit; frozen sources/evidence are read only."""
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

EVIDENCE = ROOT / "docs/phase3_D5b4c_b_evidence"
OLD = ROOT / "docs/phase3_D5b4b_evidence/final"
PHASE2 = ROOT / "docs/phase2_D4b_evidence/final"
PREFIX = "TurmiteLean.Phase3."
IMPORTS = ["GammaSlots", "GammaSlotExamples", "GammaReturn", "GammaReturnExamples", "GammaReturnFactorisation", "GammaReturnFactorisationExamples", "GammaReturnOrbits", "GammaReturnOrbitExamples"]
GATE_LENGTH = {"R1":2, "R2":4, "R3":6, "R4":8}
PHYSICAL_CONTROLS = {
    "R4":{"GammaReturnOrbitExamples":["blank_native_count","shared_native_count","adjacent_native_count","c1_native_count","triple_native_count","two_piece_native_count","two_piece_full_final_count","two_piece_actual_curve_count","c1_compressed_to_piece_not_injective","c1_two_compressed_orbits_one_component","adjacent_empty_interval_retained"]},
    "R3":{"GammaReturnFactorisationExamples":["triple_physical_fixed","triple_wrong_direction_table","triple_correct_control_count","triple_wrong_control_count","two_piece_wrong_order","two_piece_not_descending","two_piece_correct_and_wrong_counts","adjacent_ids_retained"]},
    "R1":{"GammaSlotExamples":["unary_occupied_slot","unary_slot_rotation_identity","c1_slots_distinct","c1_slot_rotation","c1_product_uses_one_companion","adjacent_identical_support_disjoint_slots","adjacent_empty_slot","triple_slot_rotation","two_piece_site_rotation_y","two_piece_slot_rotation","shared_no_companion_product"]},
    "R2":{"GammaReturnExamples":["blank_return_two_steps","blank_backward_two_steps","shared_return_one_step","shared_backward_table","adjacent_return_table","adjacent_return_times","adjacent_backward_table","c1_return_fixed","c1_return_times","c1_backward_table","triple_return_fixed","triple_return_times","triple_backward_table","two_piece_full_final_table","two_piece_return_table","two_piece_return_times","two_piece_backward_table"]},
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def preserve(manifest, gate, compare_blobs=False):
    d1.preserve(manifest["v2_baseline"],compare_blobs=compare_blobs)
    assert len(manifest["sha256"]) == 1887
    for relative,expected in manifest["sha256"].items():
        if relative in manifest["authorised_updates"]:
            entry=manifest["authorised_updates"][relative]
            original=base64.b64decode(entry["original_bytes_base64"])
            assert hashlib.sha256(original).hexdigest()==expected==entry["original_sha256"]
            if relative.endswith("All.lean"):
                revised=original+b"".join(("import TurmiteLean.Phase3."+name+"\n").encode() for name in IMPORTS[:GATE_LENGTH[gate]])
            else:
                revised=original.replace(b"# D5b.4b audit:",b"# D5b.4c-b audit:").replace(b"verify_D5b4.py",b"verify_D5b4c.py")
            assert (ROOT/relative).read_bytes()==revised,"Unexpected authorised change: "+relative
        else:
            assert sha(ROOT/relative)==expected,"Changed accepted file: "+relative


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gate", choices=list(GATE_LENGTH), default="R4")
    parser.add_argument("--out", type=Path, default=EVIDENCE / "final")
    parser.add_argument("--prior", type=Path, help="Previous passed gate for individual type/dependency preservation")
    args = parser.parse_args()
    out = args.out.resolve()
    assert out.is_relative_to(EVIDENCE) or out.is_relative_to(ROOT / ".lake/phase3_D5b4c_b")
    assert out != EVIDENCE and not out.exists(), "Use a fresh output directory"
    manifest = json.loads((EVIDENCE / "preservation_manifest.json").read_text())
    out.mkdir(parents=True)
    generated = out / "probes"
    generated.mkdir()
    summary = {"status": "RUNNING", "gate": args.gate, "commands": [], "historical_writer_wrappers_run": False}

    def save():
        v.write_json(out / "verification_summary.json", summary)

    def run(label, command):
        print("Running " + label, flush=True)
        started = datetime.now(timezone.utc).isoformat()
        timer = time.monotonic()
        result = subprocess.run(command, cwd=ROOT, env=d1.ENV, capture_output=True)
        data = result.stdout + result.stderr
        path = out / (label + ".txt")
        path.write_bytes(data)
        summary["commands"].append({"label": label, "command": command, "exit_code": result.returncode,
            "started_utc": started, "seconds": round(time.monotonic() - timer, 3), "output_sha256": sha(path)})
        save()
        assert result.returncode == 0, label + ": " + data.decode()[-8000:]
        preserve(manifest, args.gate)
        return data.decode()

    def probe(label, names):
        path = generated / (label + ".lean")
        path.write_text("import TurmiteLean.Phase3.All\nimport TurmiteLean.Phase2.All\n\n" +
            "".join("#check @" + name + "\n" for name in names))
        v.scan([path])
        return v.signatures(run(label, ["lake", "env", "lean", str(path.relative_to(ROOT))]))

    try:
        preserve(manifest, args.gate, compare_blobs=True)
        old_named = json.loads((OLD / "phase3_declarations.json").read_text())
        assert len(old_named) == 747 and sum(i["kind"] == "theorem" for i in old_named) == 490
        old_names = {i["name"] for i in old_named}
        old_files = {i["file"] for i in old_named} | {"TurmiteLean/Phase3/All.lean"}
        new_files = {"TurmiteLean/Phase3/" + name + ".lean" for name in IMPORTS[:GATE_LENGTH[args.gate]]}
        sources = sorted((ROOT / "TurmiteLean/Phase3").rglob("*.lean"))
        assert {str(p.relative_to(ROOT)) for p in sources} == old_files | new_files, "Unexpected module/scope"
        infrastructure = sorted((ROOT / "scripts/phase3").rglob("*.lean"))
        v.scan(sources + infrastructure)
        snapshot=out/"source_snapshot"
        for source in sources+[Path(__file__).resolve(),ROOT/"scripts/verify_phase3.sh"]:
            dest=snapshot/source.relative_to(ROOT)
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(source.read_bytes())
        if args.gate >= "R2":
            return_source=(ROOT/"TurmiteLean/Phase3/GammaReturn.lean").read_text()
            assert return_source.startswith("import TurmiteLean.Phase3.CompanionIncidence\n")
            assert not any("import TurmiteLean.Phase3."+x in return_source for x in ["GammaSlots","GammaReturnFactorisation","CompanionHypergraph"])
        if args.gate == "R4":
            orbit_source=(ROOT/"TurmiteLean/Phase3/GammaReturnOrbits.lean").read_text()
            assert "import TurmiteLean.Phase3.GammaReturnFactorisation" not in orbit_source
        named = d1.declarations(sources)
        assert [i for i in named if i["name"] in old_names] == old_named
        added_named = [i for i in named if i["name"] not in old_names]
        new_names = {i["name"] for i in added_named}
        v.write_json(out / "phase3_declarations.json", named)
        v.write_json(out / "D5b4c_b_declarations.json", added_named)
        assert "version 4.34.1" in run("lean_version", ["lean", "--version"])
        run("lake_version", ["lake", "--version"])
        run("phase3_build", ["lake", "build", "TurmiteLean.Phase3.All"])
        run("lake_build", ["lake", "build"])
        for p in sources:
            run("compile_" + p.stem, ["lake", "env", "lean", str(p.relative_to(ROOT))])
        types = probe("Phase3StatementChecks", [i["name"] for i in named])
        assert set(types) == {i["name"] for i in named}
        old_types = v.signatures((OLD / "Phase3StatementChecks.txt").read_text())
        for name, value in old_types.items(): assert types.get(name) == value, "Changed prior type: " + name
        for kind, items in [("declaration", added_named), ("theorem", [i for i in added_named if i["kind"] == "theorem"])]:
            (out / ("D5b4c_b_" + kind + "_statements.txt")).write_text("\n".join(types[i["name"]] for i in items) + "\n")
        records = v.audit_records(run("combined_kernel_audit", ["lake", "env", "lean", "scripts/phase3/KernelAudit.lean"]))
        old_records = v.audit_records((OLD / "combined_kernel_audit.txt").read_text())
        phase2_records = v.audit_records((PHASE2 / "combined_kernel_audit.txt").read_text())
        assert len(old_records) == 3091 and len(phase2_records) == 2114
        for name,value in old_records.items(): assert records.get(name) == value, "Changed accepted dependency: " + name
        assert {n:a for n,a in records.items() if not n.startswith(PREFIX)} == phase2_records
        additions = {n:a for n,a in records.items() if n not in old_records}
        assert new_names <= set(additions)
        # A new auxiliary must belong to a new declared constant, never an accepted definition.
        for name in additions:
            assert name.startswith(PREFIX) and any(name == n or name.startswith(n + ".") for n in new_names), \
                "New constant in a frozen/unauthorised declaration family: " + name
        phase_records = {n:a for n,a in records.items() if n.startswith(PREFIX)}
        all_types = probe("Phase3AllConstantChecks", list(phase_records))
        assert set(all_types) == set(phase_records)
        for name,value in types.items(): assert all_types[name] == value
        prior_types = v.signatures((OLD / "Phase3AllConstantChecks.txt").read_text())
        assert len(prior_types) == 977
        for name,value in prior_types.items(): assert all_types.get(name) == value, "Changed prior generated type: " + name
        if args.prior:
            prior = args.prior.resolve()
            assert prior.is_relative_to(EVIDENCE) or prior.is_relative_to(ROOT / ".lake/phase3_D5b4c_b")
            assert json.loads((prior / "verification_summary.json").read_text())["status"] == "PASS"
            for name,value in v.audit_records((prior / "combined_kernel_audit.txt").read_text()).items():
                assert records.get(name) == value, "Changed preceding-gate dependency: " + name
            for name,value in v.signatures((prior / "Phase3AllConstantChecks.txt").read_text()).items():
                assert all_types.get(name) == value, "Changed preceding-gate type: " + name
        v.write_json(out / "D5b4c_b_generated_constants.json", sorted(set(additions) - new_names))
        (out / "D5b4c_b_all_constant_statements.txt").write_text("\n".join(all_types[n] for n in additions) + "\n")
        (out / "D5b4c_b_kernel_audit.txt").write_text("\n".join(additions.values()) + "\n")
        (out / "phase3_kernel_audit.txt").write_text("\n".join(phase_records.values()) + "\n")
        for label, path, count in [
            ("PreservedPhase2StatementChecks", PHASE2 / "Phase2StatementChecks.txt", 466),
            ("PreservedPhase2AllConstantChecks", PHASE2 / "Phase2AllConstantChecks.txt", 562),
            ("PreservedArchiveStatementChecks", ROOT / "docs/closure_evidence/c2_theorem_statements.txt", 738)]:
            baseline = v.signatures(path.read_text())
            assert len(baseline) == count and probe(label, list(baseline)) == baseline
            assert (out / (label + ".txt")).read_bytes() == path.read_bytes()
        run("archive_readonly_verification", ["python3", "docs/phase2_closure_evidence/audit_archive.py", "--root", ".",
            "--out", str((out / "archive_readonly").relative_to(ROOT))])
        archived = json.loads((out / "archive_readonly/verification_summary.json").read_text())
        assert archived["status"] == "PASS" and len(archived["commands"]) == 59
        v.scan(sources + infrastructure + sorted(out.rglob("*.lean")))
        assert not json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
        whitespace = []
        for p in [*sources, *infrastructure, Path(__file__).resolve(), ROOT / "scripts/verify_phase3.sh"]:
            result = subprocess.run(["git", "--no-optional-locks", "diff", "--no-index", "--check", "/dev/null", str(p.relative_to(ROOT))],
                cwd=ROOT, env=d1.ENV, capture_output=True)
            assert result.returncode in [0,1] and not result.stdout and not result.stderr, str(p)
            whitespace.append(str(p.relative_to(ROOT)))
        v.write_json(out / "whitespace_checks.json", {"status":"PASS", "files":whitespace})
        controls = {i["name"]:types[i["name"]] for i in added_named if i["kind"] == "theorem" and "Examples." in i["name"]}
        assert controls
        certified = {}
        for checkpoint, groups in PHYSICAL_CONTROLS.items():
            if checkpoint > args.gate:
                continue
            certified[checkpoint] = {}
            for module, names in groups.items():
                for name in names:
                    full_name = PREFIX + module + "." + name
                    assert full_name in controls, "Missing physical certificate: " + full_name
                    certified[checkpoint][full_name] = controls[full_name]
        v.write_json(out / "physical_example_results.json", {"status":"KERNEL_PASS",
            "physical_certificates_by_checkpoint":certified,
            "all_example_theorem_types_including_generic_helpers":controls,
            "uncertified_optional_controls":["two-Self-site split-then-join frame; paper proof and D5b.4a finite calculation only"],
            "excluded":["planar topology", "LLRR dynamics", "D5b.5 growth"]})
        preserve(manifest, args.gate, compare_blobs=True)
        summary.update(status="PASS", phase3_named=len(named), phase3_theorems=sum(i["kind"]=="theorem" for i in named),
            phase3_records=len(phase_records), D5b4c_b_named=len(added_named), D5b4c_b_theorems=sum(i["kind"]=="theorem" for i in added_named),
            D5b4c_b_records=len(additions), combined_records=len(records), accepted_Phase3_names_preserved=747,
            accepted_Phase3_records_preserved=977, archived_signatures_preserved=738, archived_records_preserved=1552,
            phase2_names_preserved=466, phase2_records_preserved=2114, archived_readonly_commands=59,
            frozen_files_preserved=1885, authorised_existing_updates=list(manifest["authorised_updates"]),
            archived_blobs_preserved=871, reference_hashes_preserved=6, allowed_foundations=sorted(v.FOUNDATIONS),
            library_packages=[], source_hashes={str(p.relative_to(ROOT)):sha(p) for p in sources + infrastructure},
            verifier_sha256=sha(Path(__file__).resolve()), previous_gate_preserved=str(args.prior) if args.prior else None)
        save()
        v.write_json(out / "authorised_update_results.json", {p:{"original_sha256":manifest["sha256"][p],
            "updated_sha256":sha(ROOT/p)} for p in manifest["authorised_updates"]})
        for relative, entry in manifest["authorised_updates"].items():
            import difflib
            original=base64.b64decode(entry["original_bytes_base64"]).decode()
            delta="".join(difflib.unified_diff(original.splitlines(keepends=True),(ROOT/relative).read_text().splitlines(keepends=True),fromfile=relative+" (accepted)",tofile=relative+" (gate "+args.gate+")"))
            (out/(Path(relative).name+".authorised.diff")).write_text(delta)
        v.write_json(out / "output_hashes.json", {str(p.relative_to(out)):sha(p) for p in sorted(out.rglob("*")) if p.is_file()})
        print("PASS " + args.gate + ": " + str(len(added_named)) + " new names, " + str(len(additions)) + " new records; all accepted baselines preserved.")
    except Exception as error:
        summary.update(status="FAIL", error=str(error))
        save()
        raise


if __name__ == "__main__":
    main()
