"""Non-overwriting D5b.4b gate audit; frozen sources/evidence are read only."""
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

EVIDENCE = ROOT / "docs/phase3_D5b4b_evidence"
OLD = ROOT / "docs/phase3_D5b3_evidence/final"
PHASE2 = ROOT / "docs/phase2_D4b_evidence/final"
PREFIX = "TurmiteLean.Phase3."
IMPORTS = ["GammaStar", "GammaStarExamples", "GammaPieces", "CompanionIncidence", "GammaPhysicalExamples", "CompanionHypergraph"]
GATE_LENGTH = {"G1": 2, "G2": 3, "G3": 5, "G4": 6, "G5": 6}
PHYSICAL_CONTROLS = {
    "G1": {"GammaStarExamples": ["single_blank_star", "single_shared_star", "single_shared_distinct_gamma_arcs",
        "c1_star", "adjacent_star_positive", "adjacent_star_negative", "empty_no_marking"]},
    "G2": {"GammaStarExamples": ["single_shared_two_gamma_pieces", "c1_one_gamma_piece", "single_shared_self_fixed"]},
    "G3": {"GammaStarExamples": ["single_site_rotation_fixed", "c1_site_rotation", "adjacent_empty_same_site"],
        "GammaPhysicalExamples": ["triple_first_returns", "triple_terminates", "triple_extracted_matching",
            "triple_star", "triple_site_rotation", "triple_rotation_forward_inverse_differ", "triple_three_actual_final_curves",
            "two_piece_first_returns", "two_piece_terminates", "two_piece_extracted_matching", "two_piece_star",
            "two_piece_companion_flanks", "two_piece_flank_pieces_distinct", "two_piece_outgoing_end_factor_moves"]},
    "G4": {"GammaStarExamples": ["single_shared_two_piece_components", "single_unary_attachment",
        "adjacent_distinct_identical_hyperedges", "c1_repeated_companion_darts"],
        "GammaPhysicalExamples": ["two_piece_non_unary_edge", "two_piece_site_component_connected"]},
    "G5": {"GammaStarExamples": ["c1_one_component_two_final_curves", "c1_final_to_piece_not_injective",
        "c1_affected_to_piece_not_injective", "single_shared_isolated_final_orbit", "single_shared_different_curves_same_cell"]},
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def preserve(manifest, gate, compare_blobs=False):
    d1.preserve(manifest["v2_baseline"], compare_blobs=compare_blobs)
    assert len(manifest["frozen_sha256"]) == 1249
    for relative, expected in manifest["frozen_sha256"].items():
        if relative in manifest["authorised_updates"]:
            entry = manifest["authorised_updates"][relative]
            original = base64.b64decode(entry["original_bytes_base64"])
            assert hashlib.sha256(original).hexdigest() == expected == entry["original_sha256"]
            if relative.endswith("All.lean"):
                revised = original + b"".join(("import TurmiteLean.Phase3." + name + "\n").encode()
                    for name in IMPORTS[:GATE_LENGTH[gate]])
            else:
                revised = original.replace(b"# D5b.3 audit:", b"# D5b.4b audit:").replace(b"verify_D5b3.py", b"verify_D5b4.py")
            assert (ROOT / relative).read_bytes() == revised, "Unexpected authorised change: " + relative
        else:
            assert sha(ROOT / relative) == expected, "Changed accepted file: " + relative


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gate", choices=list(GATE_LENGTH), default="G5")
    parser.add_argument("--out", type=Path, default=EVIDENCE / "final")
    parser.add_argument("--prior", type=Path, help="Previous passed gate for individual type/dependency preservation")
    args = parser.parse_args()
    out = args.out.resolve()
    assert out.is_relative_to(EVIDENCE) or out.is_relative_to(ROOT / ".lake/phase3_D5b4b")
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
        assert len(old_named) == 297 and sum(i["kind"] == "theorem" for i in old_named) == 195
        old_names = {i["name"] for i in old_named}
        old_files = {i["file"] for i in old_named} | {"TurmiteLean/Phase3/All.lean"}
        new_files = {"TurmiteLean/Phase3/" + name + ".lean" for name in IMPORTS[:GATE_LENGTH[args.gate]]}
        sources = sorted((ROOT / "TurmiteLean/Phase3").rglob("*.lean"))
        assert {str(p.relative_to(ROOT)) for p in sources} == old_files | new_files, "Unexpected module/scope"
        infrastructure = sorted((ROOT / "scripts/phase3").rglob("*.lean"))
        v.scan(sources + infrastructure)
        named = d1.declarations(sources)
        assert [i for i in named if i["name"] in old_names] == old_named
        added_named = [i for i in named if i["name"] not in old_names]
        new_names = {i["name"] for i in added_named}
        v.write_json(out / "phase3_declarations.json", named)
        v.write_json(out / "D5b4b_declarations.json", added_named)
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
            (out / ("D5b4b_" + kind + "_statements.txt")).write_text("\n".join(types[i["name"]] for i in items) + "\n")
        records = v.audit_records(run("combined_kernel_audit", ["lake", "env", "lean", "scripts/phase3/KernelAudit.lean"]))
        old_records = v.audit_records((OLD / "combined_kernel_audit.txt").read_text())
        phase2_records = v.audit_records((PHASE2 / "combined_kernel_audit.txt").read_text())
        assert len(old_records) == 2515 and len(phase2_records) == 2114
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
        assert len(prior_types) == 401
        for name,value in prior_types.items(): assert all_types.get(name) == value, "Changed prior generated type: " + name
        if args.prior:
            prior = args.prior.resolve()
            assert prior.is_relative_to(EVIDENCE) or prior.is_relative_to(ROOT / ".lake/phase3_D5b4b")
            assert json.loads((prior / "verification_summary.json").read_text())["status"] == "PASS"
            for name,value in v.audit_records((prior / "combined_kernel_audit.txt").read_text()).items():
                assert records.get(name) == value, "Changed preceding-gate dependency: " + name
            for name,value in v.signatures((prior / "Phase3AllConstantChecks.txt").read_text()).items():
                assert all_types.get(name) == value, "Changed preceding-gate type: " + name
        v.write_json(out / "D5b4b_generated_constants.json", sorted(set(additions) - new_names))
        (out / "D5b4b_all_constant_statements.txt").write_text("\n".join(all_types[n] for n in additions) + "\n")
        (out / "D5b4b_kernel_audit.txt").write_text("\n".join(additions.values()) + "\n")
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
        if args.gate == "G5":
            for name in ["self_then_single_configuration", "pieceSiteComponentBijection", "final_to_piece_surjective",
                    "piece_block_successor", "piece_block_predecessor", "pieceRestriction", "PieceRestrictedOrbit",
                    "pieceOrbitDecomposition", "piece_decomposition_transfer", "affected_curve_to_piece_surjective",
                    "isolated_piece_unique_final_fibre", "isolated_piece_unique_affected_fibre"]:
                assert PREFIX + name in types, "Missing core result: " + name
        v.write_json(out / "physical_example_results.json", {"status":"KERNEL_PASS",
            "physical_certificates_by_checkpoint":certified,
            "all_example_theorem_types_including_generic_helpers":controls,
            "uncertified_optional_controls":["two-Self-site split-then-join frame; paper proof and D5b.4a finite calculation only"],
            "excluded":["compressed Gamma slot permutation", "planar topology", "LLRR dynamics", "D5b.5 growth"]})
        preserve(manifest, args.gate, compare_blobs=True)
        summary.update(status="PASS", phase3_named=len(named), phase3_theorems=sum(i["kind"]=="theorem" for i in named),
            phase3_records=len(phase_records), D5b4b_named=len(added_named), D5b4b_theorems=sum(i["kind"]=="theorem" for i in added_named),
            D5b4b_records=len(additions), combined_records=len(records), accepted_Phase3_names_preserved=297,
            accepted_Phase3_records_preserved=401, archived_signatures_preserved=738, archived_records_preserved=1552,
            phase2_names_preserved=466, phase2_records_preserved=2114, archived_readonly_commands=59,
            frozen_files_preserved=1247, authorised_existing_updates=list(manifest["authorised_updates"]),
            archived_blobs_preserved=871, reference_hashes_preserved=6, allowed_foundations=sorted(v.FOUNDATIONS),
            library_packages=[], source_hashes={str(p.relative_to(ROOT)):sha(p) for p in sources + infrastructure},
            verifier_sha256=sha(Path(__file__).resolve()), previous_gate_preserved=str(args.prior) if args.prior else None)
        save()
        v.write_json(out / "authorised_update_results.json", {p:{"original_sha256":manifest["frozen_sha256"][p],
            "updated_sha256":sha(ROOT/p)} for p in manifest["authorised_updates"]})
        v.write_json(out / "output_hashes.json", {str(p.relative_to(out)):sha(p) for p in sorted(out.rglob("*")) if p.is_file()})
        print("PASS " + args.gate + ": " + str(len(added_named)) + " new names, " + str(len(additions)) + " new records; all accepted baselines preserved.")
    except Exception as error:
        summary.update(status="FAIL", error=str(error))
        save()
        raise


if __name__ == "__main__":
    main()
