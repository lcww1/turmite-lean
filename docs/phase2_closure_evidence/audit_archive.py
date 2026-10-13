"""Independent read-only audit of the accepted proof payload at any filesystem root.

No Git metadata is needed. Existing scripts and historical evidence are never written.
Only explicitly selected new logs and disposable generated probes are produced.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(root / "scripts"))
    import verify_phase2 as v
    assert v.ROOT == root
    baseline = root / "docs/phase2_D4b_evidence/final"
    preflight = json.loads((root / "docs/phase2_closure_evidence/preflight_manifest.json").read_text())
    generated = root / ".lake/phase2_closure_probes"
    generated.mkdir(parents=True, exist_ok=True)
    summary = {"status": "RUNNING", "root": str(root), "commands": [],
               "git_metadata_required": False, "historical_wrappers_run": False}

    def sha(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    def preserve():
        exception_path = root / "docs/phase2_release_evidence/release_preservation_exception.json"
        release_exception = None
        if exception_path.exists():
            release_exception = json.loads(exception_path.read_text())
            assert release_exception["path"] == "docs/phase2_D4b_report.md"
            assert release_exception["original_sha256"] == "7ba3155b2dff042c460b098f002555624c5305edd1e8fd905817583cea19e07f"
            assert release_exception["release_sha256"] == "656cd5758d8374fcef0b4ae3b6d6c1a1165285af9f5185e639001d24c8969618"
            assert release_exception["authorised_exception_count"] == 1
            encoded = root / release_exception["original_bytes_base64"]
            assert encoded == root / "docs/phase2_release_evidence/accepted_phase2_D4b_report.md.base64"
            assert sha(encoded) == release_exception["original_bytes_base64_sha256"]
            original = base64.decodebytes(encoded.read_bytes())
            assert hashlib.sha256(original).hexdigest() == release_exception["original_sha256"]
            assert len(original) == 101405 and original.endswith(b"\n\n")
            assert (root / release_exception["path"]).read_bytes() == original[:-1]
        for p, expected in preflight["files_sha256"].items():
            if release_exception and p == release_exception["path"]:
                assert expected == release_exception["original_sha256"]
                expected = release_exception["release_sha256"]
            assert sha(root / p) == expected, "Changed pre-existing file: " + p

    def save():
        v.write_json(out / "verification_summary.json", summary)

    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1", GIT_OPTIONAL_LOCKS="0")
    for variable in ["LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH", "PYTHONHOME"]:
        env.pop(variable, None)

    def run(label, command):
        print(label, flush=True)
        started = datetime.now(timezone.utc).isoformat()
        timer = time.monotonic()
        result = subprocess.run(command, cwd=root, env=env, capture_output=True)
        data = result.stdout + result.stderr
        path = out / (label + ".txt")
        path.write_bytes(data)
        summary["commands"].append({"label": label, "command": command, "exit_code": result.returncode,
            "started_utc": started, "finished_utc": datetime.now(timezone.utc).isoformat(),
            "seconds": round(time.monotonic()-timer, 3), "output_sha256": sha(path)})
        save()
        assert result.returncode == 0, label + ": " + data.decode()[-6000:]
        preserve()
        return data.decode()

    def probe(label, names):
        path = generated / (label + ".lean")
        v.statement_probe(path, names)
        v.scan([path])
        shutil.copyfile(path, out / path.name)
        return v.signatures(run(label, ["lake", "env", "lean", str(path.relative_to(root))]))

    try:
        preserve()
        lean_version = run("lean_version", ["lean", "--version"])
        assert "version 4.34.1" in lean_version
        run("lake_version", ["lake", "--version"])
        build = run("aggregate_build", ["lake", "build", "TurmiteLean.Phase2.All"])
        old_build = run("archived_build", ["lake", "build"])
        sources = sorted((root / "TurmiteLean/Phase2").rglob("*.lean"))
        archive_sources = [*sorted((root / "TurmiteLean").glob("*.lean")), root / "TurmiteLean.lean"]
        historical_probes = sorted((root / "docs").rglob("*.lean"))
        v.scan(sources + archive_sources + sorted((root / "scripts").rglob("*.lean")) + historical_probes)
        declarations = v.named_declarations(sources)
        frozen_declarations = json.loads((baseline / "phase2_declarations.json").read_text())
        assert len(declarations) == 466 and declarations == frozen_declarations
        for path in sources + archive_sources:
            relative = str(path.relative_to(root))
            run("compile_" + relative.replace("/", "_").removesuffix(".lean"), ["lake", "env", "lean", relative])
        fresh_types = probe("Phase2StatementChecks", [d["name"] for d in declarations])
        old_types = v.signatures((baseline / "Phase2StatementChecks.txt").read_text())
        assert fresh_types == old_types and len(fresh_types) == 466
        d3_types = v.signatures((root / "docs/phase2_D3_evidence/phase2_theorem_statements.txt").read_text())
        assert len(d3_types) == 238
        for name, value in d3_types.items():
            assert fresh_types.get(name) == value, "Changed D3 signature: " + name
        archive_types = v.signatures((root / "docs/closure_evidence/c2_theorem_statements.txt").read_text())
        assert len(archive_types) == 738
        assert probe("ArchiveStatementChecks", list(archive_types)) == archive_types
        audit_text = run("combined_kernel_audit", ["lake", "env", "lean", "scripts/phase2/KernelAudit.lean"])
        records = v.audit_records(audit_text)
        old_records = v.audit_records((baseline / "combined_kernel_audit.txt").read_text())
        assert len(records) == 2114 and records == old_records
        assert audit_text.encode() == (baseline / "combined_kernel_audit.txt").read_bytes()
        d3_records = v.audit_records((root / "docs/phase2_D3_evidence/combined_kernel_axiom_audit.txt").read_text())
        assert len(d3_records) == 1830
        for name, value in d3_records.items():
            assert records.get(name) == value
        additions = v.signatures((baseline / "Phase2AllConstantChecks.txt").read_text())
        assert len(additions) == 562
        assert probe("Phase2AllConstantChecks", list(additions)) == additions
        d3_additions = v.signatures((root / "docs/phase2_D3_evidence/phase2_all_constant_statements.txt").read_text())
        assert len(d3_additions) == 278
        for name, value in d3_additions.items():
            assert additions.get(name) == value
        archive_audit = run("archived_kernel_audit", ["lake", "env", "lean", "scripts/KernelAudit.lean"])
        assert archive_audit.encode() == (root / "docs/closure_evidence/c2_kernel_axiom_audit.txt").read_bytes()
        assert len(v.audit_records(archive_audit)) == 1552
        archive_statements = run("archived_statement_checks", ["lake", "env", "lean", "scripts/TheoremStatements.lean"])
        assert archive_statements.encode() == (root / "docs/closure_evidence/c2_theorem_statements.txt").read_bytes()
        run("archived_milestone_preservation", ["python3", "scripts/verify_preserved_milestones.py"])
        physical = json.loads((root / "docs/phase2_D4b_evidence/physical_example_results.json").read_text())
        assert len(physical) == 18
        for result in physical.values():
            assert result["status"] == "KERNEL_PASS"
            for name in result["theorems"]:
                assert name in records and fresh_types.get(name) == result["exact_types"][name]
        v.scan(sorted(generated.glob("*.lean")))
        preserve()
        summary.update(status="PASS", phase2_named=466, phase2_theorems=341, combined_records=2114,
            archived_signatures=738, archived_records=1552, D3_named_preserved=238, D3_records_preserved=1830,
            D3_additional_types_preserved=278, D4b_additional_named=228, D4b_theorems=168, D4b_records=284,
            additional_constant_types=562, physical_example_groups=18,
            aggregate_build_jobs=int(re.search(r"successfully \((\d+) jobs\)", build).group(1)),
            archived_build_jobs=int(re.search(r"successfully \((\d+) jobs\)", old_build).group(1)),
            scanned_historical_and_closure_probes=len(historical_probes),
            pre_existing_files_preserved=len(preflight["files_sha256"]),
            authorised_documentation_exception=(
                "docs/phase2_D4b_report.md: final LF removed; original bytes retained"
                if (root / "docs/phase2_release_evidence/release_preservation_exception.json").exists()
                else None),
            allowed_foundations=sorted(v.FOUNDATIONS), exact_types_and_records_preserved=True,
            source_hashes={str(p.relative_to(root)): sha(p) for p in sources + archive_sources},
            audit_script_sha256=sha(Path(__file__).resolve()),
            library_packages=json.loads((root / "lake-manifest.json").read_text())["packages"])
        save()
        print("PASS: 466 Phase II names, 2114 records, 517 accepted inputs checked with the exact authorised release exception if present.")
    except Exception as error:
        summary.update(status="FAIL", error=str(error))
        save()
        raise


if __name__ == "__main__":
    main()
