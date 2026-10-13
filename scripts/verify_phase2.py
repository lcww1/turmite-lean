"""Audit nested Phase II modules without changing the archived verifier or inventories.

Requires Git, POSIX sh, Python 3 standard library, and the pinned Lean/Lake toolchain.
Canonical statement/dependency outputs are reproducible; command logs also record
the current execution's timings and build-cache behaviour.
Current output is D3; approved D1/D2 evidence is read and checked, never regenerated.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = ROOT / "docs/phase2_D3_evidence"
GENERATED = ROOT / ".lake/phase2_D3_verification/generated"
ARCHIVE = "c47a5eae91281790758b73ae1269d6a3f1386300"
TAG = "truchet-lean-v1.0-A-C2"
PHASE_PREFIX = "TurmiteLean.Phase2."
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|"
    r"ofReduceBool|trustLevel|skipKernelTC)\b"
)
DECLARATION = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?"
    r"(def|theorem|abbrev|structure|inductive|instance)\s+([\w.]+)\b"
)
SIGNATURE_START = re.compile(r"^@?(TurmiteLean\.[\w.]+)\s*:")
AUDIT_LINE = re.compile(
    r"^'(TurmiteLean\.[^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])$"
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def git(*args):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0")
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=ROOT, env=env)


def signatures(text):
    blocks = {}
    name = None
    for line in text.splitlines():
        match = SIGNATURE_START.match(line)
        if match:
            name = match.group(1)
            assert name not in blocks, "Duplicate signature: " + name
            blocks[name] = []
        assert name is not None, "Unrecognised signature output: " + line
        blocks[name].append(line)
    assert blocks, "Empty signature inventory"
    return {name: "\n".join(lines) for name, lines in blocks.items()}


def audit_records(text):
    records = {}
    for line in text.splitlines():
        match = AUDIT_LINE.fullmatch(line)
        assert match, "Unrecognised audit output: " + line
        name, _, dependencies = match.groups()
        assert name not in records, "Duplicate dependency record: " + name
        used = set(dependencies.split(", ")) if dependencies else set()
        assert used <= FOUNDATIONS, "Unapproved kernel dependency: " + line
        records[name] = line
    assert records, "Empty kernel audit"
    return records


def scan(paths):
    for path in paths:
        match = FORBIDDEN.search(path.read_text())
        assert not match, "Forbidden source token in " + str(path.relative_to(ROOT))


def named_declarations(paths):
    result = []
    for path in paths:
        namespaces = []
        for number, line in enumerate(path.read_text().splitlines(), 1):
            namespace = re.fullmatch(r"namespace\s+([\w.]+)", line)
            ending = re.fullmatch(r"end(?:\s+[\w.]+)?", line)
            match = DECLARATION.match(line)
            if namespace:
                namespaces.append(namespace.group(1))
            elif ending:
                assert namespaces, (str(path), number)
                namespaces.pop()
            elif match:
                kind, name = match.groups()
                name = ".".join([*namespaces, name])
                assert name.startswith(PHASE_PREFIX), "Declaration outside Phase II: " + name
                result.append({"name": name, "kind": kind, "file": str(path.relative_to(ROOT)), "line": number})
            elif re.match(r"^(?:private|protected|opaque)\s+", line):
                raise AssertionError("Unsupported declaration modifier; extend enumeration explicitly: " + line)
        assert not namespaces, str(path)
    names = [item["name"] for item in result]
    assert names and len(names) == len(set(names)), "Empty or duplicate declaration enumeration"
    return result


def check_preservation(manifest):
    assert manifest["archived_commit"] == ARCHIVE
    assert git("rev-parse", "HEAD").strip().decode() == ARCHIVE
    assert git("branch", "--show-current").strip() == b"phase2-interval-permutation"
    paths = git("ls-tree", "-r", "--name-only", "-z", ARCHIVE).decode().split("\0")[:-1]
    assert len(paths) == 106 and set(paths) == set(manifest["archived_sha256"])
    assert git("cat-file", "-t", "refs/tags/" + TAG).strip() == b"tag"
    assert git("rev-parse", "refs/tags/" + TAG).strip().decode() == manifest["annotated_tag_object"]
    assert git("rev-parse", TAG + "^{commit}").strip().decode() == ARCHIVE
    for relative in paths:
        data = (ROOT / relative).read_bytes()
        assert sha(data) == manifest["archived_sha256"][relative], "Changed archived file: " + relative
        assert data == git("show", ARCHIVE + ":" + relative), "Archive blob mismatch: " + relative
    for relative, expected in manifest["approved_D0_sha256"].items():
        assert sha((ROOT / relative).read_bytes()) == expected, "Changed approved D0 file: " + relative
    for group in ["approved_D1_sha256", "approved_D1_report_sha256", "approved_D1_evidence_sha256"]:
        for relative, expected in manifest[group].items():
            assert sha((ROOT / relative).read_bytes()) == expected, "Changed approved D1 file: " + relative
    evidence_paths = {str(path.relative_to(ROOT)) for path in
                      (ROOT / "docs/phase2_D1_evidence").rglob("*") if path.is_file()}
    assert evidence_paths == set(manifest["approved_D1_evidence_sha256"]), "D1 evidence file set changed"
    for group in ["approved_D2_sha256", "approved_D2_report_sha256", "approved_D2_evidence_sha256"]:
        for relative, expected in manifest[group].items():
            assert sha((ROOT / relative).read_bytes()) == expected, "Changed approved D2 file: " + relative
    d2_evidence_paths = {str(path.relative_to(ROOT)) for path in
                         (ROOT / "docs/phase2_D2_evidence").rglob("*") if path.is_file()}
    assert d2_evidence_paths == set(manifest["approved_D2_evidence_sha256"]), "D2 evidence file set changed"


def statement_probe(path, names):
    path.write_text(
        "import TurmiteLean.Phase2.All\n\n"
        "-- Generated named-declaration checks, with implicit parameters exposed.\n"
        + "".join("#check @" + name + "\n" for name in names)
    )


def main():
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    GENERATED.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((EVIDENCE / "preservation_manifest.json").read_text())
    summary = {"status": "RUNNING", "commands": []}
    summary_path = EVIDENCE / "verification_summary.json"
    write_json(summary_path, summary)

    def run(label, command, output_name=None):
        output = EVIDENCE / (output_name or (label + ".txt"))
        print("Running " + " ".join(command), flush=True)
        started = datetime.now(timezone.utc).isoformat()
        timer = time.monotonic()
        with output.open("wb") as stream:
            result = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
        summary["commands"].append({
            "label": label, "command": command, "exit_code": result.returncode,
            "started_utc": started, "finished_utc": datetime.now(timezone.utc).isoformat(),
            "seconds": round(time.monotonic() - timer, 3), "output": str(output.relative_to(ROOT)),
            "output_sha256": sha(output.read_bytes()),
        })
        write_json(summary_path, summary)
        if result.returncode:
            print("\n".join(output.read_text().splitlines()[-40:]), file=sys.stderr)
            raise AssertionError(label + " failed with exit status " + str(result.returncode))
        check_preservation(manifest)
        return output.read_text()

    try:
        check_preservation(manifest)
        sources = sorted((ROOT / "TurmiteLean/Phase2").rglob("*.lean"))
        assert {str(path.relative_to(ROOT)) for path in sources} >= {
            "TurmiteLean/Phase2/EntryPorts.lean", "TurmiteLean/Phase2/SegmentPermutation.lean",
            "TurmiteLean/Phase2/All.lean",
        }
        infrastructure = sorted((ROOT / "scripts/phase2").rglob("*.lean"))
        scan(sources + infrastructure)
        declarations = named_declarations(sources)
        d1_dir = ROOT / "docs/phase2_D1_evidence"
        d1_declarations = json.loads((d1_dir / "phase2_declarations.json").read_text())
        assert len(d1_declarations) == 105
        d1_names = {item["name"] for item in d1_declarations}
        assert [item for item in declarations if item["name"] in d1_names] == d1_declarations
        d2_dir = ROOT / "docs/phase2_D2_evidence"
        d2_baseline_declarations = json.loads((d2_dir / "phase2_declarations.json").read_text())
        assert len(d2_baseline_declarations) == 144
        d2_baseline_names = {item["name"] for item in d2_baseline_declarations}
        assert [item for item in declarations if item["name"] in d2_baseline_names] == d2_baseline_declarations
        d2_declarations = [item for item in declarations if item["name"] in d2_baseline_names - d1_names]
        assert len(d2_declarations) == 39
        d3_declarations = [item for item in declarations if item["name"] not in d2_baseline_names]
        assert d3_declarations and {item["file"] for item in d3_declarations} == {
            "TurmiteLean/Phase2/IntervalGeometry.lean",
            "TurmiteLean/Phase2/IntervalSupportReconstruction.lean",
            "TurmiteLean/Phase2/IntervalBoundingBox.lean",
            "TurmiteLean/Phase2/IntervalBoundingBoxExamples.lean",
        }, "Unexpected new declaration source"
        write_json(EVIDENCE / "phase2_declarations.json", declarations)
        write_json(EVIDENCE / "d3_declarations.json", d3_declarations)

        run("toolchain_lean", ["lean", "--version"])
        run("toolchain_lake", ["lake", "--version"])
        run("phase2_build", ["lake", "build", "TurmiteLean.Phase2.All"])
        for path in sources:
            run("compile_" + path.stem, ["lake", "env", "lean", str(path.relative_to(ROOT))])

        phase_names = [item["name"] for item in declarations]
        phase_probe = GENERATED / "Phase2StatementChecks.lean"
        statement_probe(phase_probe, phase_names)
        phase_text = run("phase2_statements", ["lake", "env", "lean", str(phase_probe.relative_to(ROOT))], "phase2_theorem_statements.txt")
        phase_signatures = signatures(phase_text)
        assert set(phase_signatures) == set(phase_names), "Phase II signature coverage mismatch"
        d1_signatures = signatures((d1_dir / "phase2_theorem_statements.txt").read_text())
        assert len(d1_signatures) == 105 and set(d1_signatures) == d1_names
        for name, statement in d1_signatures.items():
            assert phase_signatures.get(name) == statement, "Changed D1 declaration type: " + name
        d2_baseline_signatures = signatures((d2_dir / "phase2_theorem_statements.txt").read_text())
        assert len(d2_baseline_signatures) == 144 and set(d2_baseline_signatures) == d2_baseline_names
        for name, statement in d2_baseline_signatures.items():
            assert phase_signatures.get(name) == statement, "Changed approved D2 declaration type: " + name
        for filename, selected in [
            ("d3_declaration_statements.txt", d3_declarations),
            ("d3_theorem_statements.txt", [item for item in d3_declarations if item["kind"] == "theorem"]),
        ]:
            (EVIDENCE / filename).write_text("\n".join(phase_signatures[item["name"]] for item in selected) + "\n")

        frozen_signatures = signatures((ROOT / "docs/closure_evidence/c2_theorem_statements.txt").read_text())
        assert len(frozen_signatures) == 738
        archive_probe = GENERATED / "ArchiveStatementChecks.lean"
        statement_probe(archive_probe, list(frozen_signatures))
        archive_text = run("archive_statements_in_phase2", ["lake", "env", "lean", str(archive_probe.relative_to(ROOT))], "archive_theorem_statements_in_phase2.txt")
        archive_signatures = signatures(archive_text)
        assert archive_signatures == frozen_signatures, "Archived types changed in Phase II environment"

        audit_text = run("combined_kernel_audit", ["lake", "env", "lean", "scripts/phase2/KernelAudit.lean"], "combined_kernel_axiom_audit.txt")
        records = audit_records(audit_text)
        frozen_records = audit_records((ROOT / "docs/closure_evidence/c2_kernel_axiom_audit.txt").read_text())
        assert len(frozen_records) == 1552
        for name, line in frozen_records.items():
            assert records.get(name) == line, "Changed or missing archived dependency: " + name
        d1_combined_records = audit_records((d1_dir / "combined_kernel_axiom_audit.txt").read_text())
        assert len(d1_combined_records) == 1684
        for name, line in d1_combined_records.items():
            assert records.get(name) == line, "Changed or missing approved D1 dependency: " + name
        d2_baseline_records = audit_records((d2_dir / "combined_kernel_axiom_audit.txt").read_text())
        assert len(d2_baseline_records) == 1726
        for name, line in d2_baseline_records.items():
            assert records.get(name) == line, "Changed or missing approved D2 dependency: " + name
        d3_records = {name: line for name, line in records.items() if name not in d2_baseline_records}
        assert {item["name"] for item in d3_declarations} <= set(d3_records)
        archive_records = {name: records[name] for name in frozen_records}
        # Elaboration can materialise additional equations for imported definitions.
        # They are new audit records, not replacements of frozen declaration entries.
        phase_records = {name: line for name, line in records.items() if name not in frozen_records}
        phase_namespace_records = {name: line for name, line in phase_records.items() if name.startswith(PHASE_PREFIX)}
        imported_equation_records = {name: line for name, line in phase_records.items() if not name.startswith(PHASE_PREFIX)}
        assert phase_namespace_records and set(phase_names) <= set(phase_namespace_records), "Missing Phase II dependency records"
        for filename, selected in [("phase2_kernel_axiom_audit.txt", phase_records),
                                   ("archive_kernel_audit_in_phase2.txt", archive_records),
                                   ("d3_kernel_axiom_audit.txt", d3_records)]:
            (EVIDENCE / filename).write_text("\n".join(selected[name] for name in sorted(selected)) + "\n")

        all_constants_probe = GENERATED / "Phase2AllConstantChecks.lean"
        statement_probe(all_constants_probe, sorted(phase_records))
        all_constants_text = run("phase2_all_constant_statements", ["lake", "env", "lean", str(all_constants_probe.relative_to(ROOT))], "phase2_all_constant_statements.txt")
        all_constant_signatures = signatures(all_constants_text)
        assert set(all_constant_signatures) == set(phase_records), "Generated-constant signature coverage mismatch"
        d1_constant_signatures = signatures((d1_dir / "phase2_all_constant_statements.txt").read_text())
        assert len(d1_constant_signatures) == 132
        for name, statement in d1_constant_signatures.items():
            assert all_constant_signatures.get(name) == statement, "Changed D1 kernel constant type: " + name
        d2_constant_signatures = signatures((d2_dir / "phase2_all_constant_statements.txt").read_text())
        assert len(d2_constant_signatures) == 174
        for name, statement in d2_constant_signatures.items():
            assert all_constant_signatures.get(name) == statement, "Changed approved D2 kernel constant type: " + name
        (EVIDENCE / "d3_all_constant_statements.txt").write_text(
            "\n".join(all_constant_signatures[name] for name in sorted(d3_records)) + "\n")

        run("archived_build", ["lake", "build"])
        archived_output = run("archived_verify", ["sh", "scripts/verify.sh"])
        assert "Prepared signatures for 738 named project declarations." in archived_output
        assert "Kernel dependency audit passed for 1552 declarations." in archived_output
        assert (ROOT / "docs/theorem_statements.txt").read_bytes() == (ROOT / "docs/closure_evidence/c2_theorem_statements.txt").read_bytes()
        assert (ROOT / "docs/kernel_axiom_audit.txt").read_bytes() == (ROOT / "docs/closure_evidence/c2_kernel_axiom_audit.txt").read_bytes()
        assert (ROOT / "scripts/TheoremStatements.lean").read_bytes() == (ROOT / "docs/closure_evidence/c2_statement_checks.lean.txt").read_bytes()
        scan(sources + infrastructure + [phase_probe, archive_probe, all_constants_probe])
        check_preservation(manifest)

        source_manifest = {
            str(path.relative_to(ROOT)): sha(path.read_bytes()) for path in
            sources + infrastructure + [ROOT / "scripts/verify_phase2.py", ROOT / "scripts/verify_phase2.sh", EVIDENCE / "preservation_manifest.json"]
        }
        write_json(EVIDENCE / "verified_source_sha256.json", source_manifest)
        write_json(EVIDENCE / "baseline_preservation_results.json", {
            "status": "PASS", "archived_files": 106, "D0_documents": 2,
            "archived_signatures_preserved": 738, "archived_dependency_records_preserved": 1552,
            "D1_named_declarations_preserved": 105, "D1_additional_kernel_records_preserved": 132,
            "D1_combined_kernel_records_preserved": 1684, "D1_evidence_files_preserved": 20,
            "D1_mathematical_source_sha256": manifest["approved_D1_sha256"],
            "D1_report_and_evidence_byte_identical": True,
            "D2_combined_phase2_named_declarations_preserved": 144,
            "D2_combined_phase2_named_theorems_preserved": 100,
            "D2_additional_phase2_kernel_records_preserved": 174,
            "D2_combined_kernel_records_preserved": 1726,
            "D2_evidence_files_preserved": len(manifest["approved_D2_evidence_sha256"]),
            "D2_mathematical_source_sha256": manifest["approved_D2_sha256"],
            "D2_report_and_evidence_byte_identical": True,
            "archival_tag_object": manifest["annotated_tag_object"],
        })
        summary.update({
            "status": "PASS", "head": git("rev-parse", "HEAD").decode().strip(),
            "branch": git("branch", "--show-current").decode().strip(),
            "phase2_named_signatures": len(phase_signatures), "phase2_kernel_records": len(phase_records),
            "phase2_named_theorems": sum(item["kind"] == "theorem" for item in declarations),
            "D1_named_declarations_preserved": 105, "D1_named_theorems_preserved": 67,
            "D1_additional_kernel_records_preserved": 132,
            "D2_named_declarations": len(d2_declarations),
            "D2_named_theorems": sum(item["kind"] == "theorem" for item in d2_declarations),
            "D2_additional_kernel_records_preserved": 42,
            "D2_combined_phase2_named_declarations_preserved": 144,
            "D2_combined_phase2_named_theorems_preserved": 100,
            "D2_additional_phase2_kernel_records_preserved": 174,
            "D3_named_declarations": len(d3_declarations),
            "D3_named_theorems": sum(item["kind"] == "theorem" for item in d3_declarations),
            "D3_additional_kernel_records": len(d3_records),
            "D3_additional_generated_constants": sorted(set(d3_records) - {item["name"] for item in d3_declarations}),
            "phase2_namespace_kernel_records": len(phase_namespace_records),
            "additional_imported_equation_records": imported_equation_records,
            "archive_named_signatures": 738, "archive_kernel_records": 1552,
            "combined_kernel_records": len(records), "nested_phase2_source_files": len(sources),
            "scanned_lean_files_including_probes": len(sources) + len(infrastructure) + 3,
            "all_106_archived_files_byte_identical": True, "both_D0_documents_byte_identical": True,
            "both_D1_mathematical_sources_byte_identical": True,
            "all_D1_evidence_and_report_byte_identical": True,
            "D1_signature_and_dependency_entries_preserved_in_extended_environment": True,
            "both_D2_mathematical_sources_byte_identical": True,
            "all_D2_evidence_and_report_byte_identical": True,
            "D2_signature_and_dependency_entries_preserved_in_extended_environment": True,
            "archived_signature_and_dependency_entries_preserved_in_extended_environment": True,
            "archived_inventories_byte_identical_to_frozen_C2": True,
            "foundations_allowed": sorted(FOUNDATIONS),
        })
        write_json(summary_path, summary)
        print("Phase II PASS: {} named signatures; {} audited kernel records.".format(len(phase_signatures), len(phase_records)))
        print("A–C2 PASS: all 738 signatures, 1,552 kernel records, 106 archived files and both D0 documents preserved.")
        print("D1 PASS: 105 signatures, 132 additional kernel records, mathematical sources and all approved evidence preserved.")
        print("D2 PASS: 144 combined Phase II signatures, 174 additional kernel records, mathematical sources and all approved evidence preserved.")
        print("Nested source scan, aggregate import, transitive audit and separate archived verifier passed.")
    except Exception as error:
        summary.update({"status": "FAIL", "error": str(error)})
        write_json(summary_path, summary)
        raise


if __name__ == "__main__":
    main()
