"""Portable mathematical verification; original-repository Git provenance is separate.

Usage: python3 scripts/maintenance/verify_adjacent_box_release.py --run-id UNIQUE
All generated files stay under fresh .lake directories. No Git command is run.
"""
import sys
sys.dont_write_bytecode = True
import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import time

CONTRACT = 'scripts/maintenance/fixtures/adjacent_box_release_contract.json'
CONTRACT_SHA256 = '46ac9d1503bba1c1a0de11c3408b81afb71ead8cb57e42ca5120fa60c97f56c5'
PLAN_SHA256 = 'd48fdcc86310ceb2d81728aa25abec17f7a1a9eac8a0dd915b7b4c3e97fb9d0b'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_contract(root):
    data = (root / CONTRACT).read_bytes()
    assert sha(data) == CONTRACT_SHA256, 'Release contract hash mismatch'
    return json.loads(data)


def verify_baseline(root):
    contract = load_contract(root)
    compressed = (root / contract['baseline_gzip']).read_bytes()
    assert sha(compressed) == contract['baseline_gzip_sha256'], 'Packaged v3 archive hash mismatch'
    raw = gzip.decompress(compressed)
    assert sha(raw) == contract['baseline_tar_sha256'], 'Original v3 tar hash mismatch'
    expected = contract['baseline_files_sha256']
    assert len(expected) == 3424
    found = {}
    with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
        for member in archive.getmembers():
            path = Path(member.name)
            assert not path.is_absolute() and '..' not in path.parts
            assert member.isfile() or member.isdir(), 'Unsupported archive member'
            if member.isfile():
                assert member.name not in found, 'Duplicate archive member'
                found[member.name] = sha(archive.extractfile(member).read())
    assert found == expected, 'Packaged v3 member inventory differs'
    return contract, raw, found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run-id', required=True)
    args = parser.parse_args()
    assert re.fullmatch(r'[A-Za-z0-9_-]+', args.run_id), 'Invalid run id'
    root = Path(__file__).resolve().parents[2]
    out = root / '.lake' / ('adjacent_box_verify_' + args.run_id)
    work = root / '.lake' / ('adjacent_box_work_' + args.run_id)
    assert not out.exists() and not work.exists(), 'Never overwrite verification evidence'
    out.mkdir(parents=True)
    work.mkdir(parents=True)
    logs = out / 'bootstrap_logs'
    logs.mkdir()
    summary_path = out / 'release_summary.json'
    summary = {'status': 'RUNNING', 'commands': [], 'root': str(root),
               'output': str(out), 'scratch': str(work),
               'git_provenance': 'SEPARATE_ORIGINAL_REPOSITORY',
               'original_worktree_or_ignored_inputs_used': False}

    def save():
        summary_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')

    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONUTF8='1',
               GIT_OPTIONAL_LOCKS='0', GIT_CEILING_DIRECTORIES=str(root.parent))
    for key in ['GIT_DIR', 'GIT_WORK_TREE', 'GIT_INDEX_FILE', 'LEAN_PATH',
                'LEAN_SRC_PATH', 'PYTHONPATH', 'PYTHONHOME']:
        env.pop(key, None)

    def run(label, script, *extra):
        command = [sys.executable, str(script), *map(str, extra)]
        print('PORTABLE ' + label, flush=True)
        started = datetime.now(timezone.utc).isoformat()
        timer = time.monotonic()
        result = subprocess.run(command, cwd=root, env=env, capture_output=True)
        data = result.stdout + result.stderr
        path = logs / (label + '.txt')
        assert not path.exists()
        path.write_bytes(data)
        summary['commands'].append({'label': label, 'command': command, 'cwd': str(root),
            'expected_exit_code': 0, 'exit_code': result.returncode, 'started_utc': started,
            'seconds': round(time.monotonic() - timer, 3),
            'output': str(path.relative_to(root)), 'output_sha256': sha(data)})
        save()
        assert result.returncode == 0, label + ': ' + data.decode('utf-8')[-6000:]

    def require_pass(name):
        assert json.loads((out / name).read_text())['status'] == 'PASS', name

    try:
        save()
        contract, raw, found = verify_baseline(root)
        assert sha((root / contract['main41_fixture']).read_bytes()) == PLAN_SHA256
        assert contract['main41_fixture_sha256'] == PLAN_SHA256
        for name, expected in found.items():
            if name == 'TurmiteLean/Phase3/GammaReturnBoxExamples.lean':
                expected = contract['approved_source_sha256']
            assert sha((root / name).read_bytes()) == expected, 'Unexpected source: ' + name
        assert sha((root / 'scripts/maintenance/InspectAdjacentBoxRelease.lean').read_bytes()) == contract['approved_inspector_sha256']
        assert sha((root / 'scripts/maintenance/verify_adjacent_box_M2.py').read_bytes()) == contract['maintenance_driver_sha256']
        accepted = root / contract['accepted_m2_directory']
        inventory_data = (accepted / 'file_hashes.json').read_bytes()
        assert sha(inventory_data) == contract['accepted_m2_inventory_sha256']
        accepted_files = json.loads(inventory_data)['sha256']
        copies = ['run_P1_compatibility.py', 'interface_case.py', 'run_interface_tests.py',
                  'harness_utf8_change.json', 'foundation_case.py', 'foundation_test_cases.json',
                  'run_foundation_regressions.py', 'approved_expected_type.txt',
                  'independent_contract.json', 'inspector_metadata_change.json',
                  'inspector_before_metadata.lean.txt', 'P0_consumers.json']
        for name in copies:
            source = accepted / name
            assert sha(source.read_bytes()) == accepted_files[str(source.relative_to(root))], name
            shutil.copyfile(source, out / name)
        for source_name, output_name in [('portable_m2.py', 'run_P2_fresh_m2.py'),
                                         ('portable_main41.py', 'run_P3_full_coverage.py')]:
            shutil.copyfile(root / 'scripts/maintenance' / source_name, out / output_name)
        preflight = {'HEAD': contract['v3_commit'], 'scratch': str(work.relative_to(root)),
                     'payload_sha256': found, 'm1_sha256': contract['m1_sha256'],
                     'tags': contract['v3_tags'],
                     'driver_before_sha256': contract['maintenance_driver_sha256']}
        (out / 'preflight.json').write_text(json.dumps(preflight, indent=2, sort_keys=True) + '\n')
        (work / 'v3.tar').write_bytes(raw)
        (out / 'baseline_source.json').write_text(json.dumps({
            'source': contract['baseline_gzip'], 'gzip_sha256': contract['baseline_gzip_sha256'],
            'tar_sha256': sha(raw), 'members_verified': len(found),
            'Git_or_original_scratch_used': False}, indent=2, sort_keys=True) + '\n')
        run('portability_regressions', root / 'scripts/maintenance/test_portable_bootstrap.py',
            '--out', out / 'portability_controls', '--scratch', work / 'portability_cases')
        assert json.loads((out / 'portability_controls/summary.json').read_text())['status'] == 'PASS'
        run('interface_controls', out / 'run_interface_tests.py')
        require_pass('interface_summary.json')
        run('P1_compatibility', out / 'run_P1_compatibility.py')
        require_pass('P1_compatibility_summary.json')
        run('foundation_controls', out / 'run_foundation_regressions.py')
        require_pass('O0_regression_summary.json')
        run('M2_3_and_archived_59', out / 'run_P2_fresh_m2.py')
        require_pass('P2_fresh_M2_3_summary.json')
        require_pass('P2_required_dependency_barrier.json')
        require_pass('gate_summary.json')
        run('main_41_and_references', out / 'run_P3_full_coverage.py')
        require_pass('P3_full_41_summary.json')
        require_pass('P3_reference_preservation.json')
        archive = json.loads((out / 'archive_phase2_readonly/verification_summary.json').read_text())
        assert archive['status'] == 'PASS' and len(archive['commands']) == 59
        coverage = json.loads((out / 'P3_full_41_summary.json').read_text())
        assert len(coverage['historical_41_coverage']) == 41
        summary.update(status='PASS', main_checks=41, archived_commands=59,
            archive_wrapper_executed_once=True, theorem_binder_controls=801,
            frozen_foundation_records=3657, baseline_members=3424,
            original_signatures=738, original_dependency_records=1552,
            phase2_dependency_records=2114, phase3_prefix_records=1543,
            completed_utc=datetime.now(timezone.utc).isoformat())
        save()
        print('PORTABLE MATHEMATICAL VERIFICATION PASS — Git provenance and payload whitespace are separate.', flush=True)
    except Exception as exc:
        summary.update(status='BLOCKED', error=str(exc), stopped_utc=datetime.now(timezone.utc).isoformat())
        save()
        print('PORTABLE BLOCKED: ' + str(exc), flush=True)
        raise


if __name__ == '__main__':
    main()
