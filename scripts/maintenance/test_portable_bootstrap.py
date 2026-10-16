"""Small isolated controls for packaged input resolution and baseline provenance."""
import sys
sys.dont_write_bytecode = True
import argparse
import ast
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess

PLAN = 'scripts/maintenance/fixtures/phase3_main41_manifest.json'
PLAN_SHA256 = 'd48fdcc86310ceb2d81728aa25abec17f7a1a9eac8a0dd915b7b4c3e97fb9d0b'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def plan_from_actual_runner(copy_root):
    path = copy_root / 'scripts/maintenance/portable_main41.py'
    tree = ast.parse(path.read_text())
    body = next(node for node in tree.body if isinstance(node, ast.Try)).body
    def assigns(node, name):
        return isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in node.targets)
    start = next(i for i, node in enumerate(body) if assigns(node, 'historic'))
    stop = next(i for i, node in enumerate(body) if assigns(node, 'spec'))
    statements = body[start:stop]
    assert len(statements) == 4
    scope = {'ROOT': copy_root, 'hashlib': hashlib, 'json': json}
    exec(compile(ast.Module(body=statements, type_ignores=[]), str(path), 'exec'), scope)
    return scope['historic_commands']


def child_case(root, copy_root, case):
    if case == 'baseline_archive':
        spec = importlib.util.spec_from_file_location('actual_portable_bootstrap', root / 'scripts/maintenance/verify_adjacent_box_release.py')
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        contract, raw, found = module.verify_baseline(copy_root)
        assert len(found) == 3424 and sha(raw) == contract['baseline_tar_sha256']
        print('BASELINE_PASS: exact original 3424-file v3 archive')
        return
    commands = plan_from_actual_runner(copy_root)
    expected = json.loads((root / PLAN).read_bytes())['commands']
    project = lambda rows: [(r['label'], r['command'], r['exit_code']) for r in rows]
    assert project(commands) == project(expected)
    assert len(commands) == len({r['label'] for r in commands}) == 41
    assert all(r['exit_code'] == 0 for r in commands)
    print('PLAN_PASS: all 41 ordered labels, arguments and expected exits preserved')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path)
    parser.add_argument('--scratch', type=Path)
    parser.add_argument('--origin', type=Path)
    parser.add_argument('--case', choices=['valid_plan', 'missing_plan', 'corrupted_plan', 'baseline_archive'])
    parser.add_argument('--case-root', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    if args.case:
        child_case(root, args.case_root.resolve(), args.case)
        return
    assert args.out is not None and args.scratch is not None
    out, scratch = args.out.resolve(), args.scratch.resolve()
    assert root in scratch.parents, 'Scratch must remain inside this project'
    assert not out.exists() and not scratch.exists(), 'Never overwrite test evidence'
    out.mkdir(parents=True)
    scratch.mkdir(parents=True)
    summary = {'status': 'RUNNING', 'commands': [], 'origin_identity': None}
    summary_path = out / 'summary.json'
    def save():
        summary_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
    cases = [('valid_plan', 0, 'PLAN_PASS'),
             ('missing_plan', 1, 'FileNotFoundError'),
             ('corrupted_plan', 1, 'AssertionError'),
             ('baseline_archive', 0, 'BASELINE_PASS')]
    try:
        save()
        data = (root / PLAN).read_bytes()
        assert sha(data) == PLAN_SHA256
        if args.origin is not None:
            assert args.origin.read_bytes() == data, 'Original and packaged fixture bytes differ'
            summary['origin_identity'] = {'path': str(args.origin), 'sha256': sha(data), 'byte_identical': True}
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONUTF8='1', GIT_OPTIONAL_LOCKS='0')
        for case, expected, diagnostic in cases:
            copy_root = scratch / case
            copy_root.mkdir()
            runner = copy_root / 'scripts/maintenance/portable_main41.py'
            runner.parent.mkdir(parents=True)
            shutil.copyfile(root / 'scripts/maintenance/portable_main41.py', runner)
            fixture = copy_root / PLAN
            fixture.parent.mkdir(parents=True)
            if case != 'missing_plan':
                fixture.write_bytes(data + (b' ' if case == 'corrupted_plan' else b''))
            if case == 'baseline_archive':
                contract_path = 'scripts/maintenance/fixtures/adjacent_box_release_contract.json'
                shutil.copyfile(root / contract_path, copy_root / contract_path)
                contract = json.loads((root / contract_path).read_text())
                shutil.copyfile(root / contract['baseline_gzip'], copy_root / contract['baseline_gzip'])
            command = [sys.executable, str(Path(__file__).resolve()), '--case', case, '--case-root', str(copy_root)]
            result = subprocess.run(command, cwd=copy_root, env=env, capture_output=True)
            output = result.stdout + result.stderr
            log = out / (case + '.txt')
            log.write_bytes(output)
            summary['commands'].append({'label': case, 'command': command, 'cwd': str(copy_root),
                'expected_exit_code': expected, 'exit_code': result.returncode,
                'expected_diagnostic': diagnostic, 'output': str(log), 'output_sha256': sha(output),
                'recorded_utc': datetime.now(timezone.utc).isoformat()})
            save()
            assert result.returncode == expected, case + ': ' + output.decode('utf-8')
            assert diagnostic in output.decode('utf-8'), case
            if case == 'missing_plan':
                assert 'phase3_main41_manifest.json' in output.decode('utf-8')
            print('PORTABILITY_CONTROL_PASS ' + case, flush=True)
        summary.update(status='PASS', fixture_sha256=sha(data), ordered_plan_labels=41,
                       expected_exit_order_unchanged=True, missing_and_corrupted_rejected=True,
                       independent_v3_baseline_members=3424)
        save()
    except Exception as exc:
        summary.update(status='BLOCKED', error=str(exc))
        save()
        raise


if __name__ == '__main__':
    main()
