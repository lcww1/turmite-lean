"""One-version Phase III archival observer; never stages or changes frozen inputs.

The warm mode substitutes exactly one approved reference hash in an in-memory
copy passed to the unchanged historical preservation function. Cold mode audits
an explicit full-payload export with the preserved portable mathematical auditor.
All outputs must be fresh and ignored. Use ordinary Python 3, without -O.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import copy
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
BASELINE = ROOT / 'docs/phase3_reference_reconciliation_evidence/input_baseline.json'
BASELINE_SHA256 = '33662e6aa7a2157d3dd03d7538e9a309f0bef0236c71658e3d350b07f391a2b9'
MANIFEST = 'docs/phase3_archive_staging_manifest_reconciled.md'
OLD_MECHANISM = '7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c'
NEW_MECHANISM = 'f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995'
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONUTF8='1', GIT_OPTIONAL_LOCKS='0')
for key in ['LEAN_PATH', 'LEAN_SRC_PATH', 'PYTHONPATH', 'PYTHONHOME']:
    ENV.pop(key, None)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + '\n')


def git(*args):
    return subprocess.check_output(['git', '--no-optional-locks', *args], cwd=ROOT, env=ENV)


def references(baseline):
    change = baseline['mechanism_transition']
    assert change['old_sha256'] == OLD_MECHANISM and change['new_sha256'] == NEW_MECHANISM
    for path, entry in baseline['protected_references'].items():
        assert sha(Path(path)) == entry['sha256'], 'Protected reference drift: ' + path
    data = Path(change['path']).read_bytes()
    lines = data.splitlines(keepends=True)
    assert len(lines) == change['total_lines'] == 18050
    prefix = b''.join(lines[:17975])
    appended = b''.join(lines[17975:])
    assert hashlib.sha256(prefix).hexdigest() == OLD_MECHANISM
    assert len(lines[17975:]) == change['appended_lines'] == 75
    assert hashlib.sha256(appended).hexdigest() == change['append_sha256']
    assert lines[17976].decode().rstrip('\n') == change['heading']
    quote_lines = appended.decode().splitlines(keepends=True)
    start = next(i for i, line in enumerate(quote_lines) if line.startswith('> # Lean Phase III findings'))
    end = next(i for i in range(start, len(quote_lines)) if not quote_lines[i].startswith('>'))
    handover = ''.join(line[2:] if line.startswith('> ') else line[1:] for line in quote_lines[start:end]).encode()
    assert len(handover) == change['dequoted_handover_bytes'] == 8517
    assert hashlib.sha256(handover).hexdigest() == change['dequoted_handover_sha256']


def preserve(baseline, compare_blobs=False, complete=False):
    assert sha(BASELINE) == BASELINE_SHA256, 'Reconciliation input baseline changed'
    for path, digest in baseline['prior_candidate_sha256'].items():
        p = ROOT / path
        assert p.is_file() and not p.is_symlink() and sha(p) == digest, 'Prior candidate drift: ' + path
    actual = set(git('ls-files', '--cached', '--others', '--exclude-standard', '-z').decode().split('\0')) - {''}
    old = set(baseline['prior_candidate_sha256'])
    new = set(baseline['new_authorised_paths'])
    assert old <= actual <= old | new, 'Unexpected project paths: ' + str(actual ^ (old | new))
    if complete:
        assert actual == old | new, 'Incomplete candidate'
    assert git('rev-parse', 'HEAD').decode().strip() == baseline['HEAD']
    assert git('branch', '--show-current').decode().strip() == baseline['branch']
    index = Path(git('rev-parse', '--git-path', 'index').decode().strip())
    if not index.is_absolute():
        index = ROOT / index
    assert sha(index) == baseline['index_sha256'], 'Index changed'
    assert not git('diff', '--name-only') and not git('diff', '--cached', '--name-only')
    tracked = set(git('ls-files', '-z').decode().split('\0')) - {''}
    assert tracked == set(baseline['tracked_paths']) and len(tracked) == 871
    for tag, entry in baseline['tags'].items():
        assert git('cat-file', '-t', 'refs/tags/' + tag).strip() == b'tag'
        assert git('rev-parse', 'refs/tags/' + tag).decode().strip() == entry['object']
        assert git('rev-parse', tag + '^{commit}').decode().strip() == entry['commit']
    proposed = subprocess.run(['git', '--no-optional-locks', 'rev-parse', '--verify', '--quiet',
                               'refs/tags/' + baseline['proposed_tag']], cwd=ROOT, env=ENV, capture_output=True)
    assert proposed.returncode == 1, 'Proposed tag is unavailable or tag lookup failed'
    for path in sorted(tracked) if compare_blobs else []:
        assert (ROOT / path).read_bytes() == git('show', baseline['HEAD'] + ':' + path), path
    references(baseline)


def payload(baseline):
    preserve(baseline, complete=True)
    paths = set(baseline['prior_candidate_sha256']) | set(baseline['new_authorised_paths'])
    entries = {}
    for line in (ROOT / MANIFEST).read_text().splitlines():
        match = re.fullmatch(r'\| ([A-Z]+) \| `([^`]+)` \| `([a-f0-9]{64}|EXTERNAL)` \|', line)
        if match:
            category, path, digest = match.groups()
            assert path not in entries, 'Duplicate manifest entry'
            entries[path] = (category, digest)
    assert set(entries) == paths, 'Manifest path mismatch'
    result = {}
    for path in sorted(paths):
        p = ROOT / path
        assert not p.is_symlink() and p.is_file()
        assert not any(part in {'.git', '.lake', '__pycache__', '.DS_Store'} for part in Path(path).parts)
        category = ('TRACKED' if path in baseline['tracked_paths'] else
                    'BLOCKED' if path in baseline['prior_closure_documents'] else
                    'NEW' if path in baseline['new_authorised_paths'] else 'ACCEPTED')
        assert entries[path][0] == category
        result[path] = sha(p)
        if path == MANIFEST:
            assert entries[path][1] == 'EXTERNAL'
        else:
            assert entries[path][1] == result[path], 'Manifest digest mismatch: ' + path
    return result


def extract_auditor(root, destination, baseline):
    lines = (root / 'docs/phase3_closure_verification_log.md').read_text().splitlines(keepends=True)
    start = lines.index('<!-- BEGIN PHASE3 PORTABLE AUDITOR -->\n')
    end = lines.index('<!-- END PHASE3 PORTABLE AUDITOR -->\n')
    assert lines[start + 1] == '```python\n' and lines[end - 1] == '```\n'
    destination.write_text(''.join(lines[start + 2:end - 1]))
    assert sha(destination) == baseline['portable_auditor_sha256']


def main():
    assert not sys.flags.optimize, 'Run without Python optimisation; assertions are integrity checks'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode', choices=['warm', 'cold', 'seal'], required=True)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--cold-result', type=Path, help='Passed full-payload cold observer output for sealing')
    args = parser.parse_args()
    out = args.out.resolve()
    assert out.is_relative_to(ROOT / '.lake/phase3_reference_reconciliation') and not out.exists()
    assert sha(BASELINE) == BASELINE_SHA256
    baseline = json.loads(BASELINE.read_text())
    preserve(baseline, compare_blobs=True)
    out.mkdir(parents=True)
    result = {'status': 'RUNNING', 'mode': args.mode, 'started_utc': datetime.now(timezone.utc).isoformat(),
              'baseline_sha256': BASELINE_SHA256, 'observer_sha256': sha(Path(__file__)),
              'approved_reference_sha256': NEW_MECHANISM, 'historical_files_rewritten': False,
              'staging_commit_tag_push': False, 'protected_reference_writes': False}
    write_json(out / 'verification_summary.json', result)
    try:
        if args.mode == 'warm':
            sys.path.insert(0, str(ROOT / 'scripts'))
            sys.path.insert(0, str(ROOT / 'scripts/phase3'))
            import verify_D5b5 as frozen
            original = frozen.d1.preserve

            def approved_preserve(manifest, compare_blobs=False):
                preserve(baseline, compare_blobs=compare_blobs)
                approved = copy.deepcopy(manifest)
                old_refs = approved['reference_hashes']
                assert set(old_refs) == set(baseline['protected_references'])
                mechanism = baseline['mechanism_transition']['path']
                for path, entry in old_refs.items():
                    expected = OLD_MECHANISM if path == mechanism else baseline['protected_references'][path]['sha256']
                    assert entry['sha256'] == expected, 'Unexpected frozen reference input: ' + path
                old_refs[mechanism]['sha256'] = NEW_MECHANISM
                original(approved, compare_blobs=compare_blobs)

            frozen.d1.preserve = approved_preserve
            audit_out = ROOT / '.lake/phase3_D5b5b' / ('reconciled_' + out.parent.name + '_' + out.name)
            assert not audit_out.exists()
            sys.argv = [str(ROOT / 'scripts/phase3/verify_D5b5.py'), '--gate', 'S4', '--out', str(audit_out),
                        '--prior', str(ROOT / 'docs/phase3_D5b5b_evidence/final')]
            frozen.main()
            audit = json.loads((audit_out / 'verification_summary.json').read_text())
            assert audit['status'] == 'PASS'
            assert (audit['phase3_named'], audit['phase3_theorems'], audit['phase3_records'], audit['combined_records']) == (1169, 801, 1543, 3657)
            result.update(audit_output=str(audit_out.relative_to(ROOT)), audit_summary_sha256=sha(audit_out / 'verification_summary.json'),
                          main_commands=len(audit['commands']), archive_commands=audit['archived_readonly_commands'],
                          reference_substitution='One SHA-256 field in a deep-copied in-memory input; all original checks execute')
        elif args.mode == 'cold':
            expected = payload(baseline)
            cold = out / 'payload'
            cold.mkdir()
            for path in sorted(expected):
                dest = cold / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / path, dest)
            observed = {str(p.relative_to(cold)): sha(p) for p in cold.rglob('*') if p.is_file()}
            assert observed == expected and not (cold / '.git').exists() and not (cold / '.lake').exists()
            write_json(out / 'initial_payload_sha256.json', expected)
            driver = cold / '.lake/closure_driver'
            driver.mkdir(parents=True)
            extract_auditor(cold, driver / 'portable_audit.py', baseline)
            command = ['python3', str(driver / 'portable_audit.py'), '--root', str(cold), '--out', str(cold / '.lake/closure_audit')]
            process = subprocess.run(command, cwd=cold, env=ENV, capture_output=True)
            (out / 'portable_console.txt').write_bytes(process.stdout + process.stderr)
            print((process.stdout + process.stderr).decode(), end='', flush=True)
            assert process.returncode == 0, 'Portable mathematical audit failed'
            audit_path = cold / '.lake/closure_audit/verification_summary.json'
            audit = json.loads(audit_path.read_text())
            assert audit['status'] == 'PASS' and len(audit['commands']) == 41 and audit['archived_readonly_commands'] == 59
            after = {str(p.relative_to(cold)): sha(p) for p in cold.rglob('*')
                     if p.is_file() and '.lake' not in p.relative_to(cold).parts}
            assert after == expected, 'Relocated payload changed during verification'
            assert payload(baseline) == expected, 'Source payload changed during cold audit'
            result.update(payload_count=len(expected), payload_sha256=expected, manifest_sha256=expected[MANIFEST],
                          payload_bytes=sum((ROOT / p).stat().st_size for p in expected),
                          initial_git_free=True, initial_cache_free=True, full_payload_before_and_after_exact=True,
                          audit_command=command, audit_exit_code=process.returncode, main_commands=41, archive_commands=59,
                          audit_summary_sha256=sha(audit_path), audit_output=str(audit_path.parent.relative_to(ROOT)))
        else:
            assert args.cold_result is not None
            cold_out = args.cold_result.resolve()
            assert cold_out.is_relative_to(ROOT / '.lake/phase3_reference_reconciliation')
            cold_result = json.loads((cold_out / 'verification_summary.json').read_text())
            assert cold_result['status'] == 'PASS' and cold_result['mode'] == 'cold'
            assert cold_result['observer_sha256'] == sha(Path(__file__)) and cold_result['baseline_sha256'] == BASELINE_SHA256
            expected = payload(baseline)
            assert expected == cold_result['payload_sha256'], 'Final payload differs from audited full payload'
            tracked = set(baseline['tracked_paths'])
            checks = []
            for path in sorted(set(expected) - tracked):
                command = ['git', '--no-optional-locks', 'diff', '--no-index', '--check', '--', '/dev/null', path]
                check = subprocess.run(command, cwd=ROOT, env=ENV, capture_output=True)
                checks.append({'path': path, 'exit_code': check.returncode})
                assert check.returncode in [0, 1] and not check.stdout and not check.stderr, 'Whitespace failure: ' + path
            write_json(out / 'prospective_whitespace.json', {'status': 'PASS', 'checks': checks})
            for label, command in [('tracked_diff_check', ['git', '--no-optional-locks', 'diff', '--check']),
                                   ('staged_diff_check', ['git', '--no-optional-locks', 'diff', '--cached', '--check'])]:
                check = subprocess.run(command, cwd=ROOT, env=ENV, capture_output=True)
                assert check.returncode == 0 and not check.stdout and not check.stderr, label
                result[label] = {'exit_code': 0, 'diagnostics': ''}
            preserve(baseline, compare_blobs=True, complete=True)
            assert payload(baseline) == expected
            result.update(readiness='PHASE III ARCHIVE PREPARATION READY FOR HUMAN APPROVAL',
                          manifest_sha256=expected[MANIFEST], payload_count=len(expected), payload_sha256=expected,
                          additions=len(checks), unchanged_tracked=871, unchanged_accepted=3404,
                          immutable_prior_closure_documents=7, new_authorised_files=len(baseline['new_authorised_paths']),
                          payload_bytes=sum((ROOT / p).stat().st_size for p in expected),
                          cold_result_sha256=sha(cold_out / 'verification_summary.json'), cold_result=str(cold_out.relative_to(ROOT)),
                          HEAD=baseline['HEAD'], branch=baseline['branch'], index_sha256=baseline['index_sha256'],
                          tags=baseline['tags'], proposed_tag_available=True)
        preserve(baseline, compare_blobs=True, complete=args.mode != 'warm')
        result.update(status='PASS', completed_utc=datetime.now(timezone.utc).isoformat())
        write_json(out / 'verification_summary.json', result)
        write_json(out / 'output_hashes.json', {str(p.relative_to(out)): sha(p) for p in out.rglob('*')
                   if p.is_file() and not p.is_relative_to(out / 'payload') and p.name != 'output_hashes.json'})
        print('PASS: reconciled observer ' + args.mode, flush=True)
    except Exception as error:
        result.update(status='FAIL', error=str(error), completed_utc=datetime.now(timezone.utc).isoformat())
        write_json(out / 'verification_summary.json', result)
        raise


if __name__ == '__main__':
    main()
