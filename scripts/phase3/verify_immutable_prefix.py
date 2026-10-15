"""Immutable-prefix Phase III archival observer; never stages or changes frozen inputs.

The warm mode supplies a documented original-prefix digest to the historical
reference hash reader for MECHANISM only. All other checks remain exact. Cold mode audits
an explicit full-payload export with the preserved portable mathematical auditor.
All outputs must be fresh and ignored. Use ordinary Python 3, without -O.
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
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
BASELINE = ROOT / 'docs/phase3_immutable_prefix_evidence/input_baseline.json'
BASELINE_SHA256 = '4f9c356e0842aeb7a65fd9c94897b33d576555855f5e288b21d01e71fee2c39c'
MANIFEST = 'docs/phase3_archive_staging_manifest_immutable_prefix.md'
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


REFERENCE_OBSERVATIONS = []
PREVIOUS_SNAPSHOT = None
LAST_BUFFER = None


def validate_snapshot(data, baseline, previous=None):
    policy = baseline['mechanism_prefix_policy']
    length = policy['approved_bytes']
    assert length == 1593339 and policy['approved_sha256'] == NEW_MECHANISM
    assert len(data) >= length, 'MECHANISM truncated below approved byte length'
    approved = data[:length]
    assert hashlib.sha256(approved).hexdigest() == NEW_MECHANISM, 'Approved MECHANISM byte prefix changed'
    original = approved[:policy['original_bytes']]
    assert len(original) == 1583471 and hashlib.sha256(original).hexdigest() == OLD_MECHANISM
    if previous is not None:
        prior_length = previous['bytes']
        assert len(data) >= prior_length, 'Observed manuscript snapshot was truncated'
        assert hashlib.sha256(data[:prior_length]).hexdigest() == previous['whole_file_sha256'], 'Observed manuscript growth is not append-only'
    suffix = data[length:]
    return {'whole_file_sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data),
            'lines': len(data.splitlines()), 'approved_prefix_bytes': length,
            'approved_prefix_sha256': NEW_MECHANISM, 'original_prefix_sha256': OLD_MECHANISM,
            'suffix_bytes': len(suffix), 'suffix_sha256': hashlib.sha256(suffix).hexdigest(),
            'suffix_headings': [line for line in suffix.decode('utf-8', errors='replace').splitlines() if line.startswith('#')],
            'suffix_is_mathematical_reference': False}


def references(baseline):
    global PREVIOUS_SNAPSHOT, LAST_BUFFER
    # Exactly one immutable MECHANISM byte buffer per boundary. All provenance
    # and the legacy compatibility digest are derived from this same buffer.
    data = Path(baseline['mechanism_prefix_policy']['path']).read_bytes()
    previous = PREVIOUS_SNAPSHOT or baseline['mechanism_prefix_policy']['initial_provenance_snapshot']
    observation = validate_snapshot(data, baseline, previous)
    fixed = {}
    for path, entry in baseline['fixed_reference_hashes'].items():
        fixed[path] = sha(Path(path))
        assert fixed[path] == entry['sha256'], 'Protected reference drift: ' + path
    observation.update(observed_utc=datetime.now(timezone.utc).isoformat(), fixed_reference_hashes=fixed)
    PREVIOUS_SNAPSHOT = observation
    LAST_BUFFER = data
    REFERENCE_OBSERVATIONS.append(observation)
    return observation


def policy_self_tests(baseline):
    approved = LAST_BUFFER[:baseline['mechanism_prefix_policy']['approved_bytes']]
    checks = []

    def accept(label, data, previous=None):
        observed = validate_snapshot(data, baseline, previous)
        assert observed['approved_prefix_sha256'] == NEW_MECHANISM and not observed['suffix_is_mathematical_reference']
        checks.append({'case': label, 'expected': 'accept', 'result': 'PASS'})
        return observed

    def reject(label, data, previous=None):
        try:
            validate_snapshot(data, baseline, previous)
        except AssertionError:
            checks.append({'case': label, 'expected': 'reject', 'result': 'PASS'})
            return
        raise AssertionError('Prefix policy accepted invalid case: ' + label)

    accept('exact approved bytes with no suffix', approved)
    first = accept('arbitrary unapproved suffix', approved + b'provenance only\n')
    accept('further append changes whole hash', approved + b'provenance only\nadditional material\n', first)
    accept('arbitrary byte suffix does not become reference', approved + b'\xff\x00suffix')
    reject('truncation of approved prefix', approved[:-1])
    reject('replacement of approved prefix', b'X' * len(approved))
    reject('single byte alteration of approved prefix', bytes([approved[0] ^ 1]) + approved[1:])
    reject('insertion in approved prefix', approved[:100] + b'X' + approved[100:])
    reject('deletion in approved prefix', approved[:100] + approved[101:] + b'Z')
    reject('truncation of observed suffix', approved, first)
    reject('rewrite of observed suffix', approved + b'changed provenance\n', first)
    return {'status': 'PASS', 'cases': checks, 'test_data_written_to_reference_tree': False}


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
    return references(baseline)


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
                    'HISTORICAL' if path in baseline['prior_reconciliation_files'] else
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
    parser.add_argument('--prior-result', type=Path, help='Previous PASS observer summary directory; append-only provenance chain')
    parser.add_argument('--cold-result', type=Path, help='Passed full-payload cold observer output for sealing')
    args = parser.parse_args()
    out = args.out.resolve()
    assert out.is_relative_to(ROOT / '.lake/phase3_immutable_prefix') and not out.exists()
    assert sha(BASELINE) == BASELINE_SHA256
    baseline = json.loads(BASELINE.read_text())
    import base64
    evidence = baseline['mechanism_prefix_policy']['authenticated_length_evidence']
    captured = base64.b64decode(evidence['captured_record_base64'])
    assert hashlib.sha256(captured).hexdigest() == evidence['sha256'] == '35a528aac103fba3b9efb01134a3a977e3ce79a64a914fc36f2ffddc11342d39'
    captured_json = json.loads(captured)
    assert captured_json['observed_bytes'] - captured_json['subsequent_bytes'] == baseline['mechanism_prefix_policy']['approved_bytes'] == 1593339
    assert captured_json['approved_18050_line_prefix_sha256'] == NEW_MECHANISM
    global PREVIOUS_SNAPSHOT
    predecessor = args.cold_result if args.mode == 'seal' else args.prior_result
    if predecessor is not None:
        prior_dir = predecessor.resolve()
        assert prior_dir.is_relative_to(ROOT / '.lake/phase3_immutable_prefix')
        prior = json.loads((prior_dir / 'verification_summary.json').read_text())
        assert prior['status'] == 'PASS' and prior['baseline_sha256'] == BASELINE_SHA256 and prior['observer_sha256'] == sha(Path(__file__))
        PREVIOUS_SNAPSHOT = prior['latest_reference_snapshot']
    preserve(baseline, compare_blobs=True)
    out.mkdir(parents=True)
    result = {'status': 'RUNNING', 'mode': args.mode, 'started_utc': datetime.now(timezone.utc).isoformat(),
              'baseline_sha256': BASELINE_SHA256, 'observer_sha256': sha(Path(__file__)),
              'approved_prefix_sha256': NEW_MECHANISM, 'approved_prefix_bytes': 1593339, 'historical_files_rewritten': False,
              'staging_commit_tag_push': False, 'protected_reference_writes': False}
    write_json(out / 'verification_summary.json', result)
    try:
        write_json(out / 'prefix_policy_tests.json', policy_self_tests(baseline))
        if args.mode == 'warm':
            sys.path.insert(0, str(ROOT / 'scripts'))
            sys.path.insert(0, str(ROOT / 'scripts/phase3'))
            import verify_D5b5 as frozen
            original = frozen.d1.preserve

            def approved_preserve(manifest, compare_blobs=False):
                snapshot = preserve(baseline, compare_blobs=compare_blobs)
                # The legacy MECHANISM full-file assertion is intentionally
                # reinterpreted as an authenticated ORIGINAL-snapshot digest.
                # It does NOT check the living whole-file hash. Other sha calls
                # and every historical mathematical/Git/payload check are exact.
                mechanism = baseline['mechanism_prefix_policy']['path']
                old_refs = manifest['reference_hashes']
                assert set(old_refs) == set(baseline['fixed_reference_hashes']) | {mechanism}
                for path, entry in old_refs.items():
                    expected = OLD_MECHANISM if path == mechanism else baseline['fixed_reference_hashes'][path]['sha256']
                    assert entry['sha256'] == expected
                old_sha = frozen.d1.sha

                def compatibility_sha(path):
                    if Path(path).resolve() == Path(mechanism):
                        return snapshot['original_prefix_sha256']
                    return old_sha(path)

                frozen.d1.sha = compatibility_sha
                try:
                    original(manifest, compare_blobs=compare_blobs)
                finally:
                    frozen.d1.sha = old_sha

            frozen.d1.preserve = approved_preserve
            audit_out = ROOT / '.lake/phase3_D5b5b' / ('immutable_prefix_' + out.parent.name + '_' + out.name)
            assert not audit_out.exists()
            sys.argv = [str(ROOT / 'scripts/phase3/verify_D5b5.py'), '--gate', 'S4', '--out', str(audit_out),
                        '--prior', str(ROOT / 'docs/phase3_D5b5b_evidence/final')]
            frozen.main()
            audit = json.loads((audit_out / 'verification_summary.json').read_text())
            assert audit['status'] == 'PASS'
            assert (audit['phase3_named'], audit['phase3_theorems'], audit['phase3_records'], audit['combined_records']) == (1169, 801, 1543, 3657)
            result.update(audit_output=str(audit_out.relative_to(ROOT)), audit_summary_sha256=sha(audit_out / 'verification_summary.json'),
                          main_commands=len(audit['commands']), archive_commands=audit['archived_readonly_commands'],
                          reference_compatibility='Historical MECHANISM hash reader receives authenticated original-snapshot prefix digest; living whole-file equality is replaced by prefix/append-only checks; all other checks exact')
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
            assert cold_out.is_relative_to(ROOT / '.lake/phase3_immutable_prefix')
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
                          immutable_prior_closure_documents=7, immutable_prior_reconciliation_files=6, unchanged_prior_candidate=3417, new_authorised_files=len(baseline['new_authorised_paths']),
                          payload_bytes=sum((ROOT / p).stat().st_size for p in expected),
                          cold_result_sha256=sha(cold_out / 'verification_summary.json'), cold_result=str(cold_out.relative_to(ROOT)),
                          HEAD=baseline['HEAD'], branch=baseline['branch'], index_sha256=baseline['index_sha256'],
                          tags=baseline['tags'], proposed_tag_available=True)
        preserve(baseline, compare_blobs=True, complete=args.mode != 'warm')
        result.update(reference_boundaries=len(REFERENCE_OBSERVATIONS), latest_reference_snapshot=REFERENCE_OBSERVATIONS[-1],
                      reference_observations=REFERENCE_OBSERVATIONS, status='PASS', completed_utc=datetime.now(timezone.utc).isoformat())
        write_json(out / 'verification_summary.json', result)
        write_json(out / 'output_hashes.json', {str(p.relative_to(out)): sha(p) for p in out.rglob('*')
                   if p.is_file() and not p.is_relative_to(out / 'payload') and p.name != 'output_hashes.json'})
        print('PASS: immutable-prefix observer ' + args.mode, flush=True)
    except Exception as error:
        result.update(reference_observations=REFERENCE_OBSERVATIONS, status='FAIL', error=str(error), completed_utc=datetime.now(timezone.utc).isoformat())
        write_json(out / 'verification_summary.json', result)
        raise


if __name__ == '__main__':
    main()
