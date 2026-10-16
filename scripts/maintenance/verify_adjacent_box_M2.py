"""M2-only maintenance gates; new outputs only, no staging or remote operations."""
import sys
sys.dont_write_bytecode = True
import ast
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import time

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'docs/postrelease_adjacent_box_M2_evidence'
TARGET = 'TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box'
CERT = 'TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive'
SOURCE = 'TurmiteLean/Phase3/GammaReturnBoxExamples.lean'
FOUNDATIONS = {'propext', 'Classical.choice', 'Quot.sound'}
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONUTF8='1', GIT_OPTIONAL_LOCKS='0')
for key in ['LEAN_PATH', 'LEAN_SRC_PATH', 'PYTHONPATH', 'PYTHONHOME']:
    ENV.pop(key, None)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dump(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + '\n')


def signatures(text):
    blocks = {}
    name = None
    for line in text.splitlines():
        m = re.match(r'^@?(TurmiteLean\.[\w.]+)\s*:', line)
        if m:
            name = m.group(1)
            assert name not in blocks
            blocks[name] = []
        assert name is not None, line
        blocks[name].append(line)
    return {n: '\n'.join(x) for n, x in blocks.items()}


def foundations(text):
    result = {}
    for line in text.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        assert m, line
        result[m.group(1)] = sorted((m.group(2) or '').split(', ')) if m.group(2) else []
    return result


def foundation_memberships(records):
    assert isinstance(records, dict), 'Foundation records must be a dictionary'
    canonical = {}
    for name, raw in records.items():
        assert isinstance(name, str), 'Foundation declaration names must be strings'
        assert isinstance(raw, list), 'Foundation entries must be lists'
        assert all(isinstance(ax, str) for ax in raw), 'Foundation names must be strings'
        assert len(raw) == len(set(raw)), 'Duplicate foundation names'
        names = frozenset(raw)
        assert names <= FOUNDATIONS, 'Unapproved foundation name'
        canonical[name] = names
    return canonical


def assert_same_foundations(expected, actual):
    left = foundation_memberships(expected)
    right = foundation_memberships(actual)
    assert left.keys() == right.keys(), 'Foundation declaration keys differ'
    assert left == right, 'Foundation memberships differ'


def parse_graph(text):
    rows = [json.loads(x.removeprefix('AUDIT_DECL ')) for x in text.splitlines() if x.startswith('AUDIT_DECL ')]
    assert len(rows) == len(text.splitlines()), 'Unexpected inspector diagnostics'
    result = {x['name']: x for x in rows}
    assert len(result) == len(rows)
    for x in rows:
        assert set(x['type_dependencies'] + x['value_dependencies']) <= result.keys(), x['name']
    return result


def closure(graph, name):
    seen = set()
    todo = list(graph[name]['type_dependencies'] + graph[name]['value_dependencies'])
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        todo.extend(graph[n]['type_dependencies'])
        todo.extend(graph[n]['value_dependencies'])
    seen.discard(name)
    return seen


def main(*, check_git_provenance=True):
    assert not (OUT / 'gate_summary.json').exists(), 'Never overwrite a gate run'
    pre = json.loads((OUT / 'preflight.json').read_text())
    scratch = ROOT / pre['scratch']
    baseline, candidate = scratch / 'baseline', scratch / 'candidate'
    summary = {'status': 'RUNNING', 'scope': 'M2 only', 'commands': [], 'gates': [],
               'maintenance_branch': 'maintenance/adjacent-box' if check_git_provenance else None,
               'repository_provenance': 'in_process' if check_git_provenance else 'separate_original_repository',
               'release_commit': pre['HEAD'],
               'scratch': pre['scratch'], 'historical_verifiers_modified': False}
    logs = OUT / 'logs'
    logs.mkdir()

    def save():
        dump(OUT / 'gate_summary.json', summary)

    def run(label, command, cwd=candidate, expected_exit=0, required=()):
        print('Running ' + label, flush=True)
        started = datetime.now(timezone.utc).isoformat()
        timer = time.monotonic()
        result = subprocess.run(command, cwd=cwd, env=ENV, capture_output=True)
        data = result.stdout + result.stderr
        path = logs / (str(len(summary['commands']) + 1).zfill(3) + '_' + label + '.txt')
        assert not path.exists()
        path.write_bytes(data)
        entry = {'label': label, 'command': command, 'cwd': str(cwd), 'exit_code': result.returncode,
                 'expected_exit_code': expected_exit, 'started_utc': started,
                 'seconds': round(time.monotonic() - timer, 3), 'output': str(path.relative_to(ROOT)),
                 'output_sha256': sha(data)}
        summary['commands'].append(entry)
        save()
        assert result.returncode == expected_exit, label + ': ' + data.decode()[-6000:]
        text = data.decode()
        for fragment in required:
            assert fragment in text, (label, fragment)
        return text

    def gate(name, **details):
        summary['gates'].append({'gate': name, 'status': 'PASS', **details})
        save()
        print('PASS ' + name, flush=True)

    def probe(label, names, cwd=candidate):
        p = cwd / '.lake/maintenance_probes' / (label + '.lean')
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text('import TurmiteLean.Phase3.All\nimport TurmiteLean.Phase2.All\n' +
                     ''.join('#check @' + n + '\n' for n in names))
        return signatures(run(label, ['lake', 'env', 'lean', str(p.relative_to(cwd))], cwd))

    try:
        save()
        assert (ROOT / SOURCE).read_bytes().count(CERT.encode()) == 1
        expected = (OUT / 'approved_expected_type.txt').read_text()
        contract = json.loads((OUT / 'independent_contract.json').read_text())
        assert sha(expected.encode()) == contract['expected_type_sha256']
        assert expected.rstrip() in (ROOT / 'scripts/maintenance/AdjacentBoxSignature.lean').read_text()
        assert sha((ROOT / contract['source_report']).read_bytes()) == contract['source_report_sha256']
        for dest in [baseline, candidate]:
            assert not dest.exists()
            dest.mkdir()
            with tarfile.open(scratch / 'v3.tar') as tf:
                assert all(not Path(m.name).is_absolute() and '..' not in Path(m.name).parts
                           and (m.isfile() or m.isdir()) for m in tf.getmembers())
                tf.extractall(dest)
            for rel in ['scripts/maintenance/AdjacentBoxSignature.lean',
                        'scripts/maintenance/AdjacentBoxPhysical.lean',
                        'scripts/maintenance/InspectAdjacentBoxRelease.lean']:
                (dest / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / rel, dest / rel)
        shutil.copyfile(ROOT / SOURCE, candidate / SOURCE)
        run('lean_version', ['lean', '--version'], required=('version 4.34.1',))
        run('candidate_aggregate_build', ['lake', 'build', 'TurmiteLean.Phase3.All', 'TurmiteLean.Phase2.All'])
        signature_output = run('independent_signature_and_telescope',
            ['lake', 'env', 'lean', 'scripts/maintenance/AdjacentBoxSignature.lean'], required=('SIGNATURE_PASS:',))
        gate('M2.1', expected_type_sha256=contract['expected_type_sha256'],
             binders=[{'name': 'i', 'info': 'explicit'}, {'name': 'hi', 'info': 'explicit'}], positive_certificate_outer_parameters=0)

        run('physical_all_admitted_labels_and_ports',
            ['lake', 'env', 'lean', 'scripts/maintenance/AdjacentBoxPhysical.lean'], required=('PHYSICAL_PASS:',))
        src = (candidate / SOURCE).read_text()
        header = src[:src.index('/--')]
        theorem = src[src.index('theorem adjacent_box '):src.index('\ndef c1SmallBox')]
        bad = header + '\nset_option autoImplicit false\n' + theorem.replace(
            'theorem adjacent_box ', 'theorem deliberately_unknown_certificate ', 1).replace(CERT, 'adjacent_star0', 1)
        bad += '\nend TurmiteLean.Phase3.GammaReturnBoxExamples\n'
        p = candidate / '.lake/maintenance_probes/UnknownIdentifier.lean'
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(bad)
        (OUT / 'unknown_identifier_fixture.lean.txt').write_text(bad)
        run('unknown_identifier_expected_rejection', ['lake', 'env', 'lean', str(p.relative_to(candidate))],
            expected_exit=1, required=('Unknown identifier `adjacent_star0`', 'autoImplicit'))
        tree = ast.parse((ROOT / 'scripts/phase3/verify_D5b5.py').read_text())
        controls = next(ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign)
                        and any(isinstance(t, ast.Name) and t.id == 'PHYSICAL_CONTROLS' for t in n.targets))
        names = ['TurmiteLean.Phase3.' + module + '.' + n for group in controls.values()
                 for module, ns in group.items() for n in ns]
        assert len(names) == len(set(names)) == 50
        physical_types = probe('fifty_phase3_physical_certificates', names)
        frozen_types = signatures((ROOT / 'docs/phase3_D5b5b_evidence/final/Phase3AllConstantChecks.txt').read_text())
        for n in names:
            if n != TARGET:
                assert physical_types[n] == frozen_types[n], n
        dump(OUT / 'physical_controls.json', {'count': 50, 'exact_types': physical_types,
            'changed_type': TARGET, 'independent_signature_gate': 'M2.1', 'all_admitted_labels': [0, 3], 'physical_ports': 8})
        gate('M2.2', physical_control_count=50, admitted_labels=[0, 3], expected_unknown_identifier_rejected=True)

        run('baseline_aggregate_build', ['lake', 'build', 'TurmiteLean.Phase3.All', 'TurmiteLean.Phase2.All'], baseline)
        before = parse_graph(run('baseline_full_declaration_graph',
            ['lake', 'env', 'lean', 'scripts/maintenance/InspectAdjacentBoxRelease.lean'], baseline))
        after = parse_graph(run('candidate_full_declaration_graph',
            ['lake', 'env', 'lean', 'scripts/maintenance/InspectAdjacentBoxRelease.lean']))
        project = {n for n, x in before.items() if x['project']}
        assert len(project) == 3741 and project == {n for n, x in after.items() if x['project']}
        named = json.loads((ROOT / 'docs/phase3_D5b5b_evidence/final/phase3_declarations.json').read_text())
        assert len(named) == 1169 and sum(x['kind'] == 'theorem' for x in named) == 801
        assert all(x['name'] in project for x in named)
        assert len([n for n in project if n.startswith('TurmiteLean.Phase3.')]) == 1543
        assert len([n for n in project if before[n]['phase3']]) == 1555
        changed_types = {n for n in project if before[n]['type'] != after[n]['type'] or before[n]['type_hash'] != after[n]['type_hash']}
        changed_values = {n for n in project if before[n]['value_hash'] != after[n]['value_hash']}
        assert changed_types == {TARGET}, sorted(changed_types)
        assert changed_values <= {TARGET}, sorted(changed_values)
        assert [(b['name'], b['info']) for b in before[TARGET]['binders']] == [('adjacent_star0', 'implicit'), ('i', 'explicit'), ('hi', 'explicit')]
        assert [(b['name'], b['info']) for b in after[TARGET]['binders']] == [('i', 'explicit'), ('hi', 'explicit')]
        assert before[CERT]['type'] == after[CERT]['type'] and before[CERT]['value_hash'] == after[CERT]['value_hash']
        assert TARGET not in closure(before, CERT) and TARGET not in closure(after, CERT)
        comparisons = []
        changed_recursive = []
        for n in sorted(project):
            b, a = before[n], after[n]
            bc, ac = closure(before, n), closure(after, n)
            if bc != ac:
                changed_recursive.append(n)
            assert set(a['foundations']) <= FOUNDATIONS
            if n != TARGET:
                assert b['type_dependencies'] == a['type_dependencies'] and b['value_dependencies'] == a['value_dependencies'], n
                assert bc == ac, n
            comparisons.append({'name': n, 'type_before_sha256': sha(b['type'].encode()),
                'type_after_sha256': sha(a['type'].encode()), 'type_structural_hash_equal': b['type_hash'] == a['type_hash'],
                'proof_or_value_structural_hash_equal': b['value_hash'] == a['value_hash'],
                'recursive_before_count': len(bc), 'recursive_after_count': len(ac),
                'recursive_before_sha256': sha('\n'.join(sorted(bc)).encode()),
                'recursive_after_sha256': sha('\n'.join(sorted(ac)).encode()),
                'foundations_before': b['foundations'], 'foundations_after': a['foundations']})
        assert_same_foundations({n: before[n]['foundations'] for n in project},
                                {n: after[n]['foundations'] for n in project})
        assert set(changed_recursive) <= {TARGET}
        dependants = sorted(n for n in project if n != TARGET and TARGET in closure(after, n))
        assert not dependants
        frozen_foundations = foundations((ROOT / 'docs/phase3_D5b5b_evidence/final/combined_kernel_audit.txt').read_text())
        assert len(frozen_foundations) == 3657
        assert_same_foundations(frozen_foundations,
                                {n: after[n]['foundations'] for n in project if n.startswith('TurmiteLean.')})
        dump(OUT / 'all_original_constant_comparisons.json', comparisons)
        delta = {'declaration': TARGET, 'before': before[TARGET], 'after': after[TARGET],
                 'recursive_added': sorted(closure(after, TARGET) - closure(before, TARGET)),
                 'recursive_removed': sorted(closure(before, TARGET) - closure(after, TARGET)),
                 'direct_type_added': sorted(set(after[TARGET]['type_dependencies']) - set(before[TARGET]['type_dependencies'])),
                 'direct_type_removed': sorted(set(before[TARGET]['type_dependencies']) - set(after[TARGET]['type_dependencies'])),
                 'direct_proof_added': sorted(set(after[TARGET]['value_dependencies']) - set(before[TARGET]['value_dependencies'])),
                 'direct_proof_removed': sorted(set(before[TARGET]['value_dependencies']) - set(after[TARGET]['value_dependencies'])),
                 'dependants': dependants}
        dump(OUT / 'exact_theorem_change.json', delta)
        current_types = probe('candidate_phase3_inventory', sorted(frozen_types))
        assert {n for n in frozen_types if current_types[n] != frozen_types[n]} == {TARGET}
        dump(OUT / 'proposed_phase3_constant_inventory.json', current_types)
        dump(OUT / 'proposed_phase3_named_inventory.json', [{**x, 'exact_kernel_type': after[x['name']]['type']} for x in named])
        implicit = []
        for n in sorted(project):
            if not after[n]['phase3']:
                continue
            for b in after[n]['binders']:
                if b['info'] not in ['implicit', 'strictImplicit', 'instance'] or not b['proof']:
                    continue
                if any(n.startswith('TurmiteLean.Phase3.' + family + '.') for family in ['PieceConnected', 'RouteConnected', 'SiteConnected']):
                    classification = 'generated connectivity parameter'
                elif n.startswith('TurmiteLean.Phase3.SiteSelection.mk.'):
                    classification = 'generated structure proof field'
                elif n == 'TurmiteLean.Phase3.slot_erase_dups_nodup' and b['info'] == 'instance':
                    classification = 'explicit LawfulBEq instance'
                else:
                    raise AssertionError('New suspect binder: ' + n + ' ' + b['name'])
                implicit.append({'name': n, **b, 'classification': classification})
        assert len(implicit) == 44
        dump(OUT / 'reviewed_implicit_proof_binders.json', implicit)
        # Known universe controls have their expected failures declared in advance.
        overlays = candidate / '.lake/maintenance_probes/noauto'
        overlays.mkdir()
        rows = []
        for path in sorted((candidate / 'TurmiteLean/Phase3').glob('*.lean')):
            if path.name == 'All.lean':
                continue
            text = path.read_text()
            lines = text.splitlines(keepends=True)
            index = max(i for i, line in enumerate(lines) if line.startswith('import ')) + 1
            variant = ''.join(lines[:index]) + '\nset_option autoImplicit false\n' + ''.join(lines[index:])
            fixture = overlays / path.name
            fixture.write_text(variant)
            known_universe = path.stem in ['GammaPieces', 'GammaSlots']
            run('noauto_' + path.stem, ['lake', 'env', 'lean', str(fixture.relative_to(candidate))],
                expected_exit=1 if known_universe else 0,
                required=('unknown universe level `u`',) if known_universe else ())
            if known_universe:
                explicit = overlays / (path.stem + 'ExplicitUniverses.lean')
                explicit.write_text(variant.replace('set_option autoImplicit false', 'set_option autoImplicit false\nuniverse u v', 1))
                run('noauto_explicit_universes_' + path.stem, ['lake', 'env', 'lean', str(explicit.relative_to(candidate))])
            rows.append({'source': str(path.relative_to(candidate)), 'term_name_check': 'PASS',
                         'known_universe_control': known_universe})
        assert len(rows) == 28
        theorem_reviews = []
        for x in named:
            if x['kind'] == 'theorem':
                k = after[x['name']]
                text = '\n'.join((candidate / x['file']).read_text().splitlines()[x['line']-1:]).split(':=', 1)[0]
                theorem_reviews.append({**x, 'source_statement': text.rstrip(), 'type': k['type'],
                                        'binders': k['binders'], 'unknown_name_control': 'PASS'})
        assert len(theorem_reviews) == 801
        dump(OUT / 'all_801_theorem_binder_checks.json', theorem_reviews)
        dump(OUT / 'noauto_module_controls.json', rows)
        gate('M2.3', compared_project_constants=3741, compared_phase3_constants=1555,
             archived_phase3_prefix_constants=1543, private_auxiliaries=12, named_theorems=801,
             intentional_type_changes=[TARGET], recursive_dependency_changes=changed_recursive,
             unexpected_suspects=[], dependants=[])

        run('candidate_default_lake_build', ['lake', 'build'])
        run('candidate_phase2_phase3_rebuild', ['lake', 'build', 'TurmiteLean.Phase2.All', 'TurmiteLean.Phase3.All'])
        archive_out = candidate / '.lake/maintenance_M2_archive_readonly'
        run('unmodified_archive_phase2_readonly_audit', ['python3', 'docs/phase2_closure_evidence/audit_archive.py',
             '--root', '.', '--out', str(archive_out.relative_to(candidate))])
        ar = json.loads((archive_out / 'verification_summary.json').read_text())
        assert ar['status'] == 'PASS' and ar['archived_signatures'] == 738 and ar['archived_records'] == 1552
        assert ar['phase2_named'] == 466 and ar['combined_records'] == 2114
        shutil.copytree(archive_out, OUT / 'archive_phase2_readonly')
        sys.path.insert(0, str(ROOT / 'scripts'))
        import verify_phase2 as v
        sources = sorted((ROOT / 'TurmiteLean').rglob('*.lean')) + sorted((ROOT / 'scripts/maintenance').glob('*.lean'))
        v.scan(sources)
        for relative, h in pre['payload_sha256'].items():
            assert sha((baseline / relative).read_bytes()) == h, 'Baseline changed: ' + relative
            b = (candidate / relative).read_bytes()
            want = (ROOT / relative).read_bytes()
            assert b == want, 'Candidate/working source mismatch: ' + relative
            if relative != SOURCE:
                assert sha(want) == h, 'Unexpected tracked change: ' + relative
        # Preserve the exact before/after byte substitution, not merely a one-line diff count.
        old = (baseline / SOURCE).read_bytes()
        assert old.count(b'(adjacentGamma 0) adjacent_star0\n') == 1
        assert (ROOT / SOURCE).read_bytes() == old.replace(b'(adjacentGamma 0) adjacent_star0\n',
            b'(adjacentGamma 0) ' + CERT.encode() + b'\n', 1)
        for relative, h in pre['m1_sha256'].items():
            assert sha((ROOT / relative).read_bytes()) == h
        if check_git_provenance:
            def git(*xs):
                return subprocess.check_output(['git', '--no-optional-locks', *xs], cwd=ROOT, env=ENV).decode().strip()
            assert git('branch', '--show-current') == 'maintenance/adjacent-box'
            assert git('rev-parse', 'HEAD') == pre['HEAD']
            assert git('diff', '--cached', '--name-only') == ''
            assert git('diff', '--name-only') == SOURCE
            for tag, record in pre['tags'].items():
                assert git('rev-parse', 'refs/tags/' + tag) == record['object']
                assert git('rev-parse', tag + '^{commit}') == record['target']
                assert git('cat-file', '-t', 'refs/tags/' + tag) == 'tag'
            run('working_tree_whitespace', ['git', '--no-optional-locks', 'diff', '--check'], ROOT)
            diff = subprocess.check_output(['git', '--no-optional-locks', 'diff', '--', SOURCE], cwd=ROOT, env=ENV)
            (OUT / 'exact_source.diff').write_bytes(diff)
        gate('M2.4', archive_readonly_commands=len(ar['commands']), archived_signatures=738,
             archived_dependency_records=1552, phase2_named=466, phase2_dependency_records=2114,
             release_files_retrievable_and_preserved=3424, working_source_changes=1,
             scanned_sources=len(sources), tags_preserved=True if check_git_provenance else None,
             m1_reports_preserved=True, nothing_staged=True if check_git_provenance else None,
             repository_provenance="in_process" if check_git_provenance else "separate_original_repository")
        summary.update(status='PASS', completed_utc=datetime.now(timezone.utc).isoformat(),
                       next_action='Stop for mathematical review; M3 not authorised')
        save()
        print('PASS M2 — STOP FOR REVIEW', flush=True)
    except Exception as error:
        summary.update(status='BLOCKED', error=str(error), stopped_utc=datetime.now(timezone.utc).isoformat())
        save()
        print('BLOCKED: ' + str(error), flush=True)
        raise


if __name__ == '__main__':
    main()
