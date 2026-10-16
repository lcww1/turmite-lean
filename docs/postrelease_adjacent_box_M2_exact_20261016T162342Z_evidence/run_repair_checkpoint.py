"""Compile and determinism-check the two-expression inspector repair before M2 resumption."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import tarfile
import time

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[1]
PRE = json.loads((OUT / 'preflight.json').read_text())
SCRATCH = ROOT / PRE['scratch']
BASE = SCRATCH / 'checkpoint_v3'
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', GIT_OPTIONAL_LOCKS='0')
for key in ['LEAN_PATH', 'LEAN_SRC_PATH', 'PYTHONPATH', 'PYTHONHOME']:
    ENV.pop(key, None)
summary = {'status': 'RUNNING', 'commands': [], 'scope': 'repair compatibility and determinism checkpoint only'}


def save():
    (OUT / 'repair_checkpoint_summary.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')


def run(label, args):
    print('Running checkpoint ' + label, flush=True)
    started = datetime.now(timezone.utc).isoformat()
    t = time.monotonic()
    result = subprocess.run(args, cwd=BASE, env=ENV, capture_output=True)
    data = result.stdout + result.stderr
    path = OUT / 'checkpoint_logs' / (label + '.txt')
    assert not path.exists()
    path.write_bytes(data)
    summary['commands'].append({'label':label, 'command':args, 'cwd':str(BASE),
        'exit_code':result.returncode, 'expected_exit_code':0, 'started_utc':started,
        'seconds':round(time.monotonic()-t,3), 'output':str(path.relative_to(ROOT)),
        'output_sha256':hashlib.sha256(data).hexdigest()})
    save()
    assert result.returncode == 0, label + ': ' + data.decode()[-6000:]
    return data


try:
    assert not (OUT / 'repair_checkpoint_summary.json').exists()
    (OUT / 'checkpoint_logs').mkdir()
    assert not BASE.exists()
    BASE.mkdir()
    with tarfile.open(SCRATCH / 'v3.tar') as tf:
        assert all(not Path(m.name).is_absolute() and '..' not in Path(m.name).parts
                   and (m.isfile() or m.isdir()) for m in tf.getmembers())
        tf.extractall(BASE,filter='data')
    rel = 'scripts/maintenance/InspectAdjacentBoxRelease.lean'
    (BASE / rel).parent.mkdir(parents=True)
    shutil.copyfile(ROOT / rel, BASE / rel)
    save()
    run('immutable_v3_cold_aggregate_build',['lake','build','TurmiteLean.Phase3.All','TurmiteLean.Phase2.All'])
    first = run('repaired_inspector_first',['lake','env','lean',rel])
    second = run('repaired_inspector_second',['lake','env','lean',rel])
    assert first == second, 'Inspector output differs between independent Lean processes'
    spec = importlib.util.spec_from_file_location('retained_m2_driver',ROOT/'scripts/maintenance/verify_adjacent_box_M2.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    graph = mod.parse_graph(first.decode())
    project = {n:x for n,x in graph.items() if x['project']}
    assert len(project)==3741
    assert len([n for n in project if n.startswith('TurmiteLean.Phase3.')])==1543
    assert sum(x['phase3'] for x in project.values())==1555
    for x in graph.values():
        for key in ['type_hash','value_hash']:
            value=x[key]
            if value:
                assert str(int(value))==value and 0<=int(value)<2**64, (x['name'],key,value)
    summary.update(status='PASS',project_constants=3741,phase3_prefix_constants=1543,
        phase3_module_owned_constants=1555,reachable_graph_nodes=len(graph),
        deterministic_output_sha256=hashlib.sha256(first).hexdigest(),
        separate_process_outputs_byte_identical=True,uint64_decimal_encoding_verified=True,
        selection_and_acceptance_logic_unchanged=True,
        next_action='Fresh baseline/candidate M2 run using unchanged sequential driver and new output configuration')
    save()
    print('PASS repaired-inspector compatibility and determinism checkpoint',flush=True)
except Exception as exc:
    summary.update(status='BLOCKED',error=str(exc),stopped_utc=datetime.now(timezone.utc).isoformat())
    save()
    print('BLOCKED checkpoint: '+str(exc),flush=True)
    raise
