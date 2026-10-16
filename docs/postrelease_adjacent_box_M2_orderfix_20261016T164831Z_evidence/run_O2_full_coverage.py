"""Complete the historical 41-command coverage without changing a historical verifier.
The archive command is referenced from the same fresh run, avoiding a duplicate 59-command run.
"""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
import subprocess
import time

OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
PRE=json.loads((OUT/'preflight.json').read_text())
CAND=ROOT/PRE['scratch']/'candidate'
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1',GIT_OPTIONAL_LOCKS='0')
for key in ['LEAN_PATH','LEAN_SRC_PATH','PYTHONPATH','PYTHONHOME']:
    ENV.pop(key,None)
core=json.loads((OUT/'gate_summary.json').read_text())
assert core['status']=='PASS','Core M2 driver must pass before the O2 supplement'
assert json.loads((OUT/'O1_required_dependency_barrier.json').read_text())['status']=='PASS'
summary_path=OUT/'O2_full_41_summary.json'
assert not summary_path.exists()
logs=OUT/'O2_full_logs';logs.mkdir()
probes=CAND/'.lake/orderfix_O2_probes';probes.mkdir()
summary={'status':'RUNNING','commands':[],'historical_41_coverage':[],
         'historical_files_modified':False,'archived_command_reuses_same_fresh_run':True}
def save():
    summary_path.write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
def run(label,args):
    print('O2 '+label,flush=True)
    started=datetime.now(timezone.utc).isoformat();t=time.monotonic()
    result=subprocess.run(args,cwd=CAND,env=ENV,capture_output=True)
    data=result.stdout+result.stderr
    p=logs/(label+'.txt');assert not p.exists();p.write_bytes(data)
    summary['commands'].append({'label':label,'command':args,'cwd':str(CAND),
        'exit_code':result.returncode,'expected_exit_code':0,'started_utc':started,
        'seconds':round(time.monotonic()-t,3),'output':str(p.relative_to(ROOT)),
        'output_sha256':hashlib.sha256(data).hexdigest()})
    save()
    assert result.returncode==0,label+': '+data.decode()[-6000:]
    return data

try:
    save()
    historic=ROOT/'.lake/phase3_release/20261015T224211Z/committed_snapshot/.lake/closure_audit/verification_summary.json'
    assert hashlib.sha256(historic.read_bytes()).hexdigest()=='d48fdcc86310ceb2d81728aa25abec17f7a1a9eac8a0dd915b7b4c3e97fb9d0b'
    historic_commands=json.loads(historic.read_text())['commands'];assert len(historic_commands)==41
    spec=importlib.util.spec_from_file_location('orderfix_driver_coverage',ROOT/'scripts/maintenance/verify_adjacent_box_M2.py')
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    phase3=ROOT/'docs/phase3_D5b5b_evidence/final'
    phase2=ROOT/'docs/phase2_D4b_evidence/final'
    frozen3=m.signatures((phase3/'Phase3AllConstantChecks.txt').read_text())
    frozen_named=m.signatures((phase3/'Phase3StatementChecks.txt').read_text())
    probe_specs={
        'Phase3StatementChecks':frozen_named,
        'Phase3AllConstantChecks':frozen3,
        'Phase2Names':m.signatures((phase2/'Phase2StatementChecks.txt').read_text()),
        'Phase2AdditionalTypes':m.signatures((phase2/'Phase2AllConstantChecks.txt').read_text()),
        'ArchiveNames':m.signatures((ROOT/'docs/closure_evidence/c2_theorem_statements.txt').read_text())}
    assert {k:len(v) for k,v in probe_specs.items()}=={
        'Phase3StatementChecks':1169,'Phase3AllConstantChecks':1543,
        'Phase2Names':466,'Phase2AdditionalTypes':562,'ArchiveNames':738}
    current3=json.loads((OUT/'proposed_phase3_constant_inventory.json').read_text())
    for old in historic_commands:
        label=old['label'];args=list(old['command'])
        if label=='archive_readonly':
            entry=next(x for x in core['commands'] if x['label']=='unmodified_archive_phase2_readonly_audit')
            archive=json.loads((OUT/'archive_phase2_readonly/verification_summary.json').read_text())
            assert entry['exit_code']==0 and archive['status']=='PASS' and len(archive['commands'])==59
            summary['historical_41_coverage'].append({'historical_label':label,
                'execution':'same fresh run; existing O2 invocation, not historical evidence',
                'actual_command_record':entry,'archived_readonly_commands':59})
            save();continue
        if label in probe_specs:
            path=probes/(label+'.lean')
            path.write_text('import TurmiteLean.Phase3.All\nimport TurmiteLean.Phase2.All\n'+
                ''.join('#check @'+n+'\n' for n in probe_specs[label]))
            args=['lake','env','lean',str(path.relative_to(CAND))]
        data=run(label,args)
        if label in probe_specs:
            actual=m.signatures(data.decode());expected=probe_specs[label]
            assert actual.keys()==expected.keys(),label+' declaration keys differ'
            for n in expected:
                if n==m.TARGET:
                    assert actual[n]==current3[n],label+' repaired type changed after O1 independent signature check'
                else:
                    assert actual[n]==expected[n],label+' changed frozen signature '+n
        elif label=='combined_kernel_audit':
            baseline=(phase3/'combined_kernel_audit.txt').read_bytes()
            m.assert_same_foundations(m.foundations(baseline.decode()),m.foundations(data.decode()))
            assert len(m.foundations(data.decode()))==3657
            assert data==baseline,'Combined original axiom-record bytes changed'
        elif label=='lean_version':
            assert 'version 4.34.1' in data.decode()
        summary['historical_41_coverage'].append({'historical_label':label,
            'execution':'fresh direct execution','actual_command_record':summary['commands'][-1]})
        save()
    assert len(summary['historical_41_coverage'])==41 and len(summary['commands'])==40
    # Reference preservation uses only the approved byte prefix and the five fixed files.
    # The living suffix is neither read nor hashed nor constrained to append-only growth.
    baseline_path=ROOT/'docs/phase3_immutable_prefix_evidence/input_baseline.json'
    assert hashlib.sha256(baseline_path.read_bytes()).hexdigest()=='4f9c356e0842aeb7a65fd9c94897b33d576555855f5e288b21d01e71fee2c39c'
    baseline=json.loads(baseline_path.read_text());policy=baseline['mechanism_prefix_policy']
    assert policy['approved_bytes']==1593339
    with Path(policy['path']).open('rb') as f:
        prefix=f.read(policy['approved_bytes'])
    assert len(prefix)==policy['approved_bytes']
    digest=hashlib.sha256(prefix).hexdigest();assert digest==policy['approved_sha256']
    assert hashlib.sha256(prefix[:policy['original_bytes']]).hexdigest()==policy['original_sha256']
    fixed={}
    for path,entry in baseline['fixed_reference_hashes'].items():
        h=hashlib.sha256(Path(path).read_bytes()).hexdigest()
        assert h==entry['sha256'],'Frozen reference mismatch: '+path
        fixed[path]=h
    reference={'status':'PASS','approved_prefix_bytes':len(prefix),'approved_prefix_sha256':digest,
        'fixed_reference_sha256':fixed,'living_suffix_read_or_hashed':False,'append_only_constraint_applied':False,
        'protected_reference_writes':False,'commands_run_inside_reference_trees':False}
    (OUT/'O2_reference_preservation.json').write_text(json.dumps(reference,indent=2,sort_keys=True)+'\n')
    summary.update(status='PASS',covered_historical_main_commands=41,new_direct_commands=40,
        same_run_archive_commands=59,source_compile_commands=29,
        archived_signatures=738,archived_dependency_records=1552,phase2_dependency_records=2114,
        phase3_dependency_records=1543,combined_dependency_records=3657,
        sole_authorised_type_exception=m.TARGET,reference_preservation='PASS',
        completed_utc=datetime.now(timezone.utc).isoformat())
    save();print('PASS O2 full 41-command coverage and 59 archived commands',flush=True)
except Exception as exc:
    summary.update(status='BLOCKED',error=str(exc),stopped_utc=datetime.now(timezone.utc).isoformat())
    save();print('BLOCKED O2 supplement: '+str(exc),flush=True);raise
