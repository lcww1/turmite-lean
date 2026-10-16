"""New-run isolated compatibility checks; historical inputs are read-only."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, shutil, subprocess, tarfile, time
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
PRE=json.loads((OUT/'preflight.json').read_text())
CHANGE=json.loads((OUT/'inspector_metadata_change.json').read_text())
SCRATCH=ROOT/PRE['scratch']
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1',GIT_OPTIONAL_LOCKS='0')
for key in ['LEAN_PATH','LEAN_SRC_PATH','PYTHONPATH','PYTHONHOME']: ENV.pop(key,None)
SUMMARY=OUT/'P1_compatibility_summary.json'
assert not SUMMARY.exists()
LOGS=OUT/'P1_logs';LOGS.mkdir()
summary={'status':'RUNNING','commands':[],'comparisons':[],'independent_compilation':False}
def sha(data): return hashlib.sha256(data).hexdigest()
def save(): SUMMARY.write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
def run(label,args,cwd,expected=0,required=()):
    print('P1 '+label,flush=True)
    started=datetime.now(timezone.utc).isoformat();t=time.monotonic()
    r=subprocess.run(args,cwd=cwd,env=ENV,capture_output=True)
    data=r.stdout+r.stderr;p=LOGS/(label+'.txt');assert not p.exists();p.write_bytes(data)
    summary['commands'].append({'label':label,'command':args,'cwd':str(cwd),'expected_exit_code':expected,'exit_code':r.returncode,'started_utc':started,'seconds':round(time.monotonic()-t,3),'output':str(p.relative_to(ROOT)),'output_sha256':sha(data)})
    save()
    assert r.returncode==expected,label+': '+data.decode()[-6000:]
    for text in required: assert text in data.decode(),(label,text)
    return data.decode('utf-8')
try:
    save()
    assert json.loads((OUT/'P0_consumers.json').read_text())['status']=='P0 PASS'
    helper=CHANGE['path'];new=(ROOT/helper).read_bytes();old=(OUT/'inspector_before_metadata.lean.txt').read_bytes()
    assert sha(new)==CHANGE['after_sha256'] and sha(old)==CHANGE['before_sha256']
    spec=importlib.util.spec_from_file_location('metadata_P1_driver',ROOT/'scripts/maintenance/verify_adjacent_box_M2.py')
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    for label in ['baseline','candidate']:
        dest=SCRATCH/('compat_'+label);assert not dest.exists();dest.mkdir()
        with tarfile.open(SCRATCH/'v3.tar') as tf:
            assert all(not Path(x.name).is_absolute() and '..' not in Path(x.name).parts and (x.isfile() or x.isdir()) for x in tf.getmembers())
            tf.extractall(dest)
        if label=='candidate': shutil.copyfile(ROOT/m.SOURCE,dest/m.SOURCE)
        (dest/helper).parent.mkdir(parents=True,exist_ok=True);(dest/helper).write_bytes(new)
        run(label+'_cold_aggregate_build',['lake','build','TurmiteLean.Phase3.All','TurmiteLean.Phase2.All'],dest)
        current=m.parse_graph(run(label+'_new_inspector',['lake','env','lean',helper],dest))
        summary['independent_compilation']=True;save()
        (dest/helper).write_bytes(old)
        previous=m.parse_graph(run(label+'_old_inspector',['lake','env','lean',helper],dest))
        assert current.keys()==previous.keys(),label+' declaration set changed'
        renamed=[]
        for name in sorted(previous):
            a,b=previous[name],current[name]
            normal=dict(b)
            if a['kind']=='axiom':
                assert b['kind']=='primitiveDecl',name
                normal['kind']='axiom';renamed.append(name)
            assert a==normal,label+' unexpected metadata/semantic difference '+name
        assert renamed==['Classical.choice','Quot.sound','propext'],renamed
        (dest/helper).write_bytes(new)
        summary['comparisons'].append({'export':label,'declaration_count':len(current),'renamed_actual_axiomInfo_records':renamed,'semantic_normalisation':'primitiveDecl -> axiom only where original kind == axiom','all_other_fields_identical':True,'kinds_after_normalisation_identical':True})
        save()
    scan=OUT/'targeted_archived_scan.py'
    assert not scan.exists()
    scan.write_text('''import sys\nsys.dont_write_bytecode=True\nfrom pathlib import Path\nimport importlib.util\nroot=Path(__file__).resolve().parents[2]\nspec=importlib.util.spec_from_file_location("unaltered_archived_scanner",root/"scripts/verify_phase2.py")\nv=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)\nv.scan([Path(sys.argv[1]).resolve()])\nprint("ARCHIVED_SCAN_ACCEPT")\n''')
    run('archived_scanner_repaired_inspector',[sys.executable,str(scan),str(ROOT/helper)],ROOT,required=('ARCHIVED_SCAN_ACCEPT',))
    negative=SCRATCH/'ForbiddenDeclaration.lean';negative.write_text('axiom maintenanceForbiddenControl : False\n')
    run('archived_scanner_real_declaration_expected_rejection',[sys.executable,str(scan),str(negative)],ROOT,expected=1,required=('Forbidden source token in','ForbiddenDeclaration.lean'))
    summary.update(status='PASS',all_other_inspector_bytes_preserved=True,real_forbidden_declaration_rejected=True,archived_scanner_modified=False,completed_utc=datetime.now(timezone.utc).isoformat())
    save();print('P1 PASS',flush=True)
except Exception as exc:
    summary.update(status='BLOCKED',error=str(exc),stopped_utc=datetime.now(timezone.utc).isoformat());save();print('P1 BLOCKED '+str(exc),flush=True);raise
