"""Fail-fast O0 isolated tests; expected rejection exit codes are explicit."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import subprocess
out=Path(__file__).resolve().parent
root=out.parents[1]
path=out/'O0_regression_summary.json'
assert not path.exists()
logs=out/'O0_logs';logs.mkdir()
cases=json.loads((out/'foundation_test_cases.json').read_text())
summary={'status':'RUNNING','cases':[]}
def save():path.write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
try:
    save()
    for name,case in cases.items():
        cmd=[sys.executable,str(out/'foundation_case.py'),name]
        started=datetime.now(timezone.utc).isoformat()
        r=subprocess.run(cmd,cwd=root,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'),capture_output=True)
        data=r.stdout+r.stderr
        p=logs/(name+'.txt');p.write_bytes(data)
        summary['cases'].append({'case':name,'command':cmd,'cwd':str(root),'actual_exit':r.returncode,
            'expected_exit':case['exit'],'started_utc':started,'output':str(p.relative_to(root)),
            'output_sha256':hashlib.sha256(data).hexdigest(),'outcome':'PASS' if r.returncode==0 else 'EXPECTED_REJECTION'})
        save()
        assert r.returncode==case['exit'],name+': '+data.decode()
        if case['exit']==1:
            assert 'AssertionError' in data.decode() and case['message'] in data.decode(),name
        print('PASS '+name+' (exit '+str(r.returncode)+')',flush=True)
    summary.update(status='PASS',test_count=len(cases),accepted=sum(c['exit']==0 for c in cases.values()),
        expected_rejections=sum(c['exit']==1 for c in cases.values()),raw_inputs_retained=True)
    save()
except Exception as exc:
    summary.update(status='BLOCKED',error=str(exc),stopped_utc=datetime.now(timezone.utc).isoformat());save();raise
