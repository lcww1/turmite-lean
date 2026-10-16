"""Fail closed on any unexpected interface-control result."""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
path=OUT/'interface_summary.json'
assert not path.exists()
logs=OUT/'interface_logs';logs.mkdir()
summary={'status':'RUNNING','cases':[]}
cases=[('old_expected_type_error',1,'TypeError: startswith first arg must be bytes or a tuple of bytes, not str'),('corrected_utf8_roundtrip',0,'UTF8_INTERFACE_PASS'),('invalid_utf8_expected_rejection',1,'UnicodeDecodeError')]
def save():path.write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
try:
    save()
    for label,expected,diagnostic in cases:
        command=[sys.executable,str(OUT/'interface_case.py'),label]
        r=subprocess.run(command,cwd=ROOT,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'),capture_output=True)
        data=r.stdout+r.stderr;p=logs/(label+'.txt');p.write_bytes(data)
        summary['cases'].append({'label':label,'command':command,'cwd':str(ROOT),'expected_exit_code':expected,'exit_code':r.returncode,'expected_diagnostic':diagnostic,'output':str(p.relative_to(ROOT)),'output_sha256':hashlib.sha256(data).hexdigest(),'recorded_utc':datetime.now(timezone.utc).isoformat()})
        save()
        assert r.returncode==expected,label+': '+data.decode('utf-8')
        assert diagnostic in data.decode('utf-8'),label
        print('PASS '+label+' (expected exit '+str(expected)+')',flush=True)
    summary.update(status='PASS',controls=3,strict_UTF8=True,raw_bytes_preserved=True)
    save()
except Exception as exc:
    summary.update(status='BLOCKED',error=str(exc));save();raise
