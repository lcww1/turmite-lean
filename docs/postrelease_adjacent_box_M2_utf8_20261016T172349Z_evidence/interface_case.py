"""Isolated test of the exact command-helper/parser interface, not the main audit."""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
from datetime import datetime, timezone
import ast, hashlib, importlib.util, json, os, subprocess, time
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
mode=sys.argv[1]
change=json.loads((OUT/'harness_utf8_change.json').read_text())
harness=ROOT/change['old_harness_path'] if mode=='old_expected_type_error' else OUT/'run_P1_compatibility.py'
expected=change['old_harness_sha256'] if mode=='old_expected_type_error' else change['new_harness_sha256']
assert hashlib.sha256(harness.read_bytes()).hexdigest()==expected
parsed=ast.parse(harness.read_text())
function=next(node for node in parsed.body if isinstance(node,ast.FunctionDef) and node.name=='run')
LOGS=OUT/'interface_cases'/mode
LOGS.mkdir(parents=True)
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
summary={'commands':[]}
def sha(data):return hashlib.sha256(data).hexdigest()
def save():(LOGS/'helper_record.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
exec(compile(ast.Module(body=[function],type_ignores=[]),str(harness),'exec'),globals())
row={'name':'Interface.Γ','kind':'primitiveDecl','type_dependencies':[],'value_dependencies':[]}
payload=('AUDIT_DECL '+json.dumps(row,ensure_ascii=False)+'\n').encode('utf-8')
if mode=='invalid_utf8_expected_rejection':payload=b'\xff\n'
command=[sys.executable,'-c','import sys\nsys.stdout.buffer.write('+repr(payload)+')\n']
value=run('interface_child',command,ROOT)
if mode=='invalid_utf8_expected_rejection':raise AssertionError('Invalid UTF-8 was accepted')
spec=importlib.util.spec_from_file_location('interface_real_parser',ROOT/'scripts/maintenance/verify_adjacent_box_M2.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
graph=m.parse_graph(value)
assert isinstance(value,str) and graph=={row['name']:row}
assert (LOGS/'interface_child.txt').read_bytes()==payload
assert summary['commands'][0]['output_sha256']==sha(payload)
print('UTF8_INTERFACE_PASS: Unicode record parsed; original raw bytes and hash retained')
