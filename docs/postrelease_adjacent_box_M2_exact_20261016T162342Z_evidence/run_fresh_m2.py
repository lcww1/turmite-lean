"""Run the retained sequential M2 driver with only a fresh output destination."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import hashlib
import importlib.util
import json

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[1]
pre = json.loads((OUT / 'preflight.json').read_text())
checkpoint = json.loads((OUT / 'repair_checkpoint_summary.json').read_text())
repair = json.loads((OUT / 'inspector_exact_repair.json').read_text())
assert checkpoint['status'] == 'PASS'
assert checkpoint['separate_process_outputs_byte_identical']
assert checkpoint['uint64_decimal_encoding_verified']
assert not (OUT / 'gate_summary.json').exists()
helper = ROOT / repair['path']
assert hashlib.sha256(helper.read_bytes()).hexdigest() == repair['after_sha256']
driver = ROOT / 'scripts/maintenance/verify_adjacent_box_M2.py'
assert hashlib.sha256(driver.read_bytes()).hexdigest() == pre['starting_untracked_sha256'][str(driver.relative_to(ROOT))]
for rel in ['scripts/maintenance/AdjacentBoxSignature.lean','scripts/maintenance/AdjacentBoxPhysical.lean']:
    assert hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() == pre['starting_untracked_sha256'][rel]
record = {'driver':str(driver.relative_to(ROOT)), 'driver_sha256':hashlib.sha256(driver.read_bytes()).hexdigest(),
    'only_runtime_configuration_change':'OUT redirected to this uniquely named evidence directory',
    'comparison_acceptance_and_gate_order_unchanged':True,
    'prerequisite_checkpoint_sha256':hashlib.sha256((OUT/'repair_checkpoint_summary.json').read_bytes()).hexdigest()}
(OUT/'driver_configuration.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
spec = importlib.util.spec_from_file_location('unchanged_m2_driver', driver)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
assert module.ROOT == ROOT
module.OUT = OUT
module.main()
