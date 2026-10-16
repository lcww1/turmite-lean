"""One isolated comparison case; negative cases deliberately exit with AssertionError."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import copy
import importlib.util
import json
out = Path(__file__).resolve().parent
root = out.parents[1]
spec = importlib.util.spec_from_file_location('driver_under_test',root/'scripts/maintenance/verify_adjacent_box_M2.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
case = json.loads((out/'foundation_test_cases.json').read_text())[sys.argv[1]]
before = copy.deepcopy((case['expected'],case['actual']))
m.assert_same_foundations(case['expected'],case['actual'])
assert before == (case['expected'],case['actual']), 'Raw lists were mutated'
print('ACCEPTED '+sys.argv[1]+'; raw lists preserved')
