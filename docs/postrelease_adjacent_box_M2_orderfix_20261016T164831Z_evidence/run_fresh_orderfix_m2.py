"""Fresh M2 run; output-only configuration plus the required fail-closed O1 dependency barrier."""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
import hashlib
import importlib.util
import json
out=Path(__file__).resolve().parent
root=out.parents[1]
pre=json.loads((out/'preflight.json').read_text())
repair=json.loads((out/'foundation_orderfix.json').read_text())
tests=json.loads((out/'O0_regression_summary.json').read_text())
assert tests['status']=='PASS'
assert not (out/'gate_summary.json').exists()
driver=root/repair['path']
assert hashlib.sha256(driver.read_bytes()).hexdigest()==repair['after_sha256']
assert hashlib.sha256((root/'scripts/maintenance/InspectAdjacentBoxRelease.lean').read_bytes()).hexdigest()=='05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65'
assert hashlib.sha256((root/'TurmiteLean/Phase3/GammaReturnBoxExamples.lean').read_bytes()).hexdigest()=='82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac'
spec=importlib.util.spec_from_file_location('orderfixed_m2_driver',driver)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
assert m.ROOT==root
m.OUT=out
original_dump=m.dump
guard={'passed':False}
def guarded_dump(path,value):
    if (path==out/'gate_summary.json' and value.get('status')=='RUNNING'
        and any(x.get('gate')=='M2.3' and x.get('status')=='PASS' for x in value.get('gates',[]))
        and not guard['passed']):
        delta=json.loads((out/'exact_theorem_change.json').read_text())
        expected=['TurmiteLean.Phase3.GammaStarExamples.adjacent_cell_cover',
                  'TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive']
        assert delta['recursive_added']==expected,'Unexpected repaired-theorem recursive additions'
        assert delta['recursive_removed']==[],'Unexpected repaired-theorem recursive removals'
        assert delta['dependants']==[],'Unexpected original dependant'
        assert len(json.loads((out/'all_801_theorem_binder_checks.json').read_text()))==801,'Incomplete theorem controls'
        assert len(json.loads((out/'noauto_module_controls.json').read_text()))==28,'Incomplete module controls'
        original_dump(out/'O1_required_dependency_barrier.json',{'status':'PASS',
            'recursive_added':expected,'recursive_removed':[],'dependants':[],
            'all_source_and_universe_controls_completed_before_M2_4':True})
        guard['passed']=True
    original_dump(path,value)
m.dump=guarded_dump
m.main()
assert guard['passed'],'Required O1 barrier was not reached'
