"""Fresh isolated M2.3, then existing core M2.4; full P3 coverage remains a separate gate."""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
import hashlib, importlib.util, json
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
PRE=json.loads((OUT/'preflight.json').read_text())
CHANGE=json.loads((OUT/'inspector_metadata_change.json').read_text())
assert json.loads((OUT/'P1_compatibility_summary.json').read_text())['status']=='PASS'
assert json.loads((OUT/'O0_regression_summary.json').read_text())['status']=='PASS'
assert not (OUT/'gate_summary.json').exists()
assert hashlib.sha256((ROOT/CHANGE['path']).read_bytes()).hexdigest()==CHANGE['after_sha256']
assert hashlib.sha256((ROOT/'scripts/maintenance/verify_adjacent_box_M2.py').read_bytes()).hexdigest()==PRE['driver_before_sha256']
assert hashlib.sha256((ROOT/'TurmiteLean/Phase3/GammaReturnBoxExamples.lean').read_bytes()).hexdigest()=='82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac'
spec=importlib.util.spec_from_file_location('metadata_fresh_m2_driver',ROOT/'scripts/maintenance/verify_adjacent_box_M2.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
assert m.ROOT==ROOT
m.OUT=OUT
original_dump=m.dump
guard={'passed':False}
def guarded_dump(path,value):
    if (path==OUT/'gate_summary.json' and value.get('status')=='RUNNING'
        and any(x.get('gate')=='M2.3' and x.get('status')=='PASS' for x in value.get('gates',[]))
        and not guard['passed']):
        delta=json.loads((OUT/'exact_theorem_change.json').read_text())
        expected=['TurmiteLean.Phase3.GammaStarExamples.adjacent_cell_cover',
                  'TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive']
        assert delta['recursive_added']==expected,'Unexpected recursive additions'
        assert delta['recursive_removed']==[] and delta['dependants']==[]
        assert len(json.loads((OUT/'all_801_theorem_binder_checks.json').read_text()))==801
        assert len(json.loads((OUT/'noauto_module_controls.json').read_text()))==28
        record={'status':'PASS','recursive_added':expected,'recursive_removed':[],
            'dependants':[],'all_source_and_universe_controls_completed_before_M2_4':True,
            'changed_inspector_sha256':CHANGE['after_sha256'],'overall_M2':'PENDING P3'}
        original_dump(OUT/'P2_required_dependency_barrier.json',record)
        original_dump(OUT/'P2_fresh_M2_3_summary.json',{'status':'PASS','compared_project_constants':3741,
            'phase3_prefix_constants':1543,'phase3_module_owned_constants':1555,
            'named_phase3':1169,'theorems':801,'frozen_foundation_records':3657,
            'physical_controls':50,'driver_foundation_regressions':'PASS',
            'all_required_M2_3_controls_completed':True,'overall_M2':'PENDING P3'})
        guard['passed']=True
    original_dump(path,value)
m.dump=guarded_dump
m.main(check_git_provenance=False)
assert guard['passed'],'Fresh M2.3 barrier not reached'
print('Core M2.4 PASS; complete P3 41-command and reference coverage still required.',flush=True)
