"""Export and check the new batch and the residual lengths against Lean."""
import csv
from pathlib import Path
import subprocess
import tempfile

data=Path('docs/single_right_finite_data')
out=Path('docs/single_right_reuse_data')
out.mkdir(exist_ok=True)
with (data/'outstanding.csv').open() as f:
    rows=list(csv.DictReader(f))
def chosen(r):
    return int(r['n'])==12 or int(r['completed_rights'])<12000000
done=[r for r in rows if chosen(r)]
rest=[r for r in rows if not chosen(r)]
assert len(done)==24 and len(rest)==584
module='TurmiteLean.Highways.SingleRight.ReuseIndex'
subprocess.run(['lake','build',module],check=True)
with tempfile.TemporaryDirectory(dir='.lake') as d:
    path=Path(d)/'Index.lean'
    path.write_text(f'''import {module}
namespace TurmiteLean.Highways.SingleRight.Blank.Reuse
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
theorem exported_batch : batch = {[int(r['n']) for r in done]} := by decide +kernel
theorem exported_list : outstanding = {[int(r['n']) for r in rest]} := by
  unfold outstanding Finite.outstanding remaining
  rw [(lengths Compression.Ledger.checked).1]
  decide +kernel
#print axioms exported_batch
#print axioms exported_list
end TurmiteLean.Highways.SingleRight.Blank.Reuse
''')
    subprocess.run(['lake','env','lean',path],check=True)
for filename,group in [('batch.csv',done),('outstanding.csv',rest)]:
    with (out/filename).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n')
        w.writeheader()
        w.writerows(group)
    print(filename,len(group),sum(int(r['completed_rights']) for r in group),
          'recorded rights')
