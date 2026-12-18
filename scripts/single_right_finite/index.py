"""Export the follow-up work list and check both columns of lengths in Lean.

The proposed clocks, periods and right counts come from the original ledger.
The lists of lengths are validated by definitional equality against BatchIndex.
"""
import csv
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
data = root/'docs/single_right_blank_data'
out = root/'docs/single_right_finite_data'
out.mkdir(exist_ok=True)
module = 'TurmiteLean.Highways.SingleRight.BatchIndex'
with (data/'remaining.csv').open() as f:
    rows = list(csv.DictReader(f))
blocks = [(293,294),(492,493),(494,496),(507,508),(533,535),(558,562),(574,580)]
cutoff = {int(r['n']) for r in rows if int(r['completed_rights']) < 5000000}
grouped = {n for a,b in blocks for n in range(a,b+1)}
picked = cutoff | grouped
done = [r for r in rows if int(r['n']) in picked]
rest = [r for r in rows if int(r['n']) not in picked]
subprocess.run(['lake','build',module],cwd=root,check=True,stdout=subprocess.DEVNULL)
with tempfile.TemporaryDirectory(dir=root/'.lake') as temp:
    path = Path(temp)/'Index.lean'
    path.write_text(f"""import {module}
namespace TurmiteLean.Highways.SingleRight.Blank.Finite
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
theorem exact_outstanding : outstanding = {[int(r['n']) for r in rest]} := by
  unfold outstanding remaining
  rw [(lengths Compression.Ledger.checked).1]
  decide +kernel
theorem exact_batch : remaining.filter selected = {[int(r['n']) for r in done]} := by
  unfold remaining
  rw [(lengths Compression.Ledger.checked).1]
  decide +kernel
#print axioms exact_outstanding
#print axioms exact_batch
end TurmiteLean.Highways.SingleRight.Blank.Finite
""")
    subprocess.run(['lake','env','lean',str(path)],cwd=root,check=True)
for name,records in [('batch',done),('outstanding',rest)]:
    with (out/f'{name}.csv').open('w',newline='') as f:
        writer = csv.DictWriter(f,fieldnames=['n','completed_rights','step','period'],
                                lineterminator='\n')
        writer.writeheader()
        writer.writerows(records)
    print(name, len(records),'lengths,',sum(int(r['completed_rights']) for r in records),
          'recorded rights')
endpoints = {n for pair in blocks for n in pair}
print('Endpoint and individual rights',
      sum(int(r['completed_rights']) for r in done if int(r['n']) in endpoints | cutoff))
