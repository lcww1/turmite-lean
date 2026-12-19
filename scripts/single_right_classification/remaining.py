"""Export work estimates. Check the length column against Blank.remaining in Lean."""
import csv
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
data = root/'docs/single_right_blank_data'
module = 'TurmiteLean.Highways.SingleRight.Pending'
with (data/'entrances.csv').open() as f:
    rows = list(csv.DictReader(f))
excluded = {13,65,76,107,108,143,283} | set(range(250,273))
rows = [r for r in rows if int(r['n']) not in excluded]
numbers = [int(r['n']) for r in rows]
subprocess.run(['lake','build',module],cwd=root,check=True,stdout=subprocess.DEVNULL)
with tempfile.TemporaryDirectory(dir=root/'.lake') as temp:
    path = Path(temp)/'Index.lean'
    path.write_text(f"""import {module}
namespace TurmiteLean.Highways.SingleRight.Blank
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem index_exact : remaining = {numbers} := by
  unfold remaining
  rw [(lengths Compression.Ledger.checked).1]
  decide +kernel
#print axioms index_exact
end TurmiteLean.Highways.SingleRight.Blank
""")
    subprocess.run(['lake','env','lean',str(path)],cwd=root,check=True)
with (data/'remaining.csv').open('w',newline='') as f:
    writer = csv.DictWriter(f,fieldnames=['n','completed_rights','step','period'],
                            extrasaction='ignore',lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
print(len(rows),'lengths,',sum(int(r['completed_rights']) for r in rows),'recorded rights')
