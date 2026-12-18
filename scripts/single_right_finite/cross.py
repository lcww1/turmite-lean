"""Cross-check both surveys with a separate literal-colour square walker."""
import csv
from pathlib import Path
import subprocess
import tempfile
from itertools import pairwise

root = Path(__file__).resolve().parents[2]
data = root/'docs/single_right_finite_data'
original = root/'docs/single_right_blank_data'
runs = {}
fields = ['lo','hi','cap','common','through_pending','clock_lo','clock_hi','x','y','h']
for cohort, table in [(original/'remaining.csv','prefixes.csv'),
                      (data/'outstanding.csv','outstanding-prefixes.csv')]:
    with cohort.open() as f:
        counts = {int(r['n']):int(r['completed_rights']) for r in csv.DictReader(f)}
    with (data/table).open() as f:
        for (lo,hi),r in zip(pairwise(counts),csv.DictReader(f),strict=True):
            row = tuple(int(r[k]) for k in fields)
            assert row[:3] == (lo,hi,min(counts[lo],counts[hi]))
            if (lo,hi) in runs and runs[lo,hi] != row:
                raise ValueError(f'Conflicting records for {lo} and {hi}')
            runs[lo,hi] = row
request = ''.join(' '.join(map(str,row))+'\n' for row in runs.values())
(root/'.lake').mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root/'.lake') as temp:
    exe = Path(temp)/'cross'
    subprocess.run(['c++','-std=c++17','-Wall','-Wextra','-O3',
                    Path(__file__).with_suffix('.cpp'),'-o',exe],check=True)
    subprocess.run(['nice','-n','15',exe],input=request,text=True,check=True)
