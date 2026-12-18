"""Balanced short runs on identical blank and populated grids of length 242.

The elapsed and CPU totals include proposal, elaboration, kernel checking
and olean emission. There is no Lake target cache for the timed source.
"""
import argparse
import csv
from pathlib import Path
import resource
import statistics
import subprocess
import tempfile
import time

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
prefix='TurmiteLean.Highways.SingleRight'
for name in ('FiniteChunks','QuickChunks'):
    subprocess.run(['lake','build',f'{prefix}.{name}'],check=True)
variants=[('scalar','FiniteChunks','finite_part',2048),
          ('fast','QuickChunks','quick_part',2048),
          ('fast','QuickChunks','quick_part',8192)]
rows=[]
with tempfile.TemporaryDirectory(dir='.lake') as tmp:
    bench=Path(tmp)/'Measure.lean'
    obj=Path(tmp)/'Measure.olean'
    for offset in (0,4*983040):
        path='.lake/finite-input/242/4.txt' if offset else ''
        if path and not Path(path).is_file():
            raise SystemExit('First prepare the length-242 input with batch.py')
        for trial in range(3):
            for strategy,module,cmd,chunk in variants[trial:]+variants[:trial]:
                bench.write_text(f'''import {prefix}.{module}
set_option maxHeartbeats 0
set_option maxRecDepth 200000
#{cmd} srMeasure 240 246 "{path}" {chunk} 65536
''')
                obj.unlink(missing_ok=True)
                before=resource.getrusage(resource.RUSAGE_CHILDREN)
                start=time.monotonic()
                subprocess.run(['nice','-n','15','lake','env','lean','-o',obj,bench],check=True)
                elapsed=time.monotonic()-start
                after=resource.getrusage(resource.RUSAGE_CHILDREN)
                cpu=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime
                rows.append([offset,65536,strategy,chunk,trial,round(elapsed,3),
                             round(cpu,3),obj.stat().st_size])
                print(*rows[-1],flush=True)
with args.output.open('w',newline='') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['skip','rights','machine','chunk','trial','elapsed_s','cpu_s','olean_bytes'])
    w.writerows(rows)
for offset in (0,4*983040):
    for strategy,_,_,chunk in variants:
        group=[row for row in rows if (row[0],row[2],row[3])==(offset,strategy,chunk)]
        print('medians',offset,strategy,chunk,
              *(statistics.median(row[i] for row in group) for i in (5,6,7)))
