"""A good join must pass. A gap, an altered clock or a remote digit must fail."""
from pathlib import Path
import subprocess
import tempfile

prefix='TurmiteLean.Highways.SingleRight'
subprocess.run(['lake','build',f'{prefix}.QuickChunks'],check=True)
with tempfile.TemporaryDirectory(dir='.lake') as d:
    base=Path(d)
    cpp=Path('scripts/single_right_classification/finite.cpp')
    exe=base/'propose'
    subprocess.run(['c++','-O3','-std=c++17',cpp,'-o',exe],check=True)
    subprocess.run([exe,base,'13','40','192','17920','9000'],check=True)
    original=(base/'1.txt').read_text().splitlines()
    for test in ['good','gap','clock','cell']:
        lines=original.copy()
        if test=='clock':
            row=lines[0].split()
            row[3]=str(int(row[3])+1)
            lines[0]=' '.join(row)
        if test=='cell':
            # Change one 12-bit digit in column 0 of the bottom row.
            row=lines[1].split()
            row[-1]=str(int(row[-1])^1)
            lines[1]=' '.join(row)
        candidate=base/'candidate.txt'
        candidate.write_text('\n'.join(lines)+'\n')
        source=base/'Control.lean'
        source.write_text(f'''import {prefix}.QuickChunks
set_option maxHeartbeats 0
set_option maxRecDepth 200000
#quick_part control0 11 40 "" 8192 {8999 if test=='gap' else 9000}
#quick_part control1 11 40 "{candidate}" 8192 8920
#join_quick whole control 2 40
''')
        res=subprocess.run(['lake','env','lean',source],text=True,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if test=='good':
            if res.returncode: raise RuntimeError(res.stdout[:800])
        elif (res.returncode==0 or '(kernel) application type mismatch' not in res.stdout
              or 'join control0 control1' not in res.stdout):
            raise RuntimeError(f'unexpected result in {test} test {res.stdout[:800]}')
        print(test,'accepted' if not res.returncode else 'rejected at kernel join')
